use super::*;
use std::os::unix::fs::FileExt;

fn mem() -> &'static std::fs::File {
    static MEM: OnceLock<std::fs::File> = OnceLock::new();
    MEM.get_or_init(|| std::fs::OpenOptions::new().read(true).write(true).open("/proc/self/mem").unwrap())
}

pub fn read(at: u64, out: &mut [u8]) -> bool {
    mem().read_exact_at(out, at).is_ok()
}

pub fn write(at: u64, bytes: &[u8]) -> bool {
    mem().write_all_at(bytes, at).is_ok()
}

/// The game's file laid out as in memory.
fn game() -> &'static [u8] {
    static IMAGE: OnceLock<Vec<u8>> = OnceLock::new();
    IMAGE.get_or_init(|| {
        let exe = std::fs::File::open(std::env::var("GAME_EXE").expect("GAME_EXE")).unwrap();
        let mut top = vec![0u8; 0x1000];
        exe.read_exact_at(&mut top, 0).unwrap();
        let u = |at: usize| u32::from_le_bytes(top[at..at + 4].try_into().unwrap()) as usize;
        let pe = u(0x3c);
        assert_eq!(u(pe + 8) as u32, TIMESTAMP);
        let mut image = vec![0u8; u(pe + 0x18 + 56)];
        let first = pe + 0x18 + (u(pe + 20) & 0xffff);
        for h in (0..u(pe + 6) & 0xffff).map(|s| first + s * 40) {
            let (va, size, from) = (u(h + 12), u(h + 16), u(h + 20));
            exe.read_exact_at(&mut image[va..va + size], from as u64).unwrap();
        }
        image
    })
}

#[test]
fn fits_the_game() {
    let image = game();
    let base = image.as_ptr() as u64;
    assert!(fits(base) && can_return(base) && can_dress(base));
    AMMO_NATIVES.iter().for_each(|&n| assert!(is_native(base, n), "{n:#x}"));
    for (at, expect, ..) in required().into_iter().chain(wanted()).chain(saves()) {
        assert!(image[at as usize..].starts_with(expect), "{at:#x}");
        assert!((5..=32).contains(&expect.len()));
    }
    assert!(image[INTERPRET_BODY as usize..].starts_with(&INTERPRET_BODY_EXPECT));
    // the switch and the save count are the ones the checked code uses
    let points_to = |at: u64, len: u64| at + len + u64::from(u32::from_le_bytes(image[at as usize + 2..at as usize + 6].try_into().unwrap()));
    assert_eq!((points_to(0x01b4_5c30, 6), points_to(0x01b6_b700, 7)), (LOAD_NEWEST, SAVE_COUNT));
}

/// A loaded script as far as the mod looks at it: a header, then its code.
fn script(id: u32, size: u32, code: usize) -> Vec<u8> {
    let mut m = vec![0u8; 0x1000 + code];
    let at = m.as_ptr() as u64;
    m[0x10..0x14].copy_from_slice(&id.to_le_bytes());
    m[0xe8..0xf0].copy_from_slice(&(at + 0x1000).to_le_bytes());
    m[0xf8..0xfc].copy_from_slice(&size.to_le_bytes());
    m
}

/// The story script gets its line back every time it comes fresh from the disk, also at the same address, and the
/// start of a story ends whatever was known about a replay.
#[test]
fn every_story_start_counts() {
    let base = game().as_ptr() as u64;
    BASE.store(base, Ordering::SeqCst);
    let enc = Encoding::read(base).unwrap();
    let (mut story, mut home) = (script(STORY, STORY_SIZE, 0x5_1000), script(HOME, HOME_SIZE, 0x46_0000));
    let types = vec![SERVICE_NAME; (SERVICE as usize + 1) * 0x11];
    home[0x30..0x38].copy_from_slice(&(types.as_ptr() as u64).to_le_bytes());
    let mut table = [0u64; 16];
    story[0x148..0x150].copy_from_slice(&(table.as_ptr() as u64).to_le_bytes());
    let call = 0x1000 + STORY_CALL as usize..0x1000 + STORY_CALL as usize + 7;
    let launcher = enc.store(&[CALL_LAUNCHER]);
    story[call.clone()].copy_from_slice(&launcher);
    let (s, module) = (story.as_mut_ptr(), story.as_ptr() as u64);
    let now = || read_bytes(module + call.start as u64, 7).unwrap();

    unsafe { watch_story(module) };
    assert_eq!(now(), launcher, "the service's script is not loaded yet");
    table[9] = home.as_ptr() as u64;
    std::hint::black_box(&mut table);
    unsafe { watch_story(module) };
    assert_eq!(now(), enc.store(&[CALL_OURS]));
    let ours_now = read_bytes(home.as_ptr() as u64 + 0x1000 + SPARE, SPARE_LEN).unwrap();
    assert!(ours_now.starts_with(&ours(&enc)) && ours(&enc).len() <= SPARE_LEN);

    // a replay that ended: loaded again at the same place, the line goes in again and the replay is forgotten
    MAIL[0].store(1, Ordering::SeqCst);
    MISSION_THREAD.store(77, Ordering::SeqCst);
    unsafe { std::ptr::copy_nonoverlapping(launcher.as_ptr(), s.add(call.start), 7) };
    unsafe { watch_story(module) };
    assert_eq!((now(), replaying(), MISSION_THREAD.load(Ordering::SeqCst)), (enc.store(&[CALL_OURS]), false, 0));

    // not loaded again at all: the added code itself says that the story starts
    MISSION_THREAD.store(77, Ordering::SeqCst);
    ENDING.lock().unwrap().tries = 2;
    story_started();
    assert_eq!(MISSION_THREAD.load(Ordering::SeqCst), 77, "nothing started");
    STARTED.store(1, Ordering::SeqCst);
    story_started();
    assert_eq!((MISSION_THREAD.load(Ordering::SeqCst), ENDING.lock().unwrap().tries, STARTED.load(Ordering::SeqCst)), (0, 0, 0));

    // and that code is what it should be: undo the storing and read it
    let undo = |b: &[u8]| -> Vec<u8> { b.iter().zip(enc.xor).map(|(v, k)| (v ^ k).wrapping_mul(enc.byte)).collect() };
    let start = enc.store(OURS_START).len();
    let mut at = start;
    for (mail, value) in [(MAIL[0].as_ptr() as u64, 0x03u16), (MAIL[1].as_ptr() as u64, 0x21), (STARTED.as_ptr() as u64, 0x22)] {
        let op = |at: usize| u16::from_le_bytes([ours_now[at], ours_now[at + 1]]).wrapping_mul(enc.word);
        assert_eq!((op(at), u64::from_le_bytes(undo(&ours_now[at + 2..at + 10]).try_into().unwrap())), (0x30, mail));
        assert_eq!((op(at + 10), op(at + 12), undo(&ours_now[at + 14..at + 15])), (value, 0x73, vec![0]));
        at += 15;
    }
    assert!(ours_now[at..].starts_with(&enc.store(OURS_END)));
}

#[test]
fn code_is_as_checked() {
    let enc = Encoding { word: 0x3315, byte: 0x6d, xor: [0x85, 0x94, 0xa7, 0xb6, 0xc1, 0xd0, 0xe3, 0xf2] };
    let hex: String = [enc.store(OURS_START), enc.store(OURS_END)].concat().iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, "37ab657a08b78cf41031956e193d847cb1b3e0b2feecc1b865fbffd300a7b6a419b78b3485f5e9563bfbff5e8aa7b6a4fbff6226a7b6a4dd0b07efa38b34858b34d58b34ad7a08563bb1b31140369ec1801e19b78de6");
    assert_eq!(enc.store(&[CALL_LAUNCHER]), [0xb1, 0xb3, 0xe0, 0xb2, 0xfe, 0xec, 0xc1]);
}

/// Plays a list of (seconds, mission running, player free) and gives what happened and when.
fn play(parts: &[(u64, bool, bool)]) -> Vec<(u64, End)> {
    play_with(false, parts)
}

/// `waiting`: whenever the mission does not run, it is there again and waits to be started.
fn play_with(waiting: bool, parts: &[(u64, bool, bool)]) -> Vec<(u64, End)> {
    let (mut e, mut now, mut out) = (Ending::new(), 5_000_000, Vec::new());
    let start = now;
    for &(seconds, running, free) in parts {
        for _ in 0..seconds * 2 {
            now += 500;
            match e.step(now, running, free, waiting && !running) {
                End::Nothing => {}
                what => out.push(((now - start) / 1000, what)),
            }
        }
    }
    out
}

#[test]
fn goes_back_only_when_the_replay_is_over() {
    use End::*;
    assert_eq!(play(&[(600, false, true)]), [], "still loading, or never started");
    assert_eq!(play(&[(3600, true, true)]), [], "playing");
    assert_eq!(play(&[(100, true, true), (25, false, true)]), [(100, Stopped), (115, GoBack)], "quit");
    assert_eq!(play(&[(100, true, true), (20, false, false), (20, false, true)]), [(100, Stopped), (135, GoBack)], "beaten, then a scene");
    assert_eq!(play(&[(100, true, true), (8, false, true), (4, false, false), (100, true, true)]), [(100, Stopped), (112, StartedAgain)], "retry");
    assert_eq!(play(&[(100, true, true), (50, false, false), (9, true, true), (17, false, true)]), [(100, Stopped), (150, StartedAgain), (159, Stopped), (174, GoBack)], "retry, then quit");
    assert_eq!(play(&[(100, true, true), (70, false, false)]), [(100, Stopped), (160, GoBack)], "dead or black all the time");
    let stuck = play(&[(100, true, true), (600, false, true)]);
    assert_eq!(stuck.iter().map(|x| x.1).collect::<Vec<_>>(), [Stopped, GoBack, GoBack, GoBack, GiveUp], "the story never restarts");
    assert_eq!(play_with(true, &[(100, true, true), (10, false, false), (9, false, true)]), [(100, Stopped), (113, GoBack)], "quit: the world from before the mission");
    assert_eq!(play_with(true, &[(100, true, true), (20, false, false), (2, false, true), (100, true, true)]), [(100, Stopped), (122, StartedAgain)], "retry, seen just before it runs");
    assert_eq!(play_with(true, &[(600, false, true)]), [], "the first start: the mission waits, but never ran");
    // paused for an hour: the scripts stand still, so that is not waiting time
    let mut e = Ending::new();
    e.step(1000, true, true, false);
    e.step(1500, false, true, true);
    assert_eq!(e.step(3_601_500, false, true, true), Nothing);
}

#[test]
fn dresses_a_few_times_then_leaves_it() {
    use Wear::*;
    // per check: does the person wear the right clothes?
    let play = |ped: [u64; 2], d: &mut Dress, from: u64, seconds: u64, same: &dyn Fn(u64) -> bool| -> Vec<(u64, Wear)> {
        (0..seconds * 2).map(|k| from + k * 500).filter_map(|t| d.due(t, ped).then(|| (t, d.step(same(t))))).filter(|x| x.1 != Leave).collect()
    };
    let mut d = Dress::new();
    assert_eq!(play([0, 0], &mut d, 1000, 60, &|_| false), [], "not in the world yet");
    assert_eq!(play([5, 1], &mut d, 100_000, 60, &|t| t > 100_000), [(100_000, PutOn), (103_000, Fits)]);
    assert_eq!(play([5, 1], &mut d, 200_000, 60, &|_| false), [], "the mission changes clothes later on: left alone");
    assert_eq!(play([6, 1], &mut d, 300_000, 60, &|_| false).iter().map(|x| x.1).collect::<Vec<_>>(), [PutOn; 3], "a retry, and never right");
    assert_eq!(play([7, 1], &mut d, 400_000, 60, &|t| t > 400_000 && t != 409_000), [(400_000, PutOn), (403_000, Fits), (409_000, PutOn), (412_000, Fits)], "the mission dressed them once more");
    assert_eq!((outfit([0xffff_ffff, 0]), outfit([0x2_ffff, 0]), outfit([0x3_0004, 0])), (None, None, Some(0x3_0004)));
    assert_eq!(items_text(&[0x1234, 0x5_0000_1234]), "00001234 00001234/00000005");
}

#[test]
fn both_characters_get_ammo_every_time() {
    let (gun, kind) = (0x5875_b5dc, 0x743d_4f54);
    let mut a = Ammo { given: Vec::new(), seen: Vec::new(), who: 0 };
    for who in [LUCIA, JASON] {
        assert!(a.first_sight(who, gun) && !a.first_sight(who, gun), "the log shows the gun once for each");
        assert_eq!(rounds_to_give(kind, 0, 0), Some(90));
        assert_eq!([(); 5].map(|_| a.count(who, kind)), [true, true, true, false, false], "only the log goes quiet");
    }
    assert_eq!(rounds_to_give(kind, 0, 12), Some(60));
    assert_eq!(rounds_to_give(kind, 1, 0), None, "not empty yet");
    assert_eq!(rounds_to_give(0, 0, 0), None, "a knife");
}

/// Two pages of memory to run code in.
fn room() -> u64 {
    // SAFETY: a new mapping.
    let p = unsafe { libc::mmap(std::ptr::null_mut(), 0x2000, libc::PROT_READ | libc::PROT_WRITE | libc::PROT_EXEC, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS, -1, 0) };
    assert_ne!(p, libc::MAP_FAILED);
    p as u64
}

/// A stand-in for the save command that answers 7: called normally, only skipped in a replay.
#[test]
fn saves_are_skipped_only_in_a_replay() {
    let base = room();
    // mov rax,[rcx+8]; mov qword [rax],7; ret
    assert!(super::write(base, &[0x48, 0x8b, 0x41, 0x08, 0x48, 0xc7, 0x00, 7, 0, 0, 0, 0xc3]));
    ORIG_SAVE[0].store(base as usize, Ordering::SeqCst);
    let ask = |mode: u64| {
        MAIL[0].store(mode, Ordering::SeqCst);
        let mut result = 0u64;
        let ctx = [0u64, &raw mut result as u64, 0];
        on_auto_save(ctx.as_ptr() as u64);
        unsafe { (&raw const result).read_volatile() }
    };
    assert_eq!([ask(0), ask(1), ask(0)], [7, 1, 7]);
}

static THREAD: [u8; 64] = [1; 64];
static CALLS: AtomicU64 = AtomicU64::new(0);

extern "win64" fn seen(thread: u64) {
    assert_eq!(thread, THREAD.as_ptr() as u64);
    assert_eq!(now_ms() / 1_000_000, 0);
    CALLS.fetch_add(1, Ordering::SeqCst);
    // leave rubbish in every register the caller may not rely on
    unsafe {
        std::arch::asm!("mov rax, -1", "mov rcx, -1", "mov rdx, -1", "mov r8, -1", "mov r9, -1", "mov r10, -1", "mov r11, -1",
            "pcmpeqd xmm0, xmm0", "pcmpeqd xmm1, xmm1", "pcmpeqd xmm2, xmm2", "pcmpeqd xmm3, xmm3", "pcmpeqd xmm4, xmm4", "pcmpeqd xmm5, xmm5",
            out("rax") _, out("rcx") _, out("rdx") _, out("r8") _, out("r9") _, out("r10") _, out("r11") _,
            out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _, out("xmm4") _, out("xmm5") _);
    }
}

/// The game's first bytes of the interpreter, then code that mixes the arguments, so any lost register shows.
#[test]
fn the_interpreter_loses_nothing() {
    let entry = [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x56, 0x57, 0x55, 0x53, 0x48, 0x81, 0xec, 0xd8, 0x04, 0x00, 0x00];
    assert!(game()[INTERPRET_BODY as usize - 19..].starts_with(&entry));
    let site = room() + 0x550;
    let mut c = [&entry[..], &INTERPRET_BODY_EXPECT[..13]].concat();
    c.extend([0x48, 0x8d, 0x04, 0x11]); // lea rax,[rcx+rdx]
    c.extend([0x4c, 0x01, 0xc0, 0x4c, 0x01, 0xc8]); // add rax,r8; add rax,r9
    c.extend([0xc5, 0xf9, 0x6f, 0xb4, 0x24, 0xc0, 0x04, 0x00, 0x00]); // vmovdqa xmm6,[rsp+4c0h]
    c.extend([0x48, 0x81, 0xc4, 0xd8, 0x04, 0x00, 0x00, 0x5b, 0x5d, 0x5f, 0x5e, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3]);
    assert!(super::write(site, &c));
    let f: extern "win64" fn(u64, u64, u64, u64) -> u64 = unsafe { std::mem::transmute(site) };
    let a = THREAD.as_ptr() as u64;
    assert_eq!(f(a, 0x20000, 0x3000000, 0x400000000), a + 0x4_0302_0000);
    let (body, there) = (site + 19, site + 0xab0);
    assert!(super::write(there, &stub(seen as extern "win64" fn(u64) as usize as u64, &INTERPRET_BODY_EXPECT[..INTERPRET_BODY_MOVED], body + 9)));
    assert!(super::write(body, &jump(body, there).unwrap()));
    for _ in 0..1000 {
        assert_eq!(f(a, 0x20000, 0x3000000, 0x400000000), a + 0x4_0302_0000);
    }
    assert_eq!(CALLS.load(Ordering::SeqCst), 1000);
    assert!(jump(body, body + (1 << 40)).is_none());
}

/// What the hook costs each time the game runs a script.
#[test]
fn costs_next_to_nothing() {
    let (module, mut thread) = ([0x702b_4d88u32; 128], [0u64; 16]);
    let frame = [0u64, module.as_ptr() as u64];
    (thread[2], thread[9]) = (1, frame.as_ptr() as u64);
    let t = Instant::now();
    for _ in 0..1_000_000 {
        on_interpret(std::hint::black_box(thread.as_ptr() as u64));
    }
    let ns = t.elapsed().as_nanos() as f64 / 1e6;
    println!("{ns:.1} ns each time");
    assert!(ns < 200.0);
}

/// A script as the game has it in memory (its file, unpacked), with its code found through its own header.
fn real_script(id: u32) -> (Vec<u8>, usize) {
    let folder = std::env::var("SCRIPTS").expect("SCRIPTS");
    let file = std::fs::read(format!("{folder}/{id:08x}.bin")).unwrap();
    let u = |at: usize| u64::from_le_bytes(file[at..at + 8].try_into().unwrap());
    assert_eq!(u(0x10) as u32, id);
    let code = (u(0xe8) & 0xfff_ffff) as usize;
    (file, code)
}

/// Every place the mod changes is what it expects in the game's own scripts, and nothing else moves.
#[test]
fn changes_the_real_scripts() {
    let enc = Encoding::read(game().as_ptr() as u64).unwrap();
    let (story, at) = real_script(STORY);
    assert!(story[at + STORY_CALL as usize..].starts_with(&enc.store(&[CALL_LAUNCHER])));

    let (mut home, at) = real_script(HOME);
    let before = home.clone();
    assert!(home[at + SPARE as usize..][..SPARE_LEN + STAGES_LEN].iter().all(|&b| b == 0), "the spare code is used");
    let (code, sites) = stage_code(&enc, STAGES_AT, MARKS.as_ptr() as u64, MAIL[1].as_ptr() as u64);
    println!("{} steps, {} bytes with the state machine, room for {STAGES_LEN}", sites.len(), code.len() + machine_code(&enc).len());
    assert!(code.len() + machine_code(&enc).len() <= STAGES_LEN && STAGES.len() <= MARKS.len());
    for (site, now, _) in &sites {
        assert!(home[at + *site as usize..].starts_with(now), "{site:#x}");
    }
    ORIG_IS_ACTIVE.store(1, Ordering::SeqCst);
    let home_code = home.as_mut_ptr() as u64 + at as u64;
    assert_eq!(follow_stages(&enc, home_code), Ok(sites.len() + MACHINE_CALLS.len()));
    assert_eq!(follow_stages(&enc, home_code), Ok(sites.len() + MACHINE_CALLS.len()), "a second time");
    std::hint::black_box(&mut home);
    ORIG_IS_ACTIVE.store(0, Ordering::SeqCst);
    let changed = before.iter().zip(&home).enumerate().filter(|(_, (a, b))| a != b).map(|(i, _)| i - at);
    let calls: Vec<usize> = sites.iter().map(|s| s.0 as usize).chain(MACHINE_CALLS.map(|c| c as usize)).collect();
    for i in changed {
        assert!((STAGES_AT as usize..STAGES_AT as usize + STAGES_LEN).contains(&i) || calls.iter().any(|&c| (c..c + 7).contains(&i)), "{i:#x}");
    }
}

/// "Checking Out" is sent as a version the script can find, the one that got furthest; the others stay as they are.
#[test]
fn sends_an_id_the_script_can_find() {
    let row = |id: u32| VERSIONS.iter().position(|r| r.1 == id).unwrap();
    let (a, b) = (row(0xe0f5_9574), row(0x23bf_8778));
    assert_eq!(VERSIONS[a], (0x0a2f_20f8, 0xe0f5_9574, [0x4e4f_6e1e_4d53_8d94, 0xd02b_4051_26a7_29ae]));
    assert_eq!(sent_as(0x0a2f_20f8), 0xe0f5_9574);
    REACHED[b].store(3, Ordering::SeqCst);
    assert_eq!(sent_as(0x0a2f_20f8), 0x23bf_8778);
    REACHED[a].store(3, Ordering::SeqCst);
    assert_eq!(sent_as(0x0a2f_20f8), 0xe0f5_9574, "both done: the first");
    REACHED.iter().for_each(|r| r.store(0, Ordering::SeqCst));
    assert_eq!([sent_as(0x10a6_af1b), sent_as(0xef28_99ea)], [0x10a6_af1b, 0xef28_99ea]);
    assert!(is_ours(0x0a2f_20f8, 0x23bf_8778) && is_ours(5, 5) && !is_ours(0x0a2f_20f8, 0x10a6_af1b) && !is_ours(5, 0));
    // no name in the table is also a record's id: those would have worked already
    assert!(VERSIONS.iter().all(|r| r.0 != r.1 && VERSIONS.iter().all(|q| q.1 != r.0)));
}

/// The two new game calls are commands of the kind the mod can call.
#[test]
fn progress_can_be_asked() {
    let base = game().as_ptr() as u64;
    assert!(is_native(base, LIST_THERE) && is_native(base, HAS_FLAG));
}
