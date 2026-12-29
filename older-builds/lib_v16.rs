// Mission replay: turns Rockstar's own cut "Replay" button back on in GTA 6 (1.0.2.1).
//
// The progress menu lists every story mission under "Story Recap". Each entry has two fields the
// released data never fills in: SelectableHintText (the button's label) and ScriptEventHashParam (the
// mission id sent to the game's scripts when it is pressed). This puts them back, in memory only, for
// missions you have finished. The script service that answers the button is still in the game too, but
// nothing starts it any more, so this also puts that one line back into the story script as it loads (see
// "the replay service" below). Everything after the button press is the game's own code.
//
// It changes no game file. It only patches when the game build and the exact bytes match, and writes
// nothing except replay.log beside this DLL.
//
// Credit: the way this finds the game image is ported from "worldsmith by worldsmithh"
// (GPL-3.0-or-later, https://github.com/worldsmithh/WorldSmithTrainerVI), so this is GPL-3.0-or-later too.

use std::io::Write;
use std::path::PathBuf;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, AtomicU64, Ordering};
use std::time::{Duration, Instant};
use windows_sys::Win32::Foundation::HINSTANCE;
use windows_sys::Win32::System::Diagnostics::Debug::{FlushInstructionCache, ReadProcessMemory, WriteProcessMemory};
use windows_sys::Win32::System::LibraryLoader::GetModuleFileNameW;
use windows_sys::Win32::System::Memory::{
    MEM_COMMIT, MEM_RESERVE, MEMORY_BASIC_INFORMATION, PAGE_EXECUTE_READWRITE, PAGE_GUARD, PAGE_NOACCESS, PAGE_READWRITE, VirtualAlloc, VirtualProtect, VirtualQuery,
};
use windows_sys::Win32::System::ProcessStatus::EnumProcessModules;
use windows_sys::Win32::System::SystemInformation::GetTickCount64;
use windows_sys::Win32::System::SystemServices::DLL_PROCESS_ATTACH;
use windows_sys::Win32::System::Threading::GetCurrentProcess;

// ---- game build 1.0.2.1 ----
const GUID: [u8; 16] = [0xba, 0x12, 0x69, 0x2a, 0x4f, 0xeb, 0x7f, 0x42, 0x4c, 0x4c, 0x44, 0x20, 0x50, 0x44, 0x42, 0x2e];
const AGE: u32 = 1;
const SIZE_OF_IMAGE: u32 = 0x0b06_d000;

/// The progress menu refreshing the highlighted item: (provider, bool).
const REFRESH: u64 = 0x023b_3ed0;
/// Posting an event to the scripts: (queues, channel, event).
const POST: u64 = 0x01b9_6760;
const POST_EXPECT: &[u8] = &[0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x56, 0x57, 0x55, 0x53, 0x48, 0x81, 0xec, 0x78, 0x01, 0x00, 0x00];
const POST_MOVED: usize = 19;
/// Eight pushes, then sub rsp,168h.
const REFRESH_EXPECT: [u8; 15] = [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x56, 0x57, 0x55, 0x53, 0x48, 0x81, 0xec];
/// Is this item unlocked: (evaluator, unlock id) -> bool.
const UNLOCKED: u64 = 0x0238_3270;
const UNLOCKED_EXPECT: [u8; 8] = [0x85, 0xd2, 0x74, 0x0f, 0x48, 0x85, 0xc9, 0x74];
/// Pointer to the script event queues.
const EVENTS: u64 = 0x078a_ef38;

/// The script interpreter: (thread). Frame at thread+0x48: code position, then the running module.
/// VISE puts its own jump over the first 19 bytes, so the hook sits right behind them: the two never meet,
/// whichever comes first. There the thread is still in rcx and nothing has been read from it yet.
const INTERPRET: u64 = 0x03de_2550;
const INTERPRET_BODY: u64 = INTERPRET + 19;
/// vmovdqa [rsp+4c0h],xmm6 (these 9 bytes move out) | cmp byte ptr [rcx+10h],1; jne
const INTERPRET_BODY_EXPECT: [u8; 19] = [0xc5, 0xf9, 0x7f, 0xb4, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x80, 0x79, 0x10, 0x01, 0x0f, 0x85, 0xf8, 0x57, 0x00, 0x00];
const INTERPRET_BODY_MOVED: usize = 9;
const INTERPRET_EXPECT: [u8; 19] = [0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x56, 0x57, 0x55, 0x53, 0x48, 0x81, 0xec, 0xd8, 0x04, 0x00, 0x00];

const MISSIONS_CARD: u32 = 0xde03_4d2f;
const IB_REPLAY: u32 = 0x5248_83f8;
const PROGRESS_MENU: u32 = 0x14b6_ffaa;

static LOG: OnceLock<PathBuf> = OnceLock::new();
static BASE: AtomicU64 = AtomicU64::new(0);
static ORIG_REFRESH: AtomicU64 = AtomicU64::new(0);
static ORIG_POST: AtomicU64 = AtomicU64::new(0);
/// Story script code that was already looked at (patched, or left alone for a reason in the log).
static SEEN_STORY: AtomicU64 = AtomicU64::new(0);
static LAST_COUNTS: AtomicU64 = AtomicU64::new(u64::MAX);
static LAST_LISTENER: AtomicU32 = AtomicU32::new(u32::MAX);

fn log(text: &str) {
    let Some(path) = LOG.get() else { return };
    if std::fs::metadata(path).is_ok_and(|m| m.len() > 8 * 1024 * 1024) {
        let _ = std::fs::remove_file(path);
    }
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
        let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map(|d| d.as_secs_f64()).unwrap_or(0.0);
        let _ = writeln!(f, "[{secs:.3}] {text}");
    }
}

fn read_bytes(at: u64, len: usize) -> Option<Vec<u8>> {
    let mut buf = vec![0u8; len];
    let mut got = 0usize;
    let ok = unsafe { ReadProcessMemory(GetCurrentProcess(), at as *const _, buf.as_mut_ptr().cast(), len, &mut got) };
    (ok != 0 && got == len).then_some(buf)
}

fn read<T: Copy>(at: u64) -> Option<T> {
    let b = read_bytes(at, size_of::<T>())?;
    Some(unsafe { (b.as_ptr() as *const T).read_unaligned() })
}

// ---- find the game image ----
fn is_game(base: u64) -> bool {
    (|| -> Option<bool> {
        if read::<u16>(base)? != 0x5a4d {
            return Some(false);
        }
        let pe = base + u64::from(read::<u32>(base + 0x3c)?);
        if read::<u32>(pe)? != 0x0000_4550 || read::<u16>(pe + 0x18)? != 0x20b {
            return Some(false);
        }
        let opt = pe + 0x18;
        // Larp More Better rebuilds the game as larp.exe: same code at the same addresses, extra sections at the end.
        if read::<u32>(opt + 56)? < SIZE_OF_IMAGE {
            return Some(false);
        }
        let (dbg_rva, dbg_size): (u32, u32) = (read(opt + 112 + 6 * 8)?, read(opt + 112 + 6 * 8 + 4)?);
        for k in 0..(dbg_size / 28).min(16) {
            let entry = base + u64::from(dbg_rva) + u64::from(k) * 28;
            if read::<u32>(entry + 12)? != 2 {
                continue;
            }
            let cv = base + u64::from(read::<u32>(entry + 20)?);
            if read::<u32>(cv)? != 0x5344_5352 {
                continue;
            }
            return Some(read::<[u8; 16]>(cv + 4)? == GUID && read::<u32>(cv + 20)? == AGE);
        }
        Some(false)
    })()
    .unwrap_or(false)
}

fn find_game() -> Option<u64> {
    let mut mods = [std::ptr::null_mut(); 2048];
    let mut need = 0u32;
    let mut cands: Vec<u64> = Vec::new();
    if unsafe { EnumProcessModules(GetCurrentProcess(), mods.as_mut_ptr(), size_of_val(&mods) as u32, &mut need) } != 0 {
        cands.extend(mods[..(need as usize / size_of::<usize>()).min(mods.len())].iter().map(|&m| m as u64));
    }
    let mut at = 0x1_0000u64;
    while at < 0x7fff_ffff_0000 {
        let mut mbi: MEMORY_BASIC_INFORMATION = unsafe { std::mem::zeroed() };
        if unsafe { VirtualQuery(at as *const _, &mut mbi, size_of::<MEMORY_BASIC_INFORMATION>()) } == 0 {
            break;
        }
        let b = mbi.BaseAddress as u64;
        if mbi.State == MEM_COMMIT && mbi.Protect & (PAGE_NOACCESS | PAGE_GUARD) == 0 && b % 0x1_0000 == 0 {
            cands.push(b);
        }
        at = b + (mbi.RegionSize as u64).max(0x1000);
    }
    cands.into_iter().find(|&b| is_game(b))
}

fn alloc_near(target: u64) -> Option<u64> {
    let start = target & !0xffff;
    for k in 1..16_000u64 {
        let at = start.checked_sub(k * 0x1_0000)?;
        let p = unsafe { VirtualAlloc(at as *const _, 0x1000, MEM_COMMIT | MEM_RESERVE, PAGE_EXECUTE_READWRITE) };
        if !p.is_null() {
            return Some(p as u64);
        }
    }
    None
}


fn write_u32(at: u64, v: u32) -> bool {
    let mut n = 0usize;
    unsafe { WriteProcessMemory(GetCurrentProcess(), at as *const _, (&v as *const u32).cast(), 4, &mut n) != 0 && n == 4 }
}

// ---- the progress list ----
// entry: +0x10 unlock evaluator, +0x18 id, +0x1c unlock id
// group: also +0x6c child count, +0x70 children;  mission: also +0x60 button label, +0x64 script event value
fn children(count_at: u64, list_at: u64) -> Vec<u64> {
    let n = read::<u32>(count_at).unwrap_or(0).min(512) as usize;
    let Some(list) = read::<u64>(list_at).filter(|&p| p != 0) else { return Vec::new() };
    let Some(raw) = read_bytes(list, n * 8) else { return Vec::new() };
    raw.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).filter(|&p| p != 0).collect()
}

fn find_group(list: Vec<u64>, id: u32, depth: u32) -> Option<u64> {
    for node in &list {
        if read::<u32>(node + 0x18) == Some(id) {
            return Some(*node);
        }
    }
    if depth == 0 {
        return None;
    }
    // topic > card: the missions card is at the second level.
    list.into_iter().find_map(|n| find_group(children(n + 0x6c, n + 0x70), id, depth - 1))
}

fn restore(provider: u64) -> Option<()> {
    let base = BASE.load(Ordering::SeqCst);
    let root = read::<u64>(provider + 0x50).filter(|&p| p != 0)?;
    let card = find_group(children(root + 0xc, root + 0x10), MISSIONS_CARD, 1)?;
    let unlocked: extern "system" fn(u64, u32) -> u8 = unsafe { std::mem::transmute(base + UNLOCKED) };
    let (mut total, mut on, mut odd) = (0u64, 0u64, 0u64);
    // card > groups > subgroups > filters > chapters > missions. Missions have no child list of their own.
    let mut chapters = vec![card];
    for _ in 0..4 {
        chapters = chapters.into_iter().flat_map(|n| children(n + 0x6c, n + 0x70)).collect();
    }
    let n_chapters = chapters.len();
    for chapter in chapters {
        for m in children(chapter + 0x6c, chapter + 0x70) {
            let (Some(eval), Some(id), Some(unlock)) = (read::<u64>(m + 0x10), read::<u32>(m + 0x18), read::<u32>(m + 0x1c)) else { continue };
            let (Some(label), Some(value)) = (read::<u32>(m + 0x60), read::<u32>(m + 0x64)) else { continue };
            total += 1;
            // Anything already in there that is not ours belongs to the game: leave it alone.
            if eval == 0 || unlock == 0 || !((label == 0 && value == 0) || (label == IB_REPLAY && value == id)) {
                odd += 1;
                continue;
            }
            let want = if unlocked(eval, unlock) != 0 { (IB_REPLAY, id) } else { (0, 0) };
            on += u64::from(want.0 != 0);
            if (label, value) != want {
                write_u32(m + 0x64, want.1);
                write_u32(m + 0x60, want.0);
            }
        }
    }
    let counts = total << 40 | on << 20 | odd;
    if LAST_COUNTS.swap(counts, Ordering::SeqCst) != counts {
        log(&format!("Story Recap: {total} missions in {n_chapters} chapters, {on} finished and given a Replay button, {odd} left alone"));
    }
    let l = listener(base);
    if LAST_LISTENER.swap(l, Ordering::SeqCst) != l {
        log(match l {
            1 => "the game's own replay script has its PROGRESS_MENU queue open",
            0 => "no script has opened a PROGRESS_MENU queue: the button would do nothing",
            _ => "could not read the script event queues",
        });
    }
    Some(())
}

/// Does the scripts' event table have a queue for PROGRESS_MENU? 1 yes, 0 no, 2 unreadable.
/// (Same table walk as the game's own post routine: groups of 16 tag bytes and 16 twelve-byte slots.)
fn listener(base: u64) -> u32 {
    (|| -> Option<u32> {
        let q = read::<u64>(base + EVENTS).filter(|&p| p != 0)?;
        let groups = read::<u32>(q + 0x38)?;
        if groups == 0 {
            return Some(0);
        }
        let table = read::<u64>(q + 0x40)?;
        let mut g = (PROGRESS_MENU >> 7) & (groups - 1);
        for _ in 0..groups.min(4096) {
            let raw = read_bytes(table + u64::from(g) * 0xd0, 0xd0)?;
            for k in 0..16 {
                let key = u32::from_le_bytes(raw[16 + k * 12..20 + k * 12].try_into().unwrap());
                if raw[k] == (PROGRESS_MENU & 0x7f) as u8 && key == PROGRESS_MENU {
                    return Some(1);
                }
            }
            if raw[..16].contains(&0x80) {
                return Some(0);
            }
            g = (g + 1) & (groups - 1);
        }
        Some(0)
    })()
    .unwrap_or(2)
}

extern "system" fn on_refresh(provider: u64, flag: u64) {
    let _ = std::panic::catch_unwind(|| restore(provider));
    let f: extern "system" fn(u64, u64) = unsafe { std::mem::transmute(ORIG_REFRESH.load(Ordering::SeqCst)) };
    f(provider, flag);
}

extern "system" fn on_post(queues: u64, channel: u32, event: u64, d: u64) -> u64 {
    if channel == PROGRESS_MENU {
        let _ = std::panic::catch_unwind(|| {
            let v: Vec<u32> = (0..5).map(|i| read(event + i * 4).unwrap_or(0)).collect();
            let name = v[0];
            log(&format!("menu event {name:08x}: position {}, mission {:08x}, {:08x} {:08x}{}", v[1], v[2], v[3], v[4], if name == 0xb841_988c { " (button pressed)" } else { "" }));
        });
    }
    let f: extern "system" fn(u64, u32, u64, u64) -> u64 = unsafe { std::mem::transmute(ORIG_POST.load(Ordering::SeqCst)) };
    f(queues, channel, event, d)
}

// ---- following a replay (logging only) ----
// The added script code leaves its marks here: replay mode, then the mission's id (two halves).
static MAIL: [AtomicU64; 3] = [AtomicU64::new(0), AtomicU64::new(0), AtomicU64::new(0)];
/// One mark per entry of STAGES: 1 when the game got there, back to 0 once it is in the log.
static MARKS: [AtomicU32; 32] = [const { AtomicU32::new(0) }; 32];
static NEXT_LOOK: AtomicU64 = AtomicU64::new(0);
/// Fast check for script ids seen since the story started, by id % size; the full list is in SCRIPTS.
static SEEN_SCRIPTS: [AtomicU32; 8192] = [const { AtomicU32::new(0) }; 8192];
/// (every id seen, those not yet written down)
static SCRIPTS: std::sync::Mutex<(std::collections::BTreeSet<u32>, Vec<u32>)> = std::sync::Mutex::new((std::collections::BTreeSet::new(), Vec::new()));

/// (script id, times it ran since last written down), while a replay is being followed
static BUSY: [(AtomicU32, AtomicU32); 1024] = [const { (AtomicU32::new(0), AtomicU32::new(0)) }; 1024];

fn count_script(id: u32) {
    for k in 0..8 {
        let (slot, n) = &BUSY[(id as usize + k) % BUSY.len()];
        let there = slot.load(Ordering::Relaxed);
        if there == id || (there == 0 && slot.compare_exchange(0, id, Ordering::Relaxed, Ordering::Relaxed).is_ok()) {
            n.fetch_add(1, Ordering::Relaxed);
            return;
        }
    }
}

/// "id xTimes" for every script that ran since the last call, busiest first.
fn busy_scripts() -> String {
    let mut all: Vec<(u32, u32)> = BUSY.iter().map(|(id, n)| (n.swap(0, Ordering::Relaxed), id.load(Ordering::Relaxed))).filter(|x| x.0 != 0).collect();
    all.sort_unstable_by(|a, b| b.cmp(a));
    all.iter().map(|(n, id)| format!("{id:08x} x{n}")).collect::<Vec<_>>().join(", ")
}

/// The script of the mission "Bricked Up" and the one that starts missions: every place they wake up at.
const TRACED: [u32; 2] = [0x8849_44c2, 0x17ca_1d94];
type Place = (u32, u32, i32);
/// (script, routine, step inside a waiting routine or -2) -> (times since last written down, ever)
static PLACES: std::sync::Mutex<std::collections::BTreeMap<Place, (u32, u32)>> = std::sync::Mutex::new(std::collections::BTreeMap::new());

fn place_text(p: &Place) -> String {
    if p.2 == -2 { format!("{:08x}:{:#x}", p.0, p.1) } else { format!("{:08x}:{:#x} step {}", p.0, p.1, p.2) }
}

/// Where a traced script is about to run. Only checked reads; the frame is {position, module, end of arguments}.
fn trace(id: u32, module: u64, frame: u64) -> Option<()> {
    let at = read::<u64>(frame)?;
    let offset = at.wrapping_sub(read::<u64>(module + 0xe8)?);
    if offset > 0x100_0000 {
        return None;
    }
    // A waiting routine is "enter, 1 argument" and its argument starts with the step it is at.
    let mut step = -2;
    let head = read::<[u8; 3]>(at)?;
    if u16::from_le_bytes([head[0], head[1]]).wrapping_mul(0x3315) == 0x83 && (head[2] ^ 0x85).wrapping_mul(0x6d) >> 4 == 1 {
        if let Some(s) = read::<u64>(frame + 0x10).and_then(|end| read::<u64>(end - 8)).filter(|&a| a > 0x1_0000).and_then(read::<i32>) {
            if (-1..64).contains(&s) {
                step = s;
            }
        }
    }
    let place = (id, offset as u32, step);
    let mut all = PLACES.try_lock().ok()?;
    if all.len() > 4000 {
        return None;
    }
    let n = all.entry(place).or_insert((0, 0));
    n.0 += 1;
    n.1 += 1;
    let first = n.1 == 1;
    drop(all);
    if first {
        log(&format!("  first time at {}", place_text(&place)));
    }
    Some(())
}

/// The places woken up at since the last call, busiest first.
fn busy_places() -> String {
    let Ok(mut all) = PLACES.lock() else { return String::new() };
    let mut now: Vec<(u32, Place)> = all.iter_mut().filter(|x| x.1.0 != 0).map(|(p, n)| (std::mem::take(&mut n.0), *p)).collect();
    drop(all);
    now.sort_unstable_by(|a, b| b.cmp(a));
    now.iter().map(|(n, p)| format!("{} x{n}", place_text(p))).collect::<Vec<_>>().join(", ")
}

fn note_script(id: u32) {
    count_script(id);
    let slot = &SEEN_SCRIPTS[id as usize % SEEN_SCRIPTS.len()];
    if slot.load(Ordering::Relaxed) != id {
        if let Ok(mut s) = SCRIPTS.try_lock() {
            if s.0.insert(id) {
                s.1.push(id);
            }
            slot.store(id, Ordering::Relaxed);
        }
    }
}

/// Four times a second: what the service is doing. Fields are 8 bytes into an object.
fn look() {
    if let Ok(mut s) = SCRIPTS.try_lock() {
        if !s.1.is_empty() {
            let ids: Vec<String> = s.1.drain(..).map(|i| format!("{i:08x}")).collect();
            log(&format!("scripts first run: {}", ids.join(" ")));
        }
    }
}

/// Calls inside the mission runner (script 17ca1d94) that each show how far a mission start got. Each one goes
/// through a few lines of new script code that leave a mark and then make the very same call.
/// (where, called script by import number, called code, values passed, value returned, note the mission id, text)
type Stage = (u32, u8, u32, u8, bool, bool, &'static str);
const STAGES: &[Stage] = &[
    (0x2b907c, 0, 0x213ebf, 2, false, true, "request taken, reading the mission's data"),
    (0x2b934e, 0, 0x0d83c2, 0, false, false, ""), // returns 8 values: not followed
    (0x2b966f, 0, 0x0d7fe0, 2, true, false, "asking for the story to restart into this mission"),
    (0x2c1515, 1, 0x2478f4, 1, false, false, "after the restart: a waiting mission was found"),
    (0x2e12cd, 0, 0x213ebf, 2, false, true, "after the restart: reading the mission's data"),
    (0x2e1438, 1, 0x247922, 2, false, false, "STOPPED: the mission's data was not found, or it was cancelled"),
    (0x2e1549, 0, 0x2dce66, 1, false, false, "data read, starting the mission"),
    (0x2dcfe9, 0, 0x12e818, 1, false, false, "STOPPED: nothing here can start missions"),
    (0x2dd0e9, 0, 0x12e818, 1, false, false, "STOPPED: cancelled while preparing"),
    (0x2dd105, 0, 0x12e818, 1, false, false, "STOPPED: the mission refused to start"),
    (0x2dd120, 0, 0x0d7c2b, 2, true, false, "the mission agreed to start"),
    (0x2dd18e, 0, 0x24ee2c, 2, false, false, "getting everything ready (1)"),
    (0x2dd624, 0, 0x0d82d1, 3, false, false, "phase 3 set early"),
    (0x2dd743, 0, 0x12e818, 1, false, false, "STOPPED: cancelled while loading the mission script"),
    (0x2dd776, 0, 0x12e818, 1, false, false, "STOPPED: the mission script did not load or start"),
    (0x2dd8af, 0, 0x24ee2c, 2, false, false, "the mission has its thread, getting everything ready (2)"),
    (0x2dd988, 0, 0x12e818, 1, false, false, "STOPPED: refused after loading"),
    (0x2dda39, 0, 0x28660d, 1, false, false, "waiting for the loading screen"),
    (0x2ddb03, 0, 0x12e818, 1, false, false, "STOPPED: cancelled during the loading screen"),
    (0x2ddb24, 0, 0x12e818, 1, false, false, "STOPPED: the mission script ended during the loading screen"),
    (0x2ddb48, 0, 0x299ac4, 3, true, false, "waiting for the mission script to answer"),
    (0x2ddbc4, 0, 0x12e818, 1, false, false, "STOPPED: cancelled while waiting for the answer"),
    (0x2ddbdf, 0, 0x12e818, 1, false, false, "STOPPED: the mission script gave no answer"),
    (0x2ddbf7, 0, 0x193bb2, 2, false, false, "the mission exists and was told to load"),
    (0x2ddc3e, 0, 0x12e818, 1, false, false, "STOPPED: the mission was already over"),
    (0x2ddcd0, 0, 0x0d82d1, 3, false, false, "prepared: letting go of the loading screen"),
    (0x2ddcf0, 0, 0x0d82d1, 3, false, false, "nothing left to wait for"),
    (0x2dddc6, 0, 0x0caa2d, 3, false, false, "the starter is done: the mission now has to load and start by itself"),
    (0x1ea3a5, 0, 0x0d82d1, 3, false, false, "THE MISSION SCRIPT IS OVER"),
];

/// The new code for all stages, to sit at `at` in the script, and per stage: (where, call now, call wanted).
fn stage_code(enc: &Encoding, at: u32, marks: u64, mission: u64) -> (Vec<u8>, Vec<(u64, Vec<u8>, Vec<u8>)>) {
    let call = |module: u8, to: u32| {
        let t = to.to_le_bytes();
        enc.store(&[(0x85, &[module, t[0], t[1], t[2], t[3]])])
    };
    let (mut code, mut sites) = (Vec::new(), Vec::new());
    for (i, &(site, module, to, args, returns, id, _)) in STAGES.iter().enumerate() {
        if args == 0 {
            continue;
        }
        sites.push((u64::from(site), call(module, to), call(0, at + code.len() as u32)));
        code.extend(enc.store(&[
            (0x83, &[args << 4]),                             // enter
            (0x30, &(marks + i as u64 * 4).to_le_bytes()),    // marks[i] = 1
            (0x22, &[]),
            (0x73, &[0]),
        ]));
        if id {
            code.extend(enc.store(&[
                (0x30, &mission.to_le_bytes()),               // mission = argument 1 -> +0x20 -> first 16 bytes
                (0x03, &[]),
                (0x56, &[0x20]),
                (0x40, &[0, 0x10]),
                (0x76, &[0, 0x10]),
            ]));
        }
        for n in 0..args {
            code.extend(enc.store(&[(0x02 + u16::from(n), &[])]));
        }
        code.extend(call(module, to));
        code.extend(enc.store(&[(if returns { 0x91 } else { 0x90 }, &[])]));
    }
    (code, sites)
}

/// Follows the stages in the loaded service script. Only for the log: any surprise leaves that call alone.
fn follow_stages(enc: &Encoding, home_code: u64) -> Result<usize, String> {
    let (mut code, mut sites) = stage_code(enc, STAGES_AT, MARKS.as_ptr() as u64, MAIL[1].as_ptr() as u64);
    // Only if the game function it is shown through is hooked: otherwise the number would mean nothing.
    if ORIG_IS_ACTIVE.load(Ordering::SeqCst) != 0 {
        let (old, new) = (MACHINE_STEP.to_le_bytes(), (STAGES_AT + code.len() as u32).to_le_bytes());
        for site in MACHINE_CALLS {
            sites.push((site, enc.store(&[(0x85, &[0, old[0], old[1], old[2], old[3]])]), enc.store(&[(0x85, &[0, new[0], new[1], new[2], new[3]])])));
        }
        code.extend(machine_code(enc));
    }
    if code.len() > STAGES_LEN {
        return Err("the code does not fit".into());
    }
    let to = home_code + u64::from(STAGES_AT);
    let there = read_bytes(to, STAGES_LEN).ok_or("cannot read the spare code")?;
    if there.iter().any(|&b| b != 0) && !there.starts_with(&code) {
        return Err("the space is not empty".into());
    }
    if !write_code(to, &code) || read_bytes(to, code.len()).as_ref() != Some(&code) {
        return Err("could not write the code".into());
    }
    let mut done = 0;
    for (site, now, want) in sites {
        let there = read_bytes(home_code + site, now.len());
        if there.as_ref() == Some(&want) || (there.as_ref() == Some(&now) && write_code(home_code + site, &want)) {
            done += 1;
        } else {
            log(&format!("  not following the call at {site:#x}: {there:02x?}"));
        }
    }
    Ok(done)
}

// ---- what state the launched mission is in (logging only) ----
// Every mission is a small state machine in 17ca1d94: 1 loading what it needs, 2 loading, 3 asleep until its
// conditions hold, 5 loading its script, 6 loaded, 7 running, 11 over. Both calls that move it (0x21a343, machine,
// event) go through new code that shows the machine to this mod with a call the game ignores: "is thread X active"
// with a number no thread has.
const MACHINE_CALLS: [u64; 2] = [0x2e_7443, 0x2e_747e];
const MACHINE_STEP: u32 = 0x21_a343;
const IS_ACTIVE: u64 = 0x04a8_8f70;
const IS_ACTIVE_EXPECT: [u8; 9] = [0x56, 0x48, 0x83, 0xec, 0x20, 0x83, 0x79, 0x10, 0x00];
/// Do this mission's conditions hold: (thread) -> bool.
const MAY_RUN: u64 = 0x04a8_3660;
const MAY_RUN_EXPECT: [u8; 10] = [0x56, 0x57, 0x48, 0x83, 0xec, 0x28, 0x83, 0x79, 0x10, 0x00];
const THREADS: u64 = 0x0a92_2ec8;
const CONDITIONS: u64 = 0x0a92_2c08;
const CONDITION_KEY: u64 = 0x0525_8940;
const SHOW_BEFORE: u32 = 0xfee1_0001;
const SHOW_AFTER: u32 = 0xfee1_0002;
/// machine object, event
static SHOWN: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
static ORIG_IS_ACTIVE: AtomicU64 = AtomicU64::new(0);
static ORIG_MAY_RUN: AtomicU64 = AtomicU64::new(0);
/// thread -> (state, flags, may run: 0 no, 1 yes, 2 not asked)
static MACHINES: std::sync::Mutex<std::collections::BTreeMap<u32, (i32, u32, u8)>> = std::sync::Mutex::new(std::collections::BTreeMap::new());
static LINES_LEFT: AtomicU32 = AtomicU32::new(400);
/// The launched mission's thread, once seen.
static MISSION_THREAD: AtomicU32 = AtomicU32::new(0);

fn machine_code(enc: &Encoding) -> Vec<u8> {
    let show = |number: u32| {
        let native = (IS_ACTIVE as u32).to_le_bytes();
        enc.store(&[
            (0x30, &(SHOWN[0].as_ptr() as u64).to_le_bytes()), (0x02, &[]), (0x74, &[0]), // shown[0] = machine
            (0x30, &(SHOWN[1].as_ptr() as u64).to_le_bytes()), (0x03, &[]), (0x73, &[0]), // shown[1] = event
            (0x2e, &number.to_le_bytes()),
            (0x8b, &[native[0], native[1], native[2], native[3], 1, 1]),
            (0x80, &[]),
        ])
    };
    let to = MACHINE_STEP.to_le_bytes();
    let mut code = enc.store(&[(0x83, &[0x20])]);
    code.extend(show(SHOW_BEFORE));
    code.extend(enc.store(&[(0x02, &[]), (0x03, &[]), (0x85, &[0, to[0], to[1], to[2], to[3]])]));
    code.extend(show(SHOW_AFTER));
    code.extend(enc.store(&[(0x90, &[])]));
    code
}

/// (program id, mode, running, asked for) of a script thread, or nothing if it is gone.
fn thread_info(thread: u32) -> Option<([u64; 2], u32, u8, u8)> {
    let t = read::<u64>(BASE.load(Ordering::SeqCst) + THREADS).filter(|&p| p != 0)?;
    let stamp = read::<u32>(read::<u64>(t + 0x28)? + u64::from(thread >> 8) * 4)?;
    if (stamp ^ (thread << 24)) & 0x7f00_0000 != 0 {
        return None;
    }
    let at = read::<u64>(t).filter(|&p| p != 0)? + u64::from(thread >> 8) * u64::from(read::<u32>(t + 8)?);
    Some((read(at + 8)?, read(at)?, read(at + 0x50)?, read(at + 0x52)?))
}

fn is_mission(program: &[u64; 2]) -> bool {
    program[0] != 0 && program[0] == MAIL[1].load(Ordering::SeqCst) && program[1] == MAIL[2].load(Ordering::SeqCst)
}

fn thread_text(thread: u32) -> String {
    match thread_info(thread) {
        Some((p, mode, run, asked)) => format!("{}{:016x}-{:016x}, thread {thread:x}, mode {mode}, run {run}, asked {asked}", if is_mission(&p) { "THE MISSION " } else { "" }, p[0], p[1]),
        None => format!("thread {thread:x} (gone)"),
    }
}

/// Lines about other missions are limited, those about the launched one are not.
fn may_log(thread: u32) -> bool {
    if thread_info(thread).is_some_and(|t| is_mission(&t.0)) {
        MISSION_THREAD.store(thread, Ordering::SeqCst);
        return true;
    }
    LINES_LEFT.try_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1)).is_ok()
}

fn show_machine(after: bool) -> Option<()> {
    let (machine, event) = (SHOWN[0].load(Ordering::SeqCst), SHOWN[1].load(Ordering::SeqCst) as u32 as i32);
    let state = read::<i32>(machine + 8 + 8)?;
    let mission = read::<u64>(machine + 8 + 0x18).filter(|&p| p != 0)?;
    let (thread, flags) = (read::<u32>(mission + 8 + 0x48)?, read::<u32>(mission + 8 + 0x80)?);
    if !after {
        if event != -1 && thread_info(thread).is_some_and(|t| is_mission(&t.0)) {
            log(&format!("    event {event} for the mission, in state {state}"));
        }
        return Some(());
    }
    let mut all = MACHINES.try_lock().ok()?;
    let old = all.get(&thread).copied();
    let asked = old.map_or(2, |o| o.2);
    all.insert(thread, (state, flags, asked));
    drop(all);
    if old.is_none_or(|o| o.0 != state || o.1 != flags) || event != -1 {
        if may_log(thread) {
            let from = old.map_or("new".into(), |o| o.0.to_string());
            log(&format!("  state {from} -> {state} (event {event}, flags {flags:x}): {}", thread_text(thread)));
        }
    }
    Some(())
}

extern "system" fn on_is_active(ctx: u64) {
    // {arguments, results, ..}
    unsafe {
        let n = **(ctx as *const *const u32);
        if n == SHOW_BEFORE || n == SHOW_AFTER {
            let _ = std::panic::catch_unwind(|| show_machine(n == SHOW_AFTER));
            **((ctx + 8) as *const *mut u64) = 0;
            return;
        }
        let f: extern "system" fn(u64) = std::mem::transmute(ORIG_IS_ACTIVE.load(Ordering::SeqCst));
        f(ctx);
    }
}

extern "system" fn on_may_run(ctx: u64) {
    unsafe {
        let thread = **(ctx as *const *const u32);
        let f: extern "system" fn(u64) = std::mem::transmute(ORIG_MAY_RUN.load(Ordering::SeqCst));
        f(ctx);
        let yes = **((ctx + 8) as *const *const u64) != 0;
        let _ = std::panic::catch_unwind(|| {
            let Ok(mut all) = MACHINES.try_lock() else { return };
            let m = all.entry(thread).or_insert((-1, 0, 2));
            let changed = m.2 != u8::from(yes);
            m.2 = u8::from(yes);
            drop(all);
            if changed && may_log(thread) {
                log(&format!("  conditions {}: {}", if yes { "hold" } else { "do NOT hold" }, thread_text(thread)));
                if !yes && MISSION_THREAD.load(Ordering::SeqCst) == thread {
                    log(&format!("    its conditions: {}", conditions(thread).unwrap_or("could not be read".into())));
                }
            }
        });
    }
}

// ---- ammo ----
// A replayed mission starts without any ammo. Once it runs, every gun the player has that is completely empty gets
// a few magazines, every time it is empty, the way the game's own script 08d17348:0x66a338 tops up a gun.
// Ids of weapons: the lists of Kerosene and of WorldSmith (see Credit). Ids that are no gun are skipped.
const PLAYER_PED: u64 = 0x0450_4480; // () -> ped
const OWNS: u64 = 0x04a8_81d0; // (ped, weapon, -1, 0) -> bool
const AMMO_TYPE: u64 = 0x04a8_4fb0; // (ped, weapon) -> type
const AMMO_COUNT: u64 = 0x04a8_4f50; // (ped, type) -> count
const CLIP_SIZE: u64 = 0x04a8_4160; // (ped, weapon) -> count
const GIVE_AMMO: u64 = 0x04a9_0910; // (ped, type, count, reason)
const CHARACTER: u64 = 0x04bc_dd80; // (ped) -> character
const CHARACTER_ID: u64 = 0x04bc_de10; // (character) -> id
const AMMO_NATIVES: [u64; 8] = [PLAYER_PED, OWNS, AMMO_TYPE, AMMO_COUNT, CLIP_SIZE, GIVE_AMMO, CHARACTER, CHARACTER_ID];
/// Where a command checks its number of arguments: after 7 bytes for PLAYER_PED, 6 for the others.
const NATIVE_CHECKS: [u8; 4] = [0x83, 0x79, 0x10, 0x00];
const REASON: u64 = 0x4eb1_d11a;
const MAGAZINES: i32 = 5;
/// In a replay the game answers 0 for the magazine size of every gun (v12 log), so then this many rounds.
const ROUNDS: i32 = 90;
static AMMO_ON: AtomicU32 = AtomicU32::new(0);
static NEXT_AMMO: AtomicU64 = AtomicU64::new(0);
/// For the log only, each per character: how often a kind of ammo was given, the guns seen; and who was last played.
static GIVEN: std::sync::Mutex<Ammo> = std::sync::Mutex::new(Ammo { given: Vec::new(), seen: Vec::new(), who: 0 });
struct Ammo {
    given: Vec<((u32, u32), u32)>,
    seen: Vec<(u32, u32)>,
    who: u32,
}

impl Ammo {
    /// Counts one more gift; true for the first three, which are logged.
    fn count(&mut self, who: u32, kind: u32) -> bool {
        let at = self.given.iter().position(|g| g.0 == (who, kind)).unwrap_or_else(|| {
            self.given.push(((who, kind), 0));
            self.given.len() - 1
        });
        self.given[at].1 += 1;
        self.given[at].1 <= 3
    }

    fn first_sight(&mut self, who: u32, gun: u32) -> bool {
        let new = !self.seen.contains(&(who, gun));
        if new {
            self.seen.push((who, gun));
        }
        new
    }
}

/// Lucia and Jason carry their own ammo, so nothing given to one counts for the other, and an empty gun is filled
/// every time (up to v15: once per kind for both together, so whoever came second got none).
fn rounds_to_give(kind: u32, count: i32, clip: i32) -> Option<i32> {
    (kind != 0 && count <= 0).then(|| if (1..=100).contains(&clip) { clip * MAGAZINES } else { ROUNDS })
}
const GUNS: &[u32] = &[
    0x015e_d820, 0x01a4_0e9b, 0x01b4_2dd9, 0x0208_ac5f, 0x027d_f103, 0x062a_5e7f, 0x06a2_16bd, 0x07cf_1f5a,
    0x0905_edb5, 0x0a1a_9ed3, 0x0cfb_4649, 0x0d8d_730a, 0x0e1e_5fb9, 0x0ef7_f5b4, 0x13a8_dc79, 0x185a_e7b8,
    0x1cdd_313e, 0x1d1e_abbb, 0x1e83_bcdb, 0x1ea1_a5f8, 0x1f1a_340c, 0x1fef_3cbd, 0x2107_acb4, 0x218c_bd7d,
    0x2304_6c43, 0x241c_85a2, 0x243a_8090, 0x2478_4cf6, 0x2479_75d7, 0x25dc_bacc, 0x25ea_e03c, 0x260e_29a8,
    0x2677_c539, 0x2874_e26d, 0x298d_4e30, 0x29a3_6c83, 0x29e4_8687, 0x29eb_8ae0, 0x2ac4_081f, 0x2ada_4ba0,
    0x2b14_d923, 0x2b9f_448b, 0x2e30_4df6, 0x2e40_179c, 0x2eda_fb4b, 0x2f75_6162, 0x2f82_4957, 0x300a_ea9f,
    0x3043_58ed, 0x3053_ef4e, 0x3058_d715, 0x318e_1251, 0x3229_39ed, 0x331e_81bd, 0x34af_1db6, 0x362c_337e,
    0x369b_15fb, 0x3a06_d479, 0x3a7f_4de1, 0x3aa9_ef96, 0x3ae8_5d33, 0x3b20_9582, 0x3bb4_edf6, 0x3c46_58e4,
    0x3cce_9a46, 0x3db0_3763, 0x3def_9f33, 0x3e02_3216, 0x3fe3_e5e2, 0x40a0_9237, 0x40c2_bfb8, 0x42a2_194a,
    0x433e_022d, 0x44b3_e022, 0x457b_fa09, 0x47da_1db2, 0x4828_1305, 0x48e8_4f9c, 0x4969_611c, 0x49b2_0f3c,
    0x49c9_c264, 0x4acf_c529, 0x4bef_5d10, 0x4caa_58ea, 0x4f9e_6ace, 0x517a_b3f0, 0x534c_170a, 0x5357_41a4,
    0x54be_4720, 0x5523_0e04, 0x5595_784f, 0x5694_b416, 0x573f_e73a, 0x57b9_9612, 0x57f8_c9b6, 0x5875_b5dc,
    0x58a6_daa2, 0x5920_42f5, 0x5b5c_4885, 0x5bcc_9b46, 0x5c8d_3fbb, 0x5cdd_cf5f, 0x5dd5_e66d, 0x5ea6_e528,
    0x6160_8186, 0x61c6_ef2d, 0x6231_5124, 0x6323_18ec, 0x6370_1876, 0x6390_0e61, 0x6531_e559, 0x665a_20b5,
    0x6a30_89e9, 0x6b44_efe1, 0x6b99_2eee, 0x6d3c_24f6, 0x6d5e_5545, 0x6ee1_85ac, 0x7074_ffef, 0x7115_d13a,
    0x72d1_da9d, 0x72e7_b75c, 0x731a_673b, 0x7351_511c, 0x73c0_e6bd, 0x74c2_bed3, 0x74fb_f8d2, 0x7537_da1a,
    0x7708_0f3e, 0x78f7_8bad, 0x796a_1f2a, 0x79ed_8f18, 0x7a06_f871, 0x7b06_c824, 0x7b7a_2465, 0x7b80_6ace,
    0x7c99_88a1, 0x7d03_1916, 0x7da4_8f3f, 0x7f02_43fe, 0x817f_229b, 0x820c_695b, 0x82ac_e2d4, 0x83b3_9584,
    0x83e0_1a9b, 0x848f_20fb, 0x857a_5cd9, 0x862c_ad44, 0x86f4_cc1d, 0x8869_50ec, 0x8899_6b66, 0x88df_12fd,
    0x8a47_693c, 0x8a54_5ec9, 0x8b79_a666, 0x8d61_85fc, 0x8fc7_ef8a, 0x9007_14b7, 0x901e_5fdc, 0x9061_7ee6,
    0x9156_5d94, 0x9232_efab, 0x92b2_4a47, 0x92f5_e3a1, 0x98e7_9c22, 0x98fd_64c0, 0x9a4e_3d8b, 0x9a60_5b86,
    0x9b1c_613c, 0x9b87_7501, 0x9bad_fc50, 0x9bfb_ea47, 0x9c77_67fe, 0x9cc2_b16e, 0x9dcf_0ea2, 0x9fca_d864,
    0x9fef_19bc, 0xa0f6_d6a7, 0xa13b_cf8e, 0xa17b_7528, 0xa1a4_10af, 0xa2fb_1cae, 0xa3a5_3e1c, 0xa4c5_1aae,
    0xa4c7_9bde, 0xa50e_7da7, 0xa602_3444, 0xa856_495a, 0xa8e9_2e55, 0xa92f_0ef8, 0xa96d_4140, 0xaa6e_1bab,
    0xac7c_117b, 0xacbf_3e81, 0xafa6_33bb, 0xb094_2fb7, 0xb205_1b12, 0xb371_b958, 0xb446_5a0d, 0xb46f_4efe,
    0xb4ce_b6bd, 0xb661_7f6e, 0xb77a_8708, 0xb935_906b, 0xba57_f42a, 0xba5c_92a6, 0xbb05_e17e, 0xbb98_e9a9,
    0xbc1a_27db, 0xbcd8_e602, 0xbce9_3fe3, 0xbd56_db74, 0xbd77_38e4, 0xc24e_18bf, 0xc35c_9bf1, 0xc468_68a4,
    0xc4e9_d4ed, 0xc537_7222, 0xc64c_c482, 0xc79a_fbe5, 0xc856_abdf, 0xc85c_8ab8, 0xc911_2b30, 0xc911_bfe8,
    0xc92d_c245, 0xc9b4_2369, 0xcc39_3d09, 0xccca_787d, 0xcd64_ed9f, 0xcecd_88ab, 0xcf33_9c0d, 0xcf54_bb17,
    0xd17e_2826, 0xd188_2243, 0xd20c_3144, 0xd25b_a34b, 0xd39b_acd9, 0xd5b2_8de0, 0xd5cb_e3c6, 0xd61f_5f2d,
    0xd733_b1a7, 0xd75a_bf0b, 0xd8c4_e146, 0xd993_f28b, 0xd9b5_9571, 0xda8c_5bf2, 0xdbf1_6a2e, 0xdc97_2f17,
    0xdd26_fa33, 0xde4a_fad0, 0xe169_7765, 0xe1fd_32e0, 0xe225_6499, 0xe33b_f980, 0xe39f_fe2c, 0xe41e_d6a6,
    0xe62b_e403, 0xe685_e32f, 0xe820_0b5d, 0xe920_3a47, 0xe957_8d10, 0xeaf3_7d56, 0xeba4_bbde, 0xec26_da4a,
    0xecd5_bd09, 0xed6e_6008, 0xedda_1bf8, 0xef09_5c0c, 0xf032_2204, 0xf238_661c, 0xf2fb_85f4, 0xf30b_0622,
    0xf31c_a13a, 0xf52b_6b10, 0xf591_e1d5, 0xf59f_9d17, 0xf685_0eb5, 0xf6a4_9c8c, 0xf6f0_83a9, 0xf802_b279,
    0xf836_34d3, 0xf863_3a63, 0xf8f8_c23c, 0xfa94_b2a7, 0xfb1f_3128, 0xfe23_e55b, 0xfe4f_1686, 0xff62_bc03,
    0xffe8_a461,
];

fn is_native(base: u64, at: u64) -> bool {
    read_bytes(base + at, 11).is_some_and(|b| b[6..10] == NATIVE_CHECKS || b[7..11] == NATIVE_CHECKS)
}

/// Runs one of the game's script commands, on the game's script thread only.
unsafe fn native(at: u64, args: &[u64]) -> [u64; 2] {
    #[repr(C)]
    struct Call {
        args: *const u64,
        results: *mut u64,
        count: i32,
        results_count: i32,
    }
    let mut a = [0u64; 16];
    a[..args.len()].copy_from_slice(args);
    let mut r = [0u64; 16];
    let mut call = Call { args: a.as_ptr(), results: r.as_mut_ptr(), count: args.len() as i32, results_count: 2 };
    unsafe {
        let f: extern "system" fn(*mut Call) = std::mem::transmute(BASE.load(Ordering::SeqCst) + at);
        f(&mut call);
    }
    [r[0], r[1]]
}

// ---- loading a save ----
// Only watched, never touched: what the pause menu's own Load Game does, so that quitting a replay can do it too.
const LOAD_SLOT: u64 = 0x078c_b760; // then its step, 5 = waiting for a choice
const LOAD_MARK: u64 = 0x09df_77c0; // byte: a save is being loaded; +8 the story to start
static LAST_LOAD: AtomicU64 = AtomicU64::new(u64::MAX);
static NEXT_LOAD: AtomicU64 = AtomicU64::new(0);

fn watch_load() -> Option<()> {
    let base = BASE.load(Ordering::SeqCst);
    let (slot, step) = (read::<i32>(base + LOAD_SLOT)?, read::<u32>(base + LOAD_SLOT + 4)?);
    let (mark, story) = (read::<u8>(base + LOAD_MARK)?, read::<u32>(base + LOAD_MARK + 8)?);
    let now = u64::from(slot as u32 & 0xffff) | u64::from(step & 0xff) << 16 | u64::from(mark) << 24 | u64::from(story) << 32;
    if LAST_LOAD.swap(now, Ordering::SeqCst) != now {
        log(&format!("  load game: slot {slot}, step {step}, loading {mark}, story {story:08x}"));
    }
    Some(())
}

/// Called often on the script thread; looks every 2 seconds, only while the replayed mission runs.
fn refill() -> Option<()> {
    let mission = MISSION_THREAD.load(Ordering::SeqCst);
    if mission == 0 || MACHINES.try_lock().ok()?.get(&mission)?.0 != 7 {
        return None;
    }
    let mut given = GIVEN.try_lock().ok()?;
    unsafe {
        let ped = native(PLAYER_PED, &[]);
        if ped[0] == 0 {
            return None;
        }
        let who = native(CHARACTER_ID, &native(CHARACTER, &ped))[0] as u32;
        if who != given.who {
            given.who = who;
            log(&format!("  playing as {who:08x} ({})", match who { 0xd058_819f => "Lucia", 0x072b_3ff4 => "Jason", _ => "someone else" }));
        }
        for &gun in GUNS {
            let g = u64::from(gun);
            if native(OWNS, &[ped[0], ped[1], g, 0xffff_ffff, 0])[0] & 0xff == 0 {
                continue;
            }
            let kind = native(AMMO_TYPE, &[ped[0], ped[1], g])[0] as u32;
            let clip = native(CLIP_SIZE, &[ped[0], ped[1], g])[0] as i32;
            let count = if kind != 0 { native(AMMO_COUNT, &[ped[0], ped[1], u64::from(kind)])[0] as i32 } else { 0 };
            if given.first_sight(who, gun) {
                log(&format!("  has gun {gun:08x}: ammo {kind:08x}, {count} left, magazine {clip}"));
            }
            let Some(amount) = rounds_to_give(kind, count, clip) else { continue };
            native(GIVE_AMMO, &[ped[0], ped[1], u64::from(kind), amount as u64, REASON]);
            let after = native(AMMO_COUNT, &[ped[0], ped[1], u64::from(kind)])[0] as i32;
            if given.count(who, kind) {
                log(&format!("  AMMO GIVEN for gun {gun:08x}: {amount} asked, now {after}"));
            }
        }
    }
    Some(())
}

// ---- the start conditions of the replayed mission ----
// The story restarts into the replay, but the engine keeps the mission asleep until its story conditions hold,
// and in a replay they do not. For that one mission, in replay mode only, the answer is always yes. The log says
// which condition really failed.
/// One pass over a mission's conditions: (result, context, how: 0 to exist, 2 to run) -> bool.
/// result: +0 ok, +4 reason, +8 ok for later, +0xc step that failed, +0x10 condition that failed.
/// context: +0x10 thread, +0x18 condition record (starts with the mission's id), +0x28 state flags, +0x30 how.
const CHECK: u64 = 0x0525_8af0;
const CHECK_EXPECT: [u8; 10] = [0x56, 0x57, 0x53, 0x48, 0x83, 0xec, 0x60, 0x8b, 0x42, 0x30];
/// The whole answer: (thread, context, reason) -> bool. Also asks about places after CHECK.
const GATE: u64 = 0x0182_a450;
const GATE_EXPECT: [u8; 9] = [0x41, 0x56, 0x56, 0x57, 0x53, 0x48, 0x83, 0xec, 0x58];
/// Which place condition fails: (context) -> 9 and up is fine.
const PLACE_STEP: u64 = 0x01a3_5900;
const PLACE_STEP_EXPECT: [u8; 13] = [0x41, 0x57, 0x41, 0x56, 0x56, 0x57, 0x53, 0x48, 0x83, 0xec, 0x70, 0xc5, 0xf8];
const PLAYER_CHARACTER: u64 = 0x07bd_67cc;
const DEFAULT_FLAGS: u64 = 0x07bd_6018;
static ORIG_CHECK: AtomicU64 = AtomicU64::new(0);
static ORIG_GATE: AtomicU64 = AtomicU64::new(0);
/// What was last written to the log, per "how" (0 to 2) and for the gate.
static LAST_CHECK: [AtomicU64; 4] = [const { AtomicU64::new(u64::MAX) }; 4];

/// Is this the replayed mission? `id` points at 16 bytes the engine reads itself.
unsafe fn replayed(id: *const [u64; 2]) -> bool {
    let id = unsafe { id.read_unaligned() };
    MAIL[0].load(Ordering::Relaxed) & 0xffff_ffff != 0 && is_mission(&id)
}

fn hex(b: &[u8]) -> String {
    b.chunks(4).map(|c| c.iter().rev().map(|x| format!("{x:02x}")).collect::<String>()).collect::<Vec<_>>().join(" ")
}

fn log_check(result: u64, ctx: u64) -> Option<()> {
    let base = BASE.load(Ordering::SeqCst);
    let how = read::<u32>(ctx + 0x30)?;
    let (ok, reason, later, step, cond) = (read::<u8>(result)?, read::<u32>(result + 4)?, read::<u8>(result + 8)?, read::<u32>(result + 0xc)?, read::<u64>(result + 0x10)?);
    let now = u64::from(ok) | u64::from(later) << 8 | if ok == 0 { u64::from(reason) << 16 | u64::from(step) << 32 } else { 0 };
    if LAST_CHECK[how.min(2) as usize].swap(now, Ordering::SeqCst) == now {
        return Some(());
    }
    if ok != 0 {
        log(&format!("  conditions, pass {how}: all hold"));
        return Some(());
    }
    let record = read::<u64>(ctx + 0x18)?;
    let wanted = if how == 2 { base + DEFAULT_FLAGS } else { record + 0x40 + u64::from(how) * 16 };
    log(&format!(
        "  conditions, pass {how}: FAILED at step {step}, reason {reason}, later {later}; state flags {:x}, needs/forbids {}, player {:08x}, context {}",
        read::<u64>(ctx + 0x28)?, hex(&read_bytes(wanted, 16)?), read::<u32>(base + PLAYER_CHARACTER)?, hex(&read_bytes(ctx, 0x60)?)
    ));
    if let Some(raw) = (step != 1 && cond != 0).then(|| read_bytes(cond, 0x80)).flatten() {
        let kind = u64::from_le_bytes(raw[..8].try_into().unwrap()).wrapping_sub(base);
        log(&format!("    the condition that failed: type {kind:x}: {}", hex(&raw)));
    }
    let (list, n) = (read::<u64>(record + 0x80)?, read::<u16>(record + 0x88)?);
    for i in 0..u64::from(n.min(16)) {
        let Some(raw) = read::<u64>(list + i * 8).and_then(|c| read_bytes(c, 0x40)) else { continue };
        let kind = u64::from_le_bytes(raw[..8].try_into().unwrap()).wrapping_sub(base);
        log(&format!("    condition {i}: type {kind:x}: {}", hex(&raw)));
    }
    Some(())
}

extern "system" fn on_check(result: u64, ctx: u64, how: u64) -> u64 {
    let f: extern "system" fn(u64, u64, u64) -> u64 = unsafe { std::mem::transmute(ORIG_CHECK.load(Ordering::SeqCst)) };
    let r = f(result, ctx, how);
    unsafe {
        let record = *((ctx + 0x18) as *const u64);
        if record != 0 && replayed(record as *const _) {
            let _ = std::panic::catch_unwind(|| log_check(result, ctx));
            *(result as *mut u8) = 1;
            *((result + 4) as *mut u32) = 0;
            *((result + 8) as *mut u8) = 1;
            return r | 1;
        }
    }
    r
}

extern "system" fn on_gate(thread: u64, ctx: u64, reason: u64) -> u64 {
    let f: extern "system" fn(u64, u64, u64) -> u64 = unsafe { std::mem::transmute(ORIG_GATE.load(Ordering::SeqCst)) };
    let r = f(thread, ctx, reason);
    unsafe {
        if !replayed((thread + 8) as *const _) {
            return r;
        }
        let _ = std::panic::catch_unwind(|| {
            let base = BASE.load(Ordering::SeqCst);
            let at: extern "system" fn(u64) -> u32 = std::mem::transmute(base + PLACE_STEP);
            let step = if *((ctx + 0x18) as *const u64) != 0 { at(ctx) } else { 99 };
            let now = (r & 1) << 32 | u64::from(step);
            if LAST_CHECK[3].swap(now, Ordering::SeqCst) != now {
                log(&format!("  may the mission run: the game says {} (reason {}, place step {step}{}), answering yes", if r & 1 != 0 { "yes" } else { "NO" }, *(reason as *const u32), if step < 9 { " FAILED" } else { "" }));
            }
        });
        *(reason as *mut u32) = 0;
    }
    r | 1
}

/// The raw start of the engine's condition record for a mission.
fn conditions(thread: u32) -> Option<String> {
    let base = BASE.load(Ordering::SeqCst);
    let program = thread_info(thread)?.0;
    let mut key = 0u64;
    let hash: extern "system" fn(*const [u64; 2], *mut u64) = unsafe { std::mem::transmute(base + CONDITION_KEY) };
    hash(&program, &mut key);
    let (groups, table) = (read::<u32>(base + CONDITIONS)?, read::<u64>(base + CONDITIONS + 8)?);
    for g in 0..u64::from(groups.min(65536)) {
        let raw = read_bytes(table + g * 0x110, 0x110)?;
        for k in 0..16 {
            let word = |o: usize| u64::from_le_bytes(raw[o..o + 8].try_into().unwrap());
            if raw[k] < 0x80 && word(16 + k * 16) == key {
                let at = word(24 + k * 16);
                let mut text = format!("key {key:x}, record {at:x}: {}", hex(&read_bytes(at, 0xc0)?));
                // The first few things it points to.
                for o in (0..0xc0).step_by(8) {
                    if let Some(b) = read::<u64>(at + o).filter(|&p| p > 0x1_0000 && p % 4 == 0).and_then(|p| read_bytes(p, 0x60)) {
                        text += &format!("\n        +{o:#x}: {}", hex(&b));
                    }
                }
                return Some(text);
            }
        }
    }
    Some(format!("key {key:x} has no record"))
}

/// Writes new marks to the log, 30 times a second.
fn watch_stages() {
    let mut mode = false;
    // Every 5 seconds which scripts ran: 1 minute of normal play to compare with, 5 minutes of a replay.
    let (mut left, mut tick) = (12u32, 0u32);
    loop {
        std::thread::sleep(Duration::from_millis(33));
        let now = MAIL[0].load(Ordering::SeqCst) & 0xffff_ffff != 0;
        if now != mode {
            mode = now;
            left = if now { 60 } else { 12 };
            LINES_LEFT.store(if now { 3000 } else { 400 }, Ordering::SeqCst);
            log(if now { "the story started in REPLAY mode" } else { "the story started in normal mode, or is restarting" });
        }
        tick += 1;
        if tick % 150 == 0 {
            let busy = busy_scripts();
            let places = busy_places();
            if left > 0 && !busy.is_empty() {
                left -= 1;
                log(&format!("running now ({}): {busy}", if mode { "replay" } else { "normal play" }));
                log(&format!("  waking up at: {places}"));
                let t = MISSION_THREAD.load(Ordering::SeqCst);
                if mode && t != 0 {
                    let m = MACHINES.lock().ok().and_then(|a| a.get(&t).copied());
                    log(&format!("  the mission now: state, flags, conditions {m:x?}: {}", thread_text(t)));
                }
            }
        }
        for (mark, stage) in MARKS.iter().zip(STAGES) {
            if mark.load(Ordering::SeqCst) == 0 {
                continue;
            }
            mark.store(0, Ordering::SeqCst);
            let id = if stage.5 { format!(" (mission {:016x}-{:016x})", MAIL[1].load(Ordering::SeqCst), MAIL[2].load(Ordering::SeqCst)) } else { String::new() };
            log(&format!("runner: {}{id}", stage.6));
        }
    }
}

// ---- the replay service ----
// Script 17ca1d94 has the whole service (type 0x49e): it listens for PROGRESS_MENU, asks "Replay?" and starts
// the mission. It needs two things: the mission launcher, which the story script 5b5eeffe still builds with
// 08d17348:0x52e52e and otherwise only keeps, and an empty job starter. The story script calls this instead:
//     launcher = 08d17348:0x52e52e(same six values)
//     service = new 0x49e { launcher, new JobStarter { new List } }
//     services.add(service); return launcher
// It goes in the empty end of the service's script file (zeros that nothing in the file points to). Not over
// any function: even ones no script names can be called through an interface, which crashed version 2.
const STORY: u32 = 0x5b5e_effe;
const STORY_SIZE: u32 = 0x5_b326;
const STORY_CALL: u64 = 0x5_0450;
const HOME: u32 = 0x17ca_1d94;
const HOME_SIZE: u32 = 0x2e_de2d;
const SPARE: u64 = 0x45_ce80;
const SPARE_LEN: usize = 256;
/// After that, the code that follows a mission start.
const STAGES_AT: u32 = 0x45_cf80;
const STAGES_LEN: usize = 2048;
const SERVICE: u64 = 0x49e;
const SERVICE_NAME: u64 = 0x30e3_a797_2c2c_a788;
const CALL_LAUNCHER: (u16, &[u8]) = (0x85, &[1, 0x2e, 0xe5, 0x52, 0]);
const CALL_OURS: (u16, &[u8]) = (0x85, &[3, 0x80, 0xce, 0x45, 0]);
const OURS_START: &[(u16, &[u8])] = &[
    (0x83, &[0x60]),                   // enter, 6 arguments
    (0x02, &[]),                       // arguments 0 to 5
    (0x03, &[]),
    (0x04, &[]),
    (0x05, &[]),
    (0x06, &[]),
    (0x01, &[5]),
    CALL_LAUNCHER,
    (0x18, &[]),                       // local 0 = launcher
    (0x97, &[0x9e, 0x04, 0, 0, 1]),    // new service
    (0x0d, &[]),
    (0x67, &[0x00]),                   // .launcher = local 0
    (0x19, &[]),                       // local 1 = service
    (0x0e, &[]),
    (0x97, &[0x3f, 0xc6, 0, 0, 1]),    // new job starter
    (0x97, &[0x5b, 0xca, 0, 0, 1]),    // new list
    (0x21, &[]),
    (0x93, &[0x2e]),                   // new array, 0 long
    (0x67, &[0x00]),                   // list.array
    (0x67, &[0x10]),                   // starter.list
    (0x67, &[0x08]),                   // service.starter
];
const OURS_END: &[(u16, &[u8])] = &[
    (0x02, &[]),
    (0x0e, &[]),
    (0x85, &[4, 0x44, 0xbd, 0x08, 0]), // e435bf6c:0x8bd44, add to the services
    (0x80, &[]),
    (0x0d, &[]),
    (0x91, &[]),                       // return local 0
];

/// The new code, with one value written to `mail` on the way (only for the log).
fn ours(enc: &Encoding, mail: u64) -> Vec<u8> {
    let at = mail.to_le_bytes();
    let mut code = enc.store(OURS_START);
    code.extend(enc.store(&[
        (0x30, &at), (0x03, &[]), (0x73, &[0]),     // mail[0] = argument 1, replay mode
        ]));
    code.extend(enc.store(OURS_END));
    code
}

/// How script code is stored, read from the interpreter itself.
struct Encoding {
    word: u16,
    byte: u8,
    xor: [u8; 8],
}

impl Encoding {
    fn read(base: u64) -> Option<Encoding> {
        let loaded = |site: u64, start: &[u8]| -> Option<[u8; 8]> {
            let end = base + site + start.len() as u64 + 4;
            (read_bytes(base + site, start.len())? == start).then_some(())?;
            read(end.checked_add_signed(i64::from(read::<i32>(end - 4)?))?)
        };
        (read::<u16>(base + 0x3de_2601)? == 0xc769).then_some(())?;
        let word = read::<u32>(base + 0x3de_2603)?;
        let byte = loaded(0x3de_257d, &[0xc4, 0xe2, 0x79, 0x79, 0x35])?;
        (word <= 0xffff && word % 2 == 1 && byte[0] % 2 == 1 && byte[1] == 0).then_some(())?;
        Some(Encoding { word: word as u16, byte: byte[0], xor: loaded(0x3de_25a0, &[0xc5, 0xf9, 0xef, 0x05])? })
    }

    fn store(&self, code: &[(u16, &[u8])]) -> Vec<u8> {
        let word = (0..=u16::MAX).find(|x| x.wrapping_mul(self.word) == 1).unwrap_or(0);
        let byte = (0..=u8::MAX).find(|x| x.wrapping_mul(self.byte) == 1).unwrap_or(0);
        let mut out = Vec::new();
        for (op, operand) in code {
            out.extend(op.wrapping_mul(word).to_le_bytes());
            out.extend(operand.iter().zip(self.xor).map(|(b, k)| b.wrapping_mul(byte) ^ k));
        }
        out
    }
}

fn write_code(at: u64, bytes: &[u8]) -> bool {
    let mut old = 0;
    unsafe {
        if VirtualProtect(at as *const _, bytes.len(), PAGE_READWRITE, &mut old) == 0 {
            return false;
        }
        let mut n = 0usize;
        let ok = WriteProcessMemory(GetCurrentProcess(), at as *const _, bytes.as_ptr().cast(), bytes.len(), &mut n) != 0;
        VirtualProtect(at as *const _, bytes.len(), old, &mut old);
        ok && n == bytes.len()
    }
}

/// Puts the missing line back. `story` is the loaded story script, which is about to run.
fn add_service(base: u64, story: u64) -> Result<&'static str, String> {
    let enc = Encoding::read(base).ok_or("the interpreter looks different")?;
    let (launcher, our_call) = (enc.store(&[CALL_LAUNCHER]), enc.store(&[CALL_OURS]));
    let story_code = read::<u64>(story + 0xe8).ok_or("no story code")?;
    if read::<u32>(story + 0xf8) != Some(STORY_SIZE) {
        return Err("the story script is another version".into());
    }
    let now = read_bytes(story_code + STORY_CALL, launcher.len()).ok_or("cannot read the story code")?;
    if now == our_call {
        return Ok("the replay service was already in the story script");
    }
    if now != launcher {
        return Err(format!("unexpected story code {now:02x?}"));
    }
    // The story script's third import is the module with the service.
    let table = read::<u64>(story + 0x148).ok_or("no import table")?;
    let home = read::<u64>(table + 3 * 24).filter(|&m| m != 0).ok_or("the service's script is not loaded")?;
    if read::<u32>(home + 0x10) != Some(HOME) || read::<u32>(home + 0xf8) != Some(HOME_SIZE) {
        return Err("the service's script is another version".into());
    }
    let types = read::<u64>(home + 0x30).ok_or("no types")?;
    if read::<u64>(types + SERVICE * 0x88 + 0x10) != Some(SERVICE_NAME) {
        return Err("the replay service is not where it should be".into());
    }
    let spare = read::<u64>(home + 0xe8).ok_or("no code")? + SPARE;
    let code = ours(&enc, MAIL.as_ptr() as u64);
    if code.len() > SPARE_LEN {
        return Err("the new code does not fit".into());
    }
    let there = read_bytes(spare, SPARE_LEN).ok_or("cannot read the spare code")?;
    if there.iter().any(|&b| b != 0) && !there.starts_with(&code) {
        return Err("the end of the service's script is not empty".into());
    }
    if !write_code(spare, &code) || read_bytes(spare, code.len()).as_ref() != Some(&code) {
        return Err("could not write the new code".into());
    }
    match follow_stages(&enc, spare - SPARE) {
        Ok(n) => log(&format!("following {n} steps of the mission runner")),
        Err(e) => log(&format!("not following the mission runner: {e}")),
    }
    if !write_code(story_code + STORY_CALL, &our_call) {
        return Err("could not write the call".into());
    }
    Ok("added the replay service to the story script")
}

extern "system" fn on_interpret(thread: u64) {
    // Runs very often: only plain reads that the interpreter is about to do itself.
    unsafe {
        if thread != 0 && *((thread + 0x10) as *const u8) == 1 {
            let frame = *((thread + 0x48) as *const u64);
            let module = if frame != 0 { *((frame + 8) as *const u64) } else { 0 };
            let id = if module != 0 { *((module + 0x10) as *const u32) } else { 0 };
            if id != 0 {
                note_script(id);
                if TRACED.contains(&id) {
                    let _ = std::panic::catch_unwind(|| trace(id, module, frame));
                }
                let ms = GetTickCount64();
                if ms >= NEXT_LOAD.load(Ordering::Relaxed) {
                    NEXT_LOAD.store(ms + 50, Ordering::Relaxed);
                    let _ = std::panic::catch_unwind(watch_load);
                }
                if id == HOME && AMMO_ON.load(Ordering::Relaxed) != 0 && ms >= NEXT_AMMO.load(Ordering::Relaxed) {
                    NEXT_AMMO.store(ms + 2000, Ordering::Relaxed);
                    let _ = std::panic::catch_unwind(refill);
                }
                if ms >= NEXT_LOOK.load(Ordering::Relaxed) {
                    NEXT_LOOK.store(ms + 250, Ordering::Relaxed);
                    let _ = std::panic::catch_unwind(look);
                }
            }
            if id == STORY {
                let code = *((module + 0xe8) as *const u64);
                if SEEN_STORY.swap(code, Ordering::SeqCst) != code {
                    SEEN_SCRIPTS.iter().for_each(|s| s.store(0, Ordering::Relaxed));
                    if let Ok(mut s) = SCRIPTS.try_lock() {
                        s.0.clear();
                    }
                    if let Ok(mut p) = PLACES.try_lock() {
                        p.clear();
                    }
                    MAIL.iter().for_each(|m| m.store(0, Ordering::SeqCst));
                    MISSION_THREAD.store(0, Ordering::SeqCst);
                    if let Ok(mut g) = GIVEN.try_lock() {
                        *g = Ammo { given: Vec::new(), seen: Vec::new(), who: 0 };
                    }
                    LAST_CHECK.iter().for_each(|m| m.store(u64::MAX, Ordering::SeqCst));
                    if let Ok(mut m) = MACHINES.try_lock() {
                        m.clear();
                    }
                    let at = (*(frame as *const u64)).wrapping_sub(code);
                    let _ = std::panic::catch_unwind(|| match add_service(BASE.load(Ordering::SeqCst), module) {
                        Ok(t) => log(&format!("{t} (it was at {at:#x})")),
                        Err(e) => log(&format!("error: replay service not added: {e} (story script at {at:#x})")),
                    });
                }
            }
        }
    }
}

/// Calls `to(rcx)` in the middle of a function, where the stack is 16-byte aligned, with every register
/// put back afterwards. The first `moved` bytes of `expect` must not depend on where they are.
fn hook_inside(site: u64, expect: &[u8], moved: usize, to: extern "system" fn(u64)) -> Result<(), String> {
    let now = read_bytes(site, expect.len()).ok_or("cannot read")?;
    if now != expect || moved < 8 {
        return Err(format!("unexpected bytes {now:02x?}: another mod or a different build"));
    }
    let t = alloc_near(site).ok_or("no memory near the function")?;
    // push rax rcx rdx r8-r11; sub rsp,68h; save xmm0-5; call; and all of it back
    let mut code = vec![0x50, 0x51, 0x52, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53, 0x48, 0x83, 0xec, 0x68];
    for n in 0..6u8 {
        code.extend([0xf3, 0x0f, 0x7f, 0x44 | (n << 3), 0x24, n * 0x10]);
    }
    code.extend([0x48, 0x83, 0xec, 0x20, 0x48, 0xb8]);
    code.extend((to as usize as u64).to_le_bytes());
    code.extend([0xff, 0xd0, 0x48, 0x83, 0xc4, 0x20]);
    for n in 0..6u8 {
        code.extend([0xf3, 0x0f, 0x6f, 0x44 | (n << 3), 0x24, n * 0x10]);
    }
    code.extend([0x48, 0x83, 0xc4, 0x68, 0x41, 0x5b, 0x41, 0x5a, 0x41, 0x59, 0x41, 0x58, 0x5a, 0x59, 0x58]);
    code.extend(&expect[..moved]);
    code.extend([0xff, 0x25, 0, 0, 0, 0]);
    code.extend((site + moved as u64).to_le_bytes());
    let rel = i32::try_from(t as i64 - (site as i64 + 5)).map_err(|_| "memory too far away")?;
    let mut b = [0x90u8; 8];
    b[0] = 0xe9;
    b[1..5].copy_from_slice(&rel.to_le_bytes());
    let mut old = 0;
    unsafe {
        std::ptr::copy_nonoverlapping(code.as_ptr(), t as *mut u8, code.len());
        if VirtualProtect(site as *const _, 8, PAGE_EXECUTE_READWRITE, &mut old) == 0 {
            return Err("VirtualProtect failed".into());
        }
        // all 8 bytes at once, also where the address is not a multiple of 8
        std::arch::asm!("xchg [{at}], {new}", at = in(reg) site, new = inout(reg) u64::from_le_bytes(b) => _);
        VirtualProtect(site as *const _, 8, old, &mut old);
        FlushInstructionCache(GetCurrentProcess(), site as *const _, 8);
    }
    Ok(())
}

/// `expect` are the first bytes of the function; the first `moved` of them (whole instructions) move out.
fn hook(site: u64, expect: &[u8], moved: usize, to: u64, orig: &AtomicU64) -> Result<(), String> {
    let now = read_bytes(site, expect.len()).ok_or("cannot read")?;
    if now != expect {
        return Err(format!("unexpected bytes {now:02x?}: another mod or a different build"));
    }
    let t = alloc_near(site).ok_or("no memory near the function")?;
    // t: mov rax, to; jmp rax      t+16: the moved start, then jmp back to site+moved
    let mut code = vec![0x48, 0xb8];
    code.extend(to.to_le_bytes());
    code.extend([0xff, 0xe0, 0xcc, 0xcc, 0xcc, 0xcc]);
    code.extend(&expect[..moved]);
    code.extend([0xff, 0x25, 0, 0, 0, 0]);
    code.extend((site + moved as u64).to_le_bytes());
    unsafe { std::ptr::copy_nonoverlapping(code.as_ptr(), t as *mut u8, code.len()) };
    orig.store(t + 16, Ordering::SeqCst);
    let rel = i32::try_from(t as i64 - (site as i64 + 5)).map_err(|_| "memory too far away")?;
    let mut b: [u8; 8] = expect[..8].try_into().unwrap();
    b[0] = 0xe9;
    b[1..5].copy_from_slice(&rel.to_le_bytes());
    for x in b.iter_mut().take(moved.min(8)).skip(5) {
        *x = 0x90;
    }
    let mut old = 0;
    unsafe {
        if VirtualProtect(site as *const _, 8, PAGE_EXECUTE_READWRITE, &mut old) == 0 {
            return Err("VirtualProtect failed".into());
        }
        (*(site as *const AtomicU64)).store(u64::from_le_bytes(b), Ordering::SeqCst);
        VirtualProtect(site as *const _, 8, old, &mut old);
        FlushInstructionCache(GetCurrentProcess(), site as *const _, 8);
    }
    Ok(())
}

fn run() {
    log("mission replay mod v16 loaded: waiting for the game");
    let started = Instant::now();
    let base = loop {
        if let Some(b) = find_game() {
            break b;
        }
        if started.elapsed() > Duration::from_secs(300) {
            return log("error: game build 1.0.2.1 not found in this process after 5 minutes; staying off");
        }
        std::thread::sleep(Duration::from_secs(2));
    };
    BASE.store(base, Ordering::SeqCst);
    log(&format!("game found at {base:#x}"));
    for (at, expect, to, orig) in [
        (IS_ACTIVE, &IS_ACTIVE_EXPECT[..], on_is_active as extern "system" fn(u64) as usize as u64, &ORIG_IS_ACTIVE),
        (MAY_RUN, &MAY_RUN_EXPECT[..], on_may_run as extern "system" fn(u64) as usize as u64, &ORIG_MAY_RUN),
    ] {
        if let Err(e) = hook(base + at, expect, expect.len(), to, orig) {
            log(&format!("  not logging mission states ({at:#x}): {e}"));
        }
    }
    if read_bytes(base + PLACE_STEP, PLACE_STEP_EXPECT.len()).as_deref() != Some(&PLACE_STEP_EXPECT[..]) {
        log("error: the place check looks different: a replayed mission will stay asleep");
    } else {
        for (at, expect, to, orig) in [
            (CHECK, &CHECK_EXPECT[..], on_check as extern "system" fn(u64, u64, u64) -> u64 as usize as u64, &ORIG_CHECK),
            (GATE, &GATE_EXPECT[..], on_gate as extern "system" fn(u64, u64, u64) -> u64 as usize as u64, &ORIG_GATE),
        ] {
            if let Err(e) = hook(base + at, expect, expect.len(), to, orig) {
                log(&format!("error: a replayed mission may stay asleep ({at:#x}): {e}"));
            }
        }
    }
    if AMMO_NATIVES.iter().all(|&n| is_native(base, n)) {
        AMMO_ON.store(1, Ordering::SeqCst);
    } else {
        log("error: the ammo commands look different: no ammo will be given");
    }
    // First, so that it is in place well before the story script loads.
    let shared = read_bytes(base + INTERPRET, INTERPRET_EXPECT.len()).as_deref() != Some(&INTERPRET_EXPECT[..]);
    match hook_inside(base + INTERPRET_BODY, &INTERPRET_BODY_EXPECT, INTERPRET_BODY_MOVED, on_interpret) {
        Ok(()) => log(&format!("watching for the story script{}", if shared { " (next to another mod, such as VISE)" } else { "" })),
        Err(e) => log(&format!("error: script interpreter not hooked, the button will do nothing: {e}")),
    }
    std::thread::spawn(watch_stages);
    std::thread::sleep(Duration::from_secs(5));
    if read_bytes(base + UNLOCKED, 8).as_deref() != Some(&UNLOCKED_EXPECT[..]) {
        return log("error: the unlock check looks different; staying off");
    }
    if let Err(e) = hook(base + POST, POST_EXPECT, POST_MOVED, on_post as extern "system" fn(u64, u32, u64, u64) -> u64 as usize as u64, &ORIG_POST) {
        log(&format!("  not logging button presses: {e}"));
    }
    match hook(base + REFRESH, &REFRESH_EXPECT, 8, on_refresh as extern "system" fn(u64, u64) as usize as u64, &ORIG_REFRESH) {
        Ok(()) => log(&format!("ready: game at {base:#x}, progress menu hooked")),
        Err(e) => log(&format!("error: progress menu not hooked: {e}")),
    }
}

#[unsafe(no_mangle)]
#[allow(non_snake_case)]
extern "system" fn DllMain(module: HINSTANCE, reason: u32, _: *mut core::ffi::c_void) -> i32 {
    if reason == DLL_PROCESS_ATTACH {
        let mut buf = [0u16; 1024];
        let n = unsafe { GetModuleFileNameW(module, buf.as_mut_ptr(), buf.len() as u32) } as usize;
        let me = PathBuf::from(String::from_utf16_lossy(&buf[..n]));
        let _ = LOG.set(me.with_file_name("replay.log"));
        std::thread::spawn(run);
    }
    1
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The game is recognised from its file, as the original and as Larp More Better's larp.exe (set GAME_EXE).
    #[test]
    #[ignore]
    fn recognises_the_game() {
        let exe = std::fs::read(std::env::var("GAME_EXE").unwrap()).unwrap();
        let u = |at: usize| u32::from_le_bytes(exe[at..at + 4].try_into().unwrap()) as usize;
        let pe = u(0x3c);
        let mut image = vec![0u8; u(pe + 0x18 + 56)];
        image[..0x400].copy_from_slice(&exe[..0x400]);
        let first = pe + 0x18 + (u(pe + 20) & 0xffff);
        for s in 0..u(pe + 6) & 0xffff {
            let h = first + s * 40;
            let (va, size, from) = (u(h + 12), u(h + 16), u(h + 20));
            image[va..va + size].copy_from_slice(&exe[from..from + size]);
        }
        let base = image.as_ptr() as u64;
        assert!(is_game(base));
        AMMO_NATIVES.iter().for_each(|&n| assert!(is_native(base, n), "{n:#x}"));
        for (at, expect) in [(REFRESH, &REFRESH_EXPECT[..]), (POST, POST_EXPECT), (UNLOCKED, &UNLOCKED_EXPECT[..]), (INTERPRET, &INTERPRET_EXPECT[..]), (INTERPRET_BODY, &INTERPRET_BODY_EXPECT[..]), (IS_ACTIVE, &IS_ACTIVE_EXPECT[..]), (MAY_RUN, &MAY_RUN_EXPECT[..]), (CHECK, &CHECK_EXPECT[..]), (GATE, &GATE_EXPECT[..]), (PLACE_STEP, &PLACE_STEP_EXPECT[..])] {
            assert!(image[at as usize..].starts_with(expect), "{at:#x}");
        }
        image[pe + 0x18 + 56..pe + 0x18 + 60].copy_from_slice(&1u32.to_le_bytes());
        assert!(!is_game(base), "too small an image must be refused");
    }

    #[test]
    fn both_characters_get_ammo_every_time() {
        const LUCIA: u32 = 0xd058_819f;
        const JASON: u32 = 0x072b_3ff4;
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

    /// What the hook costs each time the game runs a script (the part that runs outside a replay).
    #[test]
    fn costs_next_to_nothing() {
        let (module, mut thread) = ([0x702b_4d88u32; 128], [0u64; 16]);
        let frame = [0u64, module.as_ptr() as u64];
        (thread[2], thread[9]) = (1, frame.as_ptr() as u64);
        NEXT_LOAD.store(u64::MAX, Ordering::SeqCst);
        NEXT_LOOK.store(u64::MAX, Ordering::SeqCst);
        let t = Instant::now();
        for _ in 0..1_000_000 {
            on_interpret(std::hint::black_box(thread.as_ptr() as u64));
        }
        let ns = t.elapsed().as_nanos() as f64 / 1e6;
        println!("{ns:.0} ns each time");
        assert!(ns < 2000.0);
    }

    static THREAD: [u8; 64] = [1; 64];
    static CALLS: AtomicU64 = AtomicU64::new(0);
    static VISE_CALLS: AtomicU64 = AtomicU64::new(0);
    static VISE_ORIG: AtomicU64 = AtomicU64::new(0);

    extern "system" fn seen(thread: u64) {
        assert_eq!(thread, THREAD.as_ptr() as u64);
        CALLS.fetch_add(1, Ordering::SeqCst);
        // leave rubbish in every register the caller may not rely on
        unsafe {
            std::arch::asm!("mov rax, -1", "mov rcx, -1", "mov rdx, -1", "mov r8, -1", "mov r9, -1", "mov r10, -1", "mov r11, -1",
                "pcmpeqd xmm0, xmm0", "pcmpeqd xmm1, xmm1", "pcmpeqd xmm2, xmm2", "pcmpeqd xmm3, xmm3", "pcmpeqd xmm4, xmm4", "pcmpeqd xmm5, xmm5",
                out("rax") _, out("rcx") _, out("rdx") _, out("r8") _, out("r9") _, out("r10") _, out("r11") _,
                out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _, out("xmm4") _, out("xmm5") _);
        }
    }

    extern "system" fn vise(a: u64, b: u64, c: u64, d: u64) -> u64 {
        VISE_CALLS.fetch_add(1, Ordering::SeqCst);
        let f: extern "system" fn(u64, u64, u64, u64) -> u64 = unsafe { std::mem::transmute(VISE_ORIG.load(Ordering::SeqCst)) };
        f(a, b, c, d)
    }

    /// The way VISE does it: 14-byte jump, then nops, over the first 19 bytes; refuses changed bytes.
    fn vise_hook(site: u64) {
        assert_eq!(read_bytes(site, 19).unwrap(), INTERPRET_EXPECT, "VISE would refuse");
        let t = alloc_near(site).unwrap();
        let jump = |to: u64| [&[0xff, 0x25, 0, 0, 0, 0][..], &to.to_le_bytes()].concat();
        let tramp = [&INTERPRET_EXPECT[..], &jump(site + 19)].concat();
        VISE_ORIG.store(t, Ordering::SeqCst);
        let entry = [&jump(vise as extern "system" fn(u64, u64, u64, u64) -> u64 as usize as u64)[..], &[0x90; 5]].concat();
        unsafe {
            std::ptr::copy_nonoverlapping(tramp.as_ptr(), t as *mut u8, tramp.len());
            std::ptr::copy_nonoverlapping(entry.as_ptr(), site as *mut u8, entry.len());
        }
    }

    /// The game's real first bytes, then code that mixes the arguments and xmm0 so any lost register shows.
    fn stand_in() -> u64 {
        let site = alloc_near(alloc_near as fn(u64) -> Option<u64> as usize as u64).unwrap() + 0x550;
        let mut c = [&INTERPRET_EXPECT[..], &INTERPRET_BODY_EXPECT[..13]].concat();
        c.extend([0x48, 0x8d, 0x04, 0x11]); // lea rax,[rcx+rdx]
        c.extend([0x4c, 0x01, 0xc0, 0x4c, 0x01, 0xc8]); // add rax,r8; add rax,r9
        c.extend([0xc5, 0xf9, 0x6f, 0xb4, 0x24, 0xc0, 0x04, 0x00, 0x00]); // vmovdqa xmm6,[rsp+4c0h]
        c.extend([0x48, 0x81, 0xc4, 0xd8, 0x04, 0x00, 0x00, 0x5b, 0x5d, 0x5f, 0x5e, 0x41, 0x5c, 0x41, 0x5d, 0x41, 0x5e, 0x41, 0x5f, 0xc3]);
        unsafe { std::ptr::copy_nonoverlapping(c.as_ptr(), site as *mut u8, c.len()) };
        assert_eq!((site + 19) % 8, INTERPRET_BODY % 8, "same odd address as in the game");
        site
    }

    #[test]
    fn lives_next_to_vise_in_any_order() {
        for order in ["alone", "vise first", "vise second"] {
            let site = stand_in();
            let f: extern "system" fn(u64, u64, u64, u64) -> u64 = unsafe { std::mem::transmute(site) };
            let a = THREAD.as_ptr() as u64;
            let sum = a + 0x4_0302_0000;
            assert_eq!(f(a, 0x20000, 0x3000000, 0x400000000), sum);
            (CALLS.store(0, Ordering::SeqCst), VISE_CALLS.store(0, Ordering::SeqCst));
            if order == "vise first" {
                vise_hook(site);
            }
            hook_inside(site + 19, &INTERPRET_BODY_EXPECT[..13], INTERPRET_BODY_MOVED, seen).unwrap();
            if order == "vise second" {
                vise_hook(site);
            }
            for _ in 0..1000 {
                assert_eq!(f(a, 0x20000, 0x3000000, 0x400000000), sum, "{order}");
            }
            assert_eq!(CALLS.load(Ordering::SeqCst), 1000, "{order}");
            assert_eq!(VISE_CALLS.load(Ordering::SeqCst), if order == "alone" { 0 } else { 1000 }, "{order}");
            assert!(hook_inside(site + 19, &INTERPRET_BODY_EXPECT[..13], INTERPRET_BODY_MOVED, seen).is_err(), "twice");
        }
    }

    #[test]
    fn code_is_as_checked() {
        let enc = Encoding { word: 0x3315, byte: 0x6d, xor: [0x85, 0x94, 0xa7, 0xb6, 0xc1, 0xd0, 0xe3, 0xf2] };
        let hex: String = [enc.store(OURS_START), enc.store(OURS_END)].concat().iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, "37ab657a08b78cf41031956e193d847cb1b3e0b2feecc1b865fbffd300a7b6a419b78b3485f5e9563bfbff5e8aa7b6a4fbff6226a7b6a4dd0b07efa38b34858b34d58b34ad7a08563bb1b31140369ec1801e19b78de6");
        assert_eq!(enc.store(&[CALL_LAUNCHER]), [0xb1, 0xb3, 0xe0, 0xb2, 0xfe, 0xec, 0xc1]);
    }

    /// Against the real files, outside the game: set GAME_EXE and RAW (folder with the unpacked scripts).
    #[test]
    #[ignore]
    fn patches_real_scripts() {
        let exe = std::fs::read(std::env::var("GAME_EXE").unwrap()).unwrap();
        let mut image = vec![0u8; 0x0680_0000];
        image[0x1000..0x5f4_0a00].copy_from_slice(&exe[0x400..0x5f3_fe00]);
        image[0x5f4_1000..0x5f4_1000 + 0x8a_0e00].copy_from_slice(&exe[0x5f3_fe00..0x67e_0c00]);
        let base = image.as_ptr() as u64;
        assert!(image[INTERPRET as usize..].starts_with(&INTERPRET_EXPECT));
        AMMO_NATIVES.iter().for_each(|&n| assert!(is_native(base, n), "{n:#x}"));
        let load = |id: &str| {
            let mut d = std::fs::read(format!("{}/{id}.bin", std::env::var("RAW").unwrap())).unwrap();
            let at = d.as_ptr() as u64;
            for o in [0x30usize, 0xe8, 0x148] {
                let p = u64::from_le_bytes(d[o..o + 8].try_into().unwrap()) - 0x5000_0000 + at;
                d[o..o + 8].copy_from_slice(&p.to_le_bytes());
            }
            d
        };
        ORIG_IS_ACTIVE.store(1, Ordering::SeqCst); // as if hooked, so that the state code is added too
        for (at, expect) in [(IS_ACTIVE, &IS_ACTIVE_EXPECT[..]), (MAY_RUN, &MAY_RUN_EXPECT[..]), (CHECK, &CHECK_EXPECT[..]), (GATE, &GATE_EXPECT[..]), (PLACE_STEP, &PLACE_STEP_EXPECT[..])] {
            assert!(image[at as usize..].starts_with(expect) && at % 8 == 0);
        }
        let (mut story, home) = (load("5b5eeffe"), load("17ca1d94"));
        let (s0, h0) = (story.clone(), home.clone());
        let table = (u64::from_le_bytes(story[0x148..0x150].try_into().unwrap()) - story.as_ptr() as u64) as usize;
        assert!(add_service(base, story.as_ptr() as u64).is_err(), "import not loaded yet");
        story[table + 72..table + 80].copy_from_slice(&(home.as_ptr() as u64).to_le_bytes());
        assert_eq!(add_service(base, story.as_ptr() as u64), Ok("added the replay service to the story script"));
        assert!(add_service(base, story.as_ptr() as u64).unwrap().contains("already"));
        let diff = |a: &[u8], b: &[u8]| { let v: Vec<usize> = (0..a.len()).filter(|&i| a[i] != b[i]).map(|i| i - 0x180).collect(); (v[0], *v.last().unwrap()) };
        story[table + 72..table + 80].copy_from_slice(&s0[table + 72..table + 80]);
        let d1 = diff(&s0, &story);
        assert!(d1.0 >= 0x50450 && d1.1 < 0x50457);
        let sites: Vec<usize> = STAGES.iter().filter(|s| s.3 > 0).map(|s| s.0 as usize).chain(MACHINE_CALLS.map(|s| s as usize)).collect();
        for i in (0..h0.len()).filter(|&i| h0[i] != home[i]).map(|i| i - 0x180) {
            assert!((0x45ce80..0x45cf80 + STAGES_LEN).contains(&i) || sites.iter().any(|&s| (s..s + 7).contains(&i)), "changed {i:#x}");
        }
        assert!(sites.iter().all(|&s| h0[s + 0x180..s + 0x187] != home[s + 0x180..s + 0x187]), "a call was not redirected");
        println!("{} calls followed", sites.len());
        if let Ok(to) = std::env::var("PATCHED") {
            std::fs::write(to, &home[0x180..]).unwrap();
        }
    }
}
