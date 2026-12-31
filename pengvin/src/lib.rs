// Mission replay: turns Rockstar's own cut "Replay" button back on in GTA 6 (1.0.2.1).
// Written for PengVIn; the Windows version is this same file with ../windows/host in PengVIn's place.
//
// The progress menu lists every story mission under "Story Recap". Each entry has two fields the released data never
// fills in: SelectableHintText (the button's label) and ScriptEventHashParam (the mission id sent to the game's scripts
// when it is pressed). This puts them back, in memory only, for missions you have finished. The script service that
// answers the button is still in the game too, but nothing starts it any more, so this also puts that one line back
// into the story script as it loads (see "the replay service" below). Everything after the button press is the game's
// own code.
//
// It changes no game file, and only patches when the game build and the exact bytes match.
//
// Credit: the way clothes are loaded and put on is that of Villain Wear by Villain and Modmee by KLVS and Z-ROX (both
// GPL-3.0-or-later); weapon ids from Kerosene and WorldSmith.

use pengvin_mod::detours::{DetourDesc, HOOK_OK};
use pengvin_mod::{Host, LogLevel, NativeMod, declare_mod};
use std::panic::catch_unwind;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Mutex, OnceLock};
use std::time::Instant;

#[cfg(test)]
mod tests;

/// The build this is for, as its header has it.
const TIMESTAMP: u32 = 1_794_606_036;

/// The progress menu refreshing the highlighted item: (provider, bool).
const REFRESH: u64 = 0x023b_3ed0;
const REFRESH_EXPECT: &[u8] = &[0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x56, 0x57, 0x55, 0x53, 0x48, 0x81, 0xec, 0x68, 0x01, 0x00, 0x00];
/// Posting an event to the scripts: (queues, channel, event).
const POST: u64 = 0x01b9_6760;
const POST_EXPECT: &[u8] = &[0x41, 0x57, 0x41, 0x56, 0x41, 0x55, 0x41, 0x54, 0x56, 0x57, 0x55, 0x53, 0x48, 0x81, 0xec, 0x78, 0x01, 0x00, 0x00];
/// What a menu choice goes through: (state), its hash at +0x20. Only watched, to learn what "quit" is called.
const MENU_EVENT: u64 = 0x027d_d320;
const MENU_EVENT_EXPECT: &[u8] = &[0x56, 0x57, 0x48, 0x83, 0xec, 0x38, 0x48, 0x8d, 0x7c, 0x24, 0x20];
static ORIG_MENU_EVENT: AtomicUsize = AtomicUsize::new(0);
/// How many more menu events of this replay the log takes.
static MENU_LINES: AtomicU32 = AtomicU32::new(0);
/// Is this item unlocked: (evaluator, unlock id) -> bool.
const UNLOCKED: u64 = 0x0238_3270;
const UNLOCKED_EXPECT: [u8; 8] = [0x85, 0xd2, 0x74, 0x0f, 0x48, 0x85, 0xc9, 0x74];
/// Pointer to the script event queues.
const EVENTS: u64 = 0x078a_ef38;

/// The script interpreter: (thread). Frame at thread+0x48: code position, then the running module.
/// PengVIn and VISE put their own jump over the first 19 bytes, so this sits right behind them: they never meet,
/// whichever comes first. There the thread is still in rcx and nothing has been read from it yet.
const INTERPRET_BODY: u64 = 0x03de_2550 + 19;
/// vmovdqa [rsp+4c0h],xmm6 (these 9 bytes move out) | cmp byte ptr [rcx+10h],1; jne
const INTERPRET_BODY_EXPECT: [u8; 19] = [0xc5, 0xf9, 0x7f, 0xb4, 0x24, 0xc0, 0x04, 0x00, 0x00, 0x80, 0x79, 0x10, 0x01, 0x0f, 0x85, 0xf8, 0x57, 0x00, 0x00];
const INTERPRET_BODY_MOVED: usize = 9;

const MISSIONS_CARD: u32 = 0xde03_4d2f;
const IB_REPLAY: u32 = 0x5248_83f8;
const PROGRESS_MENU: u32 = 0x14b6_ffaa;

static HOST: OnceLock<Host> = OnceLock::new();
static BASE: AtomicU64 = AtomicU64::new(0);
static ORIG_REFRESH: AtomicUsize = AtomicUsize::new(0);
static ORIG_POST: AtomicUsize = AtomicUsize::new(0);
/// Everything is in place, so the button may be shown.
static READY: AtomicBool = AtomicBool::new(false);
static LAST_COUNTS: AtomicU64 = AtomicU64::new(u64::MAX);
static LAST_LISTENER: AtomicU32 = AtomicU32::new(u32::MAX);

fn log(text: &str) {
    match HOST.get() {
        Some(h) => h.log(if text.starts_with("error") { LogLevel::Error } else { LogLevel::Info }, text),
        None => println!("{text}"),
    }
}

/// Milliseconds since the mod started.
fn now_ms() -> u64 {
    static START: OnceLock<Instant> = OnceLock::new();
    START.get_or_init(Instant::now).elapsed().as_millis() as u64
}

fn read_into(at: u64, out: &mut [u8]) -> bool {
    match HOST.get() {
        Some(h) => h.memory().read(at as usize, out),
        #[cfg(test)]
        None => tests::read(at, out),
        #[cfg(not(test))]
        None => false,
    }
}

fn read_bytes(at: u64, len: usize) -> Option<Vec<u8>> {
    let mut buf = vec![0u8; len];
    read_into(at, &mut buf).then_some(buf)
}

/// Plain numbers only.
trait Plain: Copy {}
impl Plain for u8 {}
impl Plain for u16 {}
impl Plain for u32 {}
impl Plain for i32 {}
impl Plain for u64 {}
impl Plain for [u8; 8] {}
impl Plain for [u64; 2] {}

fn read<T: Plain>(at: u64) -> Option<T> {
    let mut v = std::mem::MaybeUninit::<T>::zeroed();
    // SAFETY: any bytes are a valid number, and it starts as zeros.
    unsafe { read_into(at, std::slice::from_raw_parts_mut(v.as_mut_ptr().cast(), size_of::<T>())).then(|| v.assume_init()) }
}

/// Writes to the game's memory, also where it is read-only, and looks whether it is there.
fn write(at: u64, bytes: &[u8]) -> bool {
    let done = match HOST.get() {
        // SAFETY: every caller has checked what is at `at`.
        Some(h) => unsafe { h.memory().write(at as usize, bytes) || h.memory_ext().patch_live(at as usize, None, bytes) },
        #[cfg(test)]
        None => tests::write(at, bytes),
        #[cfg(not(test))]
        None => false,
    };
    done && read_bytes(at, bytes.len()).as_deref() == Some(bytes)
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
    let unlocked: extern "win64" fn(u64, u32) -> u8 = unsafe { std::mem::transmute(base + UNLOCKED) };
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
            if eval == 0 || unlock == 0 || !((label == 0 && value == 0) || (label == IB_REPLAY && is_ours(id, value))) {
                odd += 1;
                continue;
            }
            let want = if unlocked(eval, unlock) != 0 { (IB_REPLAY, sent_as(id)) } else { (0, 0) };
            on += u64::from(want.0 != 0);
            if (label, value) != want {
                write(m + 0x64, &want.1.to_le_bytes());
                write(m + 0x60, &want.0.to_le_bytes());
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

extern "win64" fn on_refresh(provider: u64, flag: u64) {
    if READY.load(Ordering::Relaxed) {
        let _ = catch_unwind(|| restore(provider));
    }
    let f: extern "win64" fn(u64, u64) = unsafe { std::mem::transmute(ORIG_REFRESH.load(Ordering::SeqCst)) };
    f(provider, flag);
}

extern "win64" fn on_post(queues: u64, channel: u32, event: u64, d: u64) -> u64 {
    if channel == PROGRESS_MENU {
        let _ = catch_unwind(|| {
            let v: Vec<u32> = (0..5).map(|i| read(event + i * 4).unwrap_or(0)).collect();
            let name = v[0];
            if name == 0xb841_988c {
                LOOK_AT_CLOTHES.store(1, Ordering::SeqCst);
            }
            log(&format!("menu event {name:08x}: position {}, mission {:08x}, {:08x} {:08x}{}", v[1], v[2], v[3], v[4], if name == 0xb841_988c { " (button pressed)" } else { "" }));
        });
    } else if menu_line() {
        let _ = catch_unwind(|| {
            let v: Vec<String> = (0..5).map(|i| format!("{:08x}", read::<u32>(event + i * 4).unwrap_or(0))).collect();
            log(&format!("{} event on channel {channel:08x}: {}", clock(), v.join(" ")));
        });
    }
    let f: extern "win64" fn(u64, u32, u64, u64) -> u64 = unsafe { std::mem::transmute(ORIG_POST.load(Ordering::SeqCst)) };
    f(queues, channel, event, d)
}

extern "win64" fn on_menu_event(state: u64) -> u64 {
    if menu_line() {
        let _ = catch_unwind(|| log(&format!("{} menu choice {:08x}", clock(), read::<u32>(state + 0x20).unwrap_or(0))));
    }
    let f: extern "win64" fn(u64) -> u64 = unsafe { std::mem::transmute(ORIG_MENU_EVENT.load(Ordering::SeqCst)) };
    f(state)
}

fn menu_line() -> bool {
    replaying() && MENU_LINES.try_update(Ordering::SeqCst, Ordering::SeqCst, |n| n.checked_sub(1)).is_ok()
}

/// Minutes, seconds and tenths since the mod started, for the log.
fn clock() -> String {
    let ms = now_ms();
    format!("[{}:{:02}.{}]", ms / 60_000, ms / 1000 % 60, ms / 100 % 10)
}

// ---- missions that exist in several versions ----
// The game's replay script looks a mission up by the id of its own record. The menu only knows the name that all
// versions of a mission share. Mostly the two are the same number; for these they are not, so the script found
// nothing and dropped the press without a word ("Checking Out" is 0a2f20f8).
/// (name in the menu, the record's own id, the mission's id in the story's data)
const VERSIONS: &[(u32, u32, [u64; 2])] = &[
    (0x0267_88ef, 0xa58e_25ef, [0x46ca_7ab1_d45e_e421, 0x281d_a371_1480_81b1]),
    (0x0267_88ef, 0xd211_fef6, [0x46ca_7ab1_d45e_e421, 0x2b1d_a371_1480_81b1]),
    (0x0a2f_20f8, 0xe0f5_9574, [0x4e4f_6e1e_4d53_8d94, 0xd02b_4051_26a7_29ae]),
    (0x0a2f_20f8, 0x23bf_8778, [0x4623_69c7_a2f6_0182, 0x7d55_17eb_7a3c_70a7]),
    (0x143a_de4f, 0x9062_2fbc, [0x4610_c32f_bbd6_5158, 0x3d5f_5211_2d00_d481]),
    (0x143a_de4f, 0xb0fa_3900, [0x4f50_40b6_c559_6d18, 0x57e9_feec_cb78_ecbd]),
    (0x143a_de4f, 0xf518_f032, [0x11d9_2b4b_df73_0e56, 0xe8bc_ee2f_550f_86bc]),
    (0x1643_7c4f, 0x9fd0_4b65, [0x4453_ea4c_a94d_ecee, 0x11fe_2504_826a_4489]),
    (0x1fca_43b4, 0xf19a_609c, [0x11da_3de9_3b0e_fe71, 0x45ba_6289_95af_1184]),
    (0x1fca_43b4, 0xab5d_d424, [0x11da_3de9_3b0e_fe71, 0x47ba_6289_95af_1184]),
    (0x22ce_b912, 0xf8fb_7acc, [0x4c2f_b6f4_9bde_7c81, 0xc46e_a085_e78d_0a9d]),
    (0x28bd_9951, 0x4f77_1861, [0x4b1f_ec41_3ce7_409d, 0x35e5_5065_38cc_6da4]),
    (0x28bd_9951, 0x5541_4619, [0x4cca_506c_5ce2_da6b, 0x37c8_941a_4d0d_c6ad]),
    (0x28bd_9951, 0x6404_c17c, [0x4295_4542_7c01_1dca, 0xd81d_36b2_8d16_d982]),
    (0x28bd_9951, 0xb7fc_0b89, [0x4cd0_f874_7e40_f0c8, 0x0060_a27b_73d5_eeb4]),
    (0x28bd_9951, 0x7aa1_eeb6, [0x4cfd_e9c5_ad18_a401, 0xf462_4484_e0d9_5193]),
    (0x28bd_9951, 0x0f5e_faae, [0x43ca_549d_cbf7_6338, 0x57f9_4fd1_1eb9_90b5]),
    (0x28bd_9951, 0x26b8_a96d, [0x4587_86ad_d20e_af0e, 0x7ac6_a75a_e54a_0287]),
    (0x28bd_9951, 0x63a9_e2ea, [0x48cf_06f9_d654_fcb5, 0xa46f_f232_1b80_b4b5]),
    (0x28bd_9951, 0xfcad_d54c, [0x4768_c612_f9b4_94c4, 0xd3cb_0dec_a422_6294]),
    (0x2f8a_cfa0, 0xe80b_e548, [0x4b85_281b_46ba_5bd0, 0xf537_3cd2_bf24_8190]),
    (0x2f8a_cfa0, 0x64c2_deb8, [0x4460_838e_76a9_56fb, 0xcbdd_c9d2_d662_cba8]),
    (0x2f8a_cfa0, 0xcbc1_2cb3, [0x4ca5_29b7_b8c4_00a5, 0xa312_6566_c65f_90a2]),
    (0x2f8a_cfa0, 0xb8ac_868a, [0x41ad_f7f1_e84c_9038, 0x1dc9_ca01_6b8a_50a0]),
    (0x2f8a_cfa0, 0x2e5f_f1f3, [0x4fa2_8940_f65d_445e, 0xab2a_bae1_739c_0495]),
    (0x3710_8ffc, 0x360a_9f27, [0x470c_86f1_bc0f_a26c, 0x8a0e_d91a_85e3_a29b]),
    (0x3710_8ffc, 0x6c10_7a05, [0x4e98_c113_cd73_a123, 0x8bc9_98c2_a5ee_5487]),
    (0x42c1_fe07, 0xbc0c_6be8, [0x11d9_c078_980a_dc2c, 0xe8bc_ee2f_550f_4eab]),
    (0x42c1_fe07, 0xe97d_8b07, [0x4e1b_9040_d08a_6dbe, 0xc113_1b2e_e233_5fb0]),
    (0x42c1_fe07, 0xe7cb_8e2f, [0x4da6_38d7_e720_8c79, 0x2e63_a751_86ce_f092]),
    (0x42c1_fe07, 0x5f5a_a1da, [0x44c6_8a4b_fda2_e5f8, 0xa2d9_a9ee_f798_cb9b]),
    (0x454b_ba7f, 0x71fc_5129, [0x48f1_0220_12f3_0ac7, 0xef40_adbc_d750_8880]),
    (0x454b_ba7f, 0xa9d3_bf31, [0x11d9_452d_1ae6_ba3b, 0x88c0_8189_95af_7492]),
    (0x454b_ba7f, 0x5f89_5769, [0x46e5_3e92_b4c1_0c3c, 0x50d3_c056_7cbd_368f]),
    (0x5095_4898, 0x6404_8fc1, [0x48db_762b_04fe_4143, 0xa6bc_2fb5_beca_3297]),
    (0x512b_aeb5, 0x5cdf_28ed, [0x4f5b_33ea_648d_11df, 0x3009_66ad_5958_808a]),
    (0x512b_aeb5, 0xec6a_d8fd, [0x4ac3_7066_6ff4_9b9f, 0x8187_3bfa_d730_beac]),
    (0x5457_8bd7, 0x57b7_dbc9, [0x4303_0c4a_8823_3e8f, 0xce10_7dfc_a773_c2ac]),
    (0x58fb_9d4b, 0x36e7_07dc, [0x43a3_ef1b_199a_116d, 0xeb5e_396c_29c8_03a0]),
    (0x58fb_9d4b, 0xaf46_f8c6, [0x4e92_d1f2_78ca_89a6, 0xaa18_d338_cbe4_a8ae]),
    (0x58fb_9d4b, 0xa28a_5f4d, [0x11d9_0a8a_e6dd_51cc, 0x8420_c201_a14b_75ab]),
    (0x5c00_d590, 0xd3fd_d3be, [0x4c2f_14f9_0bd3_7fb2, 0x7821_4100_8e60_dfb0]),
    (0x5c00_d590, 0x3ad0_562c, [0x3eee_3f40_4f2f_bcf0, 0x0421_d8aa_2ee9_4535]),
    (0x6874_79fc, 0x32d3_b3b3, [0x4078_4896_9716_4e02, 0x6973_0508_e727_25b8]),
    (0x698f_9962, 0xcf53_a2e1, [0x40ee_1018_e4e9_05c0, 0x7a22_6a70_8633_e5b0]),
    (0x6e00_d1e5, 0x401b_0049, [0x4bda_fd23_9c1e_959a, 0xbd8b_be67_bb72_9595]),
    (0x7503_2933, 0x2f3e_2b40, [0x11cc_e7ac_1513_6406, 0xcaec_c201_a14b_1d80]),
    (0x7503_2933, 0x66e6_3152, [0x4166_6651_6e81_d793, 0xd052_90e4_7557_6f88]),
    (0x8078_614c, 0x8359_8d66, [0x4270_2195_3311_255f, 0x8b83_a9a1_0bb2_41b1]),
    (0x8078_614c, 0x6d0f_f04b, [0x474a_6477_b6cf_f448, 0x9032_2b3d_3273_7eab]),
    (0x8321_a1b0, 0x4a4d_3b03, [0x4cb0_689b_7e30_1a63, 0xdefa_370c_98c0_5faf]),
    (0x8b35_b6cc, 0xc943_252b, [0x433a_28c7_bb54_d087, 0x3808_9d65_c4ed_cdb9]),
    (0x8b35_b6cc, 0xbbbb_ebf6, [0x4074_2ff7_c7d9_90a4, 0xe685_998f_1c6e_3d92]),
    (0x8c6f_add2, 0x8d56_c37d, [0x121f_5261_2894_5000, 0xf1b0_c201_a14b_95b2]),
    (0x958c_542f, 0x8eac_8c4d, [0x4278_3da2_f4ec_8907, 0x9de4_e107_d0b2_5f8e]),
    (0x9762_8e9f, 0xe5a8_12fe, [0x0949_8d3f_6b18_ceb4, 0x2f74_ddac_0fe8_068f]),
    (0x9762_8e9f, 0x7e93_0962, [0x4591_a3bb_a02d_1df9, 0xb925_73af_17cb_92b8]),
    (0x99d2_8373, 0x1410_8683, [0x4314_a607_6de3_8d40, 0x4137_e6aa_2c1a_7bba]),
    (0xa10e_570f, 0xd30c_f4ae, [0x48c3_0969_4dbe_97a9, 0x4bcb_c99a_9ed9_0893]),
    (0xa3e6_2b5f, 0xea21_629b, [0x4028_4869_03dc_5209, 0x63d4_0ab6_d282_2ebf]),
    (0xa3e6_2b5f, 0x030b_538d, [0x4a0a_6620_0b47_f4a1, 0xd2e3_3d6c_b422_749e]),
    (0xa3e6_2b5f, 0x0f9e_d9c2, [0x4d2b_bcae_a06f_5bcd, 0x0a18_7e51_9966_56ae]),
    (0xc14e_510a, 0x454c_9a54, [0x4216_c81e_2e59_92ee, 0xef53_ef12_b09a_ed92]),
    (0xc14e_510a, 0x4705_fc2b, [0x11d9_2a6f_b924_2139, 0xc18f_72aa_ba4f_1893]),
    (0xc66e_8b4e, 0x5da9_14ef, [0x4ffa_94bd_2018_b346, 0x1220_c943_7d4a_01b5]),
    (0xc8f8_c028, 0x2d34_b0c8, [0x42ef_9e27_0fee_3d60, 0x80c0_3cfe_997b_c987]),
    (0xc8f8_c028, 0xab1b_9db3, [0x47a5_2f4f_18a5_4fc1, 0xa66d_3e8b_1c95_b4a6]),
    (0xcb69_e1a3, 0x5683_b21c, [0x4e6c_0d84_4a15_77c3, 0xf43f_5fb5_ae30_93ba]),
    (0xcb69_e1a3, 0xbb0f_fb33, [0x4613_8692_dda0_be83, 0xa6b6_ea2d_3b29_2ca6]),
    (0xccdd_0c0a, 0xf1b6_2404, [0x4846_2836_2a2f_a507, 0xf1c5_b7e7_f3ee_6ca9]),
    (0xccdd_0c0a, 0x3d19_a36e, [0x4027_33f6_456c_e510, 0x5ecb_c6ae_b03d_b7b1]),
    (0xccdd_0c0a, 0x3fff_0e2d, [0x4457_c4a4_4d8a_f789, 0xf7ff_a4f1_72ac_0ba2]),
    (0xccdd_0c0a, 0xaf63_67fa, [0x4137_aea1_4d9c_f9ce, 0x6c95_7411_b12b_5083]),
    (0xccdd_0c0a, 0x6cf9_718d, [0x4eed_d194_6033_a64c, 0xad45_ba11_ed3a_d3b1]),
    (0xccdd_0c0a, 0x2746_4a5e, [0x48ad_8247_9a40_d4a3, 0x6729_1f53_a9c4_b59f]),
    (0xccdd_0c0a, 0x7884_441a, [0x40e5_a5c8_e66a_a477, 0x2061_a758_8b73_bb99]),
    (0xccdd_0c0a, 0x2180_a887, [0x452b_0275_f2b4_beb2, 0x3279_e5e9_48f0_4aaf]),
    (0xd4f3_1cf4, 0x78ac_baf5, [0x11da_3de9_3b0e_fe71, 0x44ba_6289_95af_1184]),
    (0xd4f3_1cf4, 0x66d1_7eaa, [0x11da_3de9_3b0e_fe71, 0x46ba_6289_95af_1184]),
    (0xe600_1b17, 0xa21f_22b2, [0x492d_fc65_d265_07c7, 0xf2c9_6d0b_660f_3195]),
    (0xeb33_34db, 0xb032_b1ad, [0x4935_eb5a_c8f8_6c90, 0x5ec9_250d_77a1_0982]),
];
/// The lists the story keeps its progress in, from b6cb0ceb:0x146e93.
const PROGRESS_LISTS: [u32; 26] = [
    0xadde_fcce, 0xd770_b502, 0x427f_d795, 0x9ec1_083f, 0xbee0_7cbb, 0x1db1_d389, 0x3ca8_5edd, 0x84f5_0707, 0xbaa7_0621,
    0x4940_0941, 0x5817_eb3f, 0xb358_3c6e, 0x0456_8609, 0xeafc_3832, 0x497a_0275, 0x2959_9ac6, 0x63ac_ff42, 0x221f_58b9,
    0xd181_58f7, 0xe462_1753, 0x7dd2_739b, 0x7578_35cd, 0xb4f5_0292, 0xbfaf_fcf7, 0x1f34_d7c2, 0xb787_ddc5,
];
/// How far a mission got, furthest first, as 08d17348:0x55fafc reads it: 3 done, 2, 1.
const PROGRESS: [(u32, u32); 6] = [(0x8e75_a817, 3), (0x6d65_fff1, 3), (0xc964_0383, 2), (0x7437_b693, 2), (0x9d6d_8fb4, 1), (0xafe8_c284, 1)];
const LIST_THERE: u64 = 0x03cd_3ec0; // (list) -> bool
const HAS_FLAG: u64 = 0x03cd_3770; // (list, mission's id: 2, flag) -> bool
const LOOK_AGAIN: u64 = 10_000;
static VERSIONS_ON: AtomicU32 = AtomicU32::new(0);
static NEXT_VERSION: AtomicU64 = AtomicU64::new(0);
static NEXT_ROW: AtomicUsize = AtomicUsize::new(0);
/// How far each row of VERSIONS got.
static REACHED: [AtomicU32; VERSIONS.len()] = [const { AtomicU32::new(0) }; VERSIONS.len()];

/// What the button has to send for a mission in the menu: of several versions the one that got furthest.
fn sent_as(name: u32) -> u32 {
    let mut best = None;
    for (row, reached) in VERSIONS.iter().zip(&REACHED).filter(|(row, _)| row.0 == name) {
        let reached = reached.load(Ordering::Relaxed);
        if best.is_none_or(|(_, r)| reached > r) {
            best = Some((row.1, reached));
        }
    }
    best.map_or(name, |(id, _)| id)
}

/// Whether the button's value can be this mod's own.
fn is_ours(name: u32, value: u32) -> bool {
    value == name || VERSIONS.iter().any(|row| row.0 == name && row.1 == value)
}

/// One row each time, on the script thread, then a pause.
fn look_at_versions(ms: u64) {
    let i = NEXT_ROW.fetch_add(1, Ordering::Relaxed);
    let Some(&(name, id, mission)) = VERSIONS.get(i) else {
        NEXT_ROW.store(0, Ordering::Relaxed);
        NEXT_VERSION.store(ms + LOOK_AGAIN, Ordering::Relaxed);
        return;
    };
    let has = |list: u32, flag: u32| unsafe { yes(native(HAS_FLAG, &[u64::from(list), mission[0], mission[1], u64::from(flag)])) };
    let lists = PROGRESS_LISTS.into_iter().filter(|&l| unsafe { yes(native(LIST_THERE, &[u64::from(l)])) });
    let reached = lists.filter_map(|l| PROGRESS.into_iter().find(|p| has(l, p.0)).map(|p| p.1)).max().unwrap_or(0);
    if REACHED[i].swap(reached, Ordering::Relaxed) != reached {
        log(&format!("mission {name:08x}, version {id:08x}: got to step {reached} of 3"));
    }
}

// ---- following a replay ----
/// The added script code leaves its marks here: replay mode, then the mission's id (two halves).
static MAIL: [AtomicU64; 3] = [const { AtomicU64::new(0) }; 3];
/// Set by the added script code each time the story starts.
static STARTED: AtomicU32 = AtomicU32::new(0);
/// One mark per entry of STAGES: 1 when the game got there, back to 0 once it is in the log.
static MARKS: [AtomicU32; 32] = [const { AtomicU32::new(0) }; 32];

fn replaying() -> bool {
    MAIL[0].load(Ordering::SeqCst) & 0xffff_ffff != 0
}

/// Calls inside the mission runner (script 17ca1d94) that each show how far a mission start got. Each one goes
/// through a few lines of new script code that leave a mark and then make the very same call.
/// (where, called script by import number, called code, values passed, value returned, note the mission id, text)
type Stage = (u32, u8, u32, u8, bool, bool, &'static str);
const STAGES: &[Stage] = &[
    (0x1d7922, 0, 0x049a45, 3, true, false, "the replay script got the press and looks the mission up"),
    (0x1d7938, 0, 0x049c6a, 1, false, false, "mission found: asking whether to replay it"),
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
    if !write(to, &code) {
        return Err("could not write the code".into());
    }
    let mut done = 0;
    for (site, now, want) in sites {
        let there = read_bytes(home_code + site, now.len());
        if there.as_ref() == Some(&want) || (there.as_ref() == Some(&now) && write(home_code + site, &want)) {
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
const SHOW_BEFORE: u32 = 0xfee1_0001;
const SHOW_AFTER: u32 = 0xfee1_0002;
/// machine object, event
static SHOWN: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];
static ORIG_IS_ACTIVE: AtomicUsize = AtomicUsize::new(0);
static ORIG_MAY_RUN: AtomicUsize = AtomicUsize::new(0);
/// thread -> (state, flags, may run: 0 no, 1 yes, 2 not asked)
static MACHINES: Mutex<std::collections::BTreeMap<u32, (i32, u32, u8)>> = Mutex::new(std::collections::BTreeMap::new());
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
    story_started();
    let (machine, event) = (SHOWN[0].load(Ordering::SeqCst), SHOWN[1].load(Ordering::SeqCst) as u32 as i32);
    let state = read::<i32>(machine + 8 + 8)?;
    let mission = read::<u64>(machine + 8 + 0x18).filter(|&p| p != 0)?;
    let (thread, flags) = (read::<u32>(mission + 8 + 0x48)?, read::<u32>(mission + 8 + 0x80)?);
    if !after {
        if event != -1 && thread_info(thread).is_some_and(|t| is_mission(&t.0)) {
            log(&format!("{}     event {event} for the mission, in state {state}", clock()));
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

extern "win64" fn on_is_active(ctx: u64) {
    // {arguments, results, ..}
    unsafe {
        let n = **(ctx as *const *const u32);
        if n == SHOW_BEFORE || n == SHOW_AFTER {
            let _ = catch_unwind(|| show_machine(n == SHOW_AFTER));
            **((ctx + 8) as *const *mut u64) = 0;
            return;
        }
        let f: extern "win64" fn(u64) = std::mem::transmute(ORIG_IS_ACTIVE.load(Ordering::SeqCst));
        f(ctx);
    }
}

extern "win64" fn on_may_run(ctx: u64) {
    unsafe {
        let thread = **(ctx as *const *const u32);
        let f: extern "win64" fn(u64) = std::mem::transmute(ORIG_MAY_RUN.load(Ordering::SeqCst));
        f(ctx);
        let yes = **((ctx + 8) as *const *const u64) != 0;
        let _ = catch_unwind(|| {
            let Ok(mut all) = MACHINES.try_lock() else { return };
            let m = all.entry(thread).or_insert((-1, 0, 2));
            let changed = m.2 != u8::from(yes);
            m.2 = u8::from(yes);
            drop(all);
            if changed && may_log(thread) {
                log(&format!("  conditions {}: {}", if yes { "hold" } else { "do NOT hold" }, thread_text(thread)));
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
static GIVEN: Mutex<Ammo> = Mutex::new(Ammo { given: Vec::new(), seen: Vec::new(), who: 0 });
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

fn yes(r: [u64; 2]) -> bool {
    r[0] & 0xff != 0
}

/// Runs one of the game's script commands, on the game's script thread only. All zeros if it failed.
unsafe fn native(at: u64, args: &[u64]) -> [u64; 2] {
    #[repr(C)]
    struct Call {
        args: *const u64,
        results: *mut u64,
        count: i32,
        results_count: i32,
    }
    static FAILED: AtomicU32 = AtomicU32::new(0);
    let mut a = [0u64; 16];
    a[..args.len()].copy_from_slice(args);
    let mut r = [0u64; 16];
    let mut call = Call { args: a.as_ptr(), results: r.as_mut_ptr(), count: args.len() as i32, results_count: 2 };
    let Some(h) = HOST.get() else { return [0; 2] };
    if let Err(signal) = unsafe { h.memory().call_win64((BASE.load(Ordering::SeqCst) + at) as usize, &[&raw mut call as u64]) } {
        if FAILED.fetch_add(1, Ordering::SeqCst) < 20 {
            log(&format!("error: the game's command at {at:#x} failed (signal {signal})"));
        }
        return [0; 2];
    }
    [r[0], r[1]]
}

// ---- loading a save ----
// Only watched during a replay, for the log: whether the way back is the mod's or the pause menu's own Load Game.
const LOAD_SLOT: u64 = 0x078c_b760; // then its step, 5 = waiting for a choice
const LOAD_MARK: u64 = 0x09df_77c0; // byte: a save is being loaded; +8 the story to start
static LAST_LOAD: AtomicU64 = AtomicU64::new(u64::MAX);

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

/// Every 2 seconds, only while the replayed mission runs.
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
            log(&format!("  playing as {who:08x} ({})", name(who)));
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

// ---- clothes ----
// The story starts from nothing for a replay, so Lucia and Jason come in the clothes the mission gives them. What both
// were wearing when the button was pressed is kept here as plain numbers (item, variant), and put on again once the
// mission runs, with the commands the game's own wardrobe script uses (17ca1d94:0x1c9055 and 0x1cc274).
const LUCIA: u32 = 0xd058_819f;
const JASON: u32 = 0x072b_3ff4;
const NEW_OUTFIT: u64 = 0x03e8_f4a0; // () -> outfit
const DROP_OUTFIT: u64 = 0x03e8_ee50; // (outfit)
const COPY_WORN: u64 = 0x03e8_3710; // (ped, outfit) -> bool
const ADD_ITEM: u64 = 0x03e8_2810; // (outfit, item and variant) -> bool
const LOOK_OF: u64 = 0x03e8_4bb0; // (outfit) -> the key it is loaded under, 12 bytes
const LOADED: u64 = 0x03e8_9020; // (key) -> bool
const PUT_ON: u64 = 0x03e8_2a30; // (ped, key, 0) -> bool
const ACTIVE_OUTFIT: u64 = 0x03e8_48e0; // (character's id, 0) -> name
const KEPT_OUTFIT: u64 = 0x03e8_5a00; // (character's id, name) -> outfit, which stays the game's
const CHARACTER_OF: u64 = 0x04bd_3b00; // (character's id) -> character
const PED_OF: u64 = 0x04bc_e040; // (character) -> ped
const OUTFIT_NATIVES: [u64; 11] = [NEW_OUTFIT, DROP_OUTFIT, COPY_WORN, ADD_ITEM, LOOK_OF, LOADED, PUT_ON, ACTIVE_OUTFIT, KEPT_OUTFIT, CHARACTER_OF, PED_OF];
/// (outfit) -> its list: +4 how many, +8 the items. And the game's own command reading it that way.
const OUTFIT_LIST: u64 = 0x0114_3140;
/// Asks the game to load an outfit: (outfit, who asks: 6 = scripts, when done, when failed: 32 bytes each, zeros = nobody).
/// Up to v17 the clothes were put on without this: the game said yes and nothing changed, as they were not loaded.
const LOAD_OUTFIT: u64 = 0x0279_93d0;
const LOAD_TIME: u64 = 15_000;
const OUTFIT_CHECKS: [(u64, &[u8]); 4] = [
    (LOAD_OUTFIT, &[0x41, 0x56, 0x56, 0x57, 0x53, 0x48, 0x81, 0xec, 0x98, 0x00, 0x00, 0x00, 0x89, 0xce, 0x48, 0x8d]),
    (OUTFIT_LIST, &[0x56, 0x57, 0x48, 0x83, 0xec, 0x28, 0x48, 0x8d, 0x3d, 0x6b, 0x29, 0x75, 0x06, 0x89, 0xce, 0x48, 0x89, 0xf9]),
    (0x03eb_2867, &[0x48, 0x85, 0xc0, 0x0f, 0x84, 0x91, 0x01, 0x00, 0x00, 0x8b, 0x68, 0x04, 0x49, 0x89, 0xc7]),
    (0x03eb_2895, &[0x49, 0x8b, 0x77, 0x08, 0x75, 0x1c, 0x42, 0x8b, 0x14, 0xee]),
];
/// A mission may still dress its people while it starts: for this long the clothes are checked, and put on again if
/// needed, a few times at most. What the mission does with them after that is its own business.
const DRESS_FOR: u64 = 30_000;
const DRESS_CHECK: u64 = 3_000;
const DRESS_TRIES: u32 = 3;
static OUTFIT_ON: AtomicU32 = AtomicU32::new(0);
/// The button was pressed: look at the clothes the next time a script runs.
static LOOK_AT_CLOTHES: AtomicU32 = AtomicU32::new(0);
static NEXT_DRESS: AtomicU64 = AtomicU64::new(0);
static CLOTHES: Mutex<Clothes> = Mutex::new(Clothes { wish: [Vec::new(), Vec::new()], state: [Dress::new(), Dress::new()], loading: [None, None], used: Vec::new() });

struct Clothes {
    /// What to wear, for Lucia and Jason. Outlives the restart into the replay.
    wish: [Vec<u64>; 2],
    state: [Dress; 2],
    loading: [Option<Loading>; 2],
    /// Outfits handed to the game, and when they may go.
    used: Vec<(u32, u64)>,
}

/// An outfit on its way from the disk to a person.
struct Loading {
    outfit: u32,
    key: [u64; 2],
    ped: [u64; 2],
    since: u64,
    /// how many items it has, and what was worn before, for the log
    text: String,
}

#[derive(Debug, PartialEq, Clone, Copy)]
enum Wear {
    Leave,
    PutOn,
    Fits,
}

/// One character in one replay. Someone who comes back as a new person (a retry) is dressed again.
struct Dress {
    ped: [u64; 2],
    since: u64,
    next: u64,
    tries: u32,
    fits: bool,
}

impl Dress {
    const fn new() -> Self {
        Self { ped: [0; 2], since: 0, next: 0, tries: 0, fits: false }
    }

    /// Is it time to look at what this person wears?
    fn due(&mut self, now: u64, ped: [u64; 2]) -> bool {
        if ped != self.ped {
            *self = Self { ped, since: now, next: now, tries: 0, fits: false };
        }
        if ped[0] == 0 || now < self.next || now - self.since > DRESS_FOR {
            return false;
        }
        self.next = now + DRESS_CHECK;
        true
    }

    fn step(&mut self, same: bool) -> Wear {
        if same {
            return if std::mem::replace(&mut self.fits, true) { Wear::Leave } else { Wear::Fits };
        }
        self.fits = false;
        if self.tries >= DRESS_TRIES {
            return Wear::Leave;
        }
        self.tries += 1;
        Wear::PutOn
    }
}

fn can_dress(base: u64) -> bool {
    OUTFIT_NATIVES.iter().all(|&n| is_native(base, n)) && OUTFIT_CHECKS.iter().all(|&(at, b)| read_bytes(base + at, b.len()).as_deref() == Some(b))
}

fn name(who: u32) -> &'static str {
    match who { LUCIA => "Lucia", JASON => "Jason", _ => "someone else" }
}

/// An outfit's number, or nothing: the low half is ffff for "none".
fn outfit(r: [u64; 2]) -> Option<u32> {
    let n = r[0] as u32;
    (n & 0xffff != 0xffff).then_some(n)
}

/// The items in one of the game's outfits, in a fixed order.
fn items(outfit: u32) -> Option<Vec<u64>> {
    let list = (BASE.load(Ordering::SeqCst) + OUTFIT_LIST) as usize;
    // SAFETY: checked by `can_dress`; it takes an outfit's number.
    let at = unsafe { HOST.get()?.memory().call_win64(list, &[u64::from(outfit)]) }.ok().filter(|&p| p != 0)?;
    let n = read::<u32>(at + 4)? as usize;
    if n == 0 || n > 256 {
        return None;
    }
    let raw = read_bytes(read::<u64>(at + 8)?, n * 8)?;
    let mut all: Vec<u64> = raw.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).filter(|&i| i as u32 != 0).collect();
    all.sort_unstable();
    Some(all)
}

unsafe fn ped_of(who: u32) -> [u64; 2] {
    unsafe {
        let character = native(CHARACTER_OF, &[u64::from(who)]);
        if character[0] == 0 { [0; 2] } else { native(PED_OF, &character) }
    }
}

/// What this person has on now.
unsafe fn worn(ped: [u64; 2]) -> Option<Vec<u64>> {
    unsafe {
        let o = outfit(native(NEW_OUTFIT, &[]))?;
        let copied = native(COPY_WORN, &[ped[0], ped[1], u64::from(o)])[0] & 0xff != 0;
        let all = if copied { items(o) } else { None };
        native(DROP_OUTFIT, &[u64::from(o)]);
        all
    }
}

fn items_text(all: &[u64]) -> String {
    all.iter().map(|&i| if i >> 32 == 0 { format!("{:08x}", i as u32) } else { format!("{:08x}/{:08x}", i as u32, i >> 32) }).collect::<Vec<_>>().join(" ")
}

/// Right after the button was pressed, still in the normal story: remembers what both are wearing.
fn remember_clothes() -> Option<()> {
    if replaying() {
        log("clothes: already in a replay, keeping those from before it");
        return None;
    }
    let mut clothes = CLOTHES.try_lock().ok()?;
    for (k, who) in [LUCIA, JASON].into_iter().enumerate() {
        let (from, all) = unsafe {
            let ped = ped_of(who);
            match if ped[0] != 0 { worn(ped) } else { None } {
                Some(all) => ("wears", Some(all)),
                // not around at the moment: what the game would dress them in
                None => {
                    let id = u64::from(who);
                    let active = native(ACTIVE_OUTFIT, &[id, 0])[0] as u32;
                    ("is not here and would wear", outfit(native(KEPT_OUTFIT, &[id, u64::from(active)])).and_then(items))
                }
            }
        };
        match &all {
            Some(a) => log(&format!("clothes: {} {from} {}", name(who), items_text(a))),
            None => log(&format!("clothes: could not see what {} wears: the mission decides", name(who))),
        }
        clothes.wish[k] = all.unwrap_or_default();
    }
    Some(())
}

/// Twice a second on the script thread while the replayed mission runs.
fn dress(now: u64) -> Option<()> {
    let mission = MISSION_THREAD.load(Ordering::SeqCst);
    let mut clothes = CLOTHES.try_lock().ok()?;
    let clothes = &mut *clothes;
    clothes.used.retain(|&(o, until)| {
        if now >= until {
            unsafe { native(DROP_OUTFIT, &[u64::from(o)]) };
        }
        now < until
    });
    if !replaying() || mission == 0 || MACHINES.try_lock().ok()?.get(&mission)?.0 != 7 {
        return None;
    }
    for (k, who) in [LUCIA, JASON].into_iter().enumerate() {
        let (wish, state, loading) = (&clothes.wish[k], &mut clothes.state[k], &mut clothes.loading[k]);
        if wish.is_empty() {
            continue;
        }
        unsafe {
            let ped = ped_of(who);
            let due = state.due(now, ped);
            if let Some(l) = loading.take() {
                let ready = l.ped == ped && yes(native(LOADED, &l.key));
                if !ready && l.ped == ped && now - l.since < LOAD_TIME {
                    *loading = Some(l);
                    continue;
                }
                let took = now - l.since;
                let what = match ready {
                    true if yes(native(PUT_ON, &[ped[0], ped[1], l.key[0], l.key[1], 0])) => "put on",
                    true => "REFUSED",
                    false if l.ped != ped => "dropped, they are someone new",
                    false => "NOT LOADED in time",
                };
                log(&format!("CLOTHES for {}, try {}: {}, {what} after {took} ms", name(who), state.tries, l.text));
                clothes.used.push((l.outfit, now + 10_000));
                state.next = now + DRESS_CHECK;
                continue;
            }
            if !due {
                continue;
            }
            let Some(has) = worn(ped) else { continue };
            match state.step(has == *wish) {
                Wear::Leave => {}
                Wear::Fits => log(&format!("clothes: {} wears what you picked", name(who))),
                Wear::PutOn => match load(wish) {
                    Ok((outfit, key, added)) => {
                        let text = format!("{added} of {} items, had on {}", wish.len(), items_text(&has));
                        *loading = Some(Loading { outfit, key, ped, since: now, text });
                    }
                    Err(e) => log(&format!("error: clothes for {}: {e}", name(who))),
                },
            }
        }
    }
    Some(())
}

/// Makes an outfit of these items and has the game load it: its number, the key it loads under, how many items it took.
unsafe fn load(wish: &[u64]) -> Result<(u32, [u64; 2], usize), &'static str> {
    unsafe {
        let o = outfit(native(NEW_OUTFIT, &[])).ok_or("the game has no outfit to spare")?;
        let id = u64::from(o);
        let added = wish.iter().filter(|&&i| yes(native(ADD_ITEM, &[id, i]))).count();
        let nobody = [0u64; 4];
        let asked = added > 0 && HOST.get().is_some_and(|h| h.memory().call_win64((BASE.load(Ordering::SeqCst) + LOAD_OUTFIT) as usize, &[id, 6, nobody.as_ptr() as u64, nobody.as_ptr() as u64]).is_ok());
        let key = if asked { native(LOOK_OF, &[id]) } else { [0; 2] };
        if key == [0; 2] {
            native(DROP_OUTFIT, &[id]);
            return Err("the outfit could not be asked for");
        }
        Ok((o, key, added))
    }
}

// ---- the end of a replay ----
// The released game has no way back: a replay that is quit or beaten leaves a half-working free roam. So the mod
// restarts the story and has it load the newest save, the way the game does when it starts up: a switch that says
// "load the newest save" (the game turns it off again itself), then the script command that restarts a game mode.
// Without the switch that command starts a NEW game, so nothing happens unless every check below fits.
// The replay setting is not kept: the game forgets it as soon as the story has read it.
const LOAD_NEWEST: u64 = 0x078b_27f0; // byte
const SAVE_COUNT: u64 = 0x09df_77d0; // how many saves the game found
const RESTART: u64 = 0x03c0_fe80; // (game mode, 0) -> how far it is
const DEAD: u64 = 0x03c0_ddb0; // (entity) -> bool
const FADED_OUT: u64 = 0x03cd_4910; // () -> bool
const RETURN_NATIVES: [u64; 4] = [RESTART, PLAYER_PED, DEAD, FADED_OUT];
/// The code that sets the switch, the start-up that uses it, the restart that reads it, and what then loads the save.
const RETURN_CHECKS: [(u64, &[u8]); 5] = [
    (0x01b4_5c30, &[0x88, 0x0d, 0xba, 0xcb, 0xd6, 0x05, 0xc3]),
    (0x01b6_b700, &[0x83, 0x3d, 0xc9, 0xc0, 0x28, 0x08, 0x00, 0x7e, 0x0e, 0xb1, 0x01]),
    (0x02af_e6fa, &[0xe8, 0x81, 0xe1, 0x1a, 0xff, 0x8a, 0x8f, 0x99, 0x01, 0x00, 0x00, 0x08, 0xd8]),
    (0x028b_b6f0, &[0x56, 0x48, 0x83, 0xec, 0x20, 0x83, 0x3d, 0x04, 0x71, 0xff, 0x04, 0x01, 0x74, 0x2e]),
    (0x0289_e250, &[0x56, 0x48, 0x83, 0xec, 0x40, 0x8b, 0x41, 0x10, 0x48, 0x89, 0xce, 0x48, 0x83, 0xf8, 0x04]),
];
/// This long after the mission stopped with the player alive and the screen not black, or this long whatever is
/// going on. A retry from a checkpoint has to start the mission again before that.
const WAIT: u64 = 15_000;
const WAIT_ANYWAY: u64 = 60_000;
/// Quitting a mission makes the game set the world back to before it, with the mission waiting to be started. In a
/// replay that is an old point of the story. Once that is on the screen nothing else is coming, so do not stay in it.
const WAIT_QUIT: u64 = 3_000;
const TRY_AGAIN: u64 = 30_000;
static RETURN_ON: AtomicU32 = AtomicU32::new(0);
static NEXT_END: AtomicU64 = AtomicU64::new(0);
static ENDING: Mutex<Ending> = Mutex::new(Ending::new());

/// The two commands scripts save the game with: () -> bool. In a replay the world is not the player's, and the newest
/// save has to stay the one from before it, so there they only say "done". (Saving from the menu still works.)
const AUTO_SAVE: u64 = 0x0446_0fb0;
const SCRIPT_SAVE: u64 = 0x0446_1180;
const SAVE_EXPECT: [u8; 10] = [0x56, 0x57, 0x48, 0x83, 0xec, 0x28, 0x83, 0x79, 0x10, 0x00];
static ORIG_SAVE: [AtomicUsize; 2] = [const { AtomicUsize::new(0) }; 2];
static SAVES_SKIPPED: AtomicU32 = AtomicU32::new(0);

fn save(which: usize, ctx: u64) {
    if replaying() {
        unsafe { **((ctx + 8) as *const *mut u64) = 1 };
        if SAVES_SKIPPED.fetch_add(1, Ordering::SeqCst) < 20 {
            let _ = catch_unwind(|| log("the game wanted to save during the replay: skipped"));
        }
        return;
    }
    let f: extern "win64" fn(u64) = unsafe { std::mem::transmute(ORIG_SAVE[which].load(Ordering::SeqCst)) };
    f(ctx);
}

extern "win64" fn on_auto_save(ctx: u64) {
    save(0, ctx);
}

extern "win64" fn on_script_save(ctx: u64) {
    save(1, ctx);
}

#[derive(Debug, PartialEq, Clone, Copy)]
enum End {
    Nothing,
    Stopped,
    StartedAgain,
    GoBack,
    GiveUp,
}

/// Follows one replay. Only counts time in which the game's scripts run, so not while the game is paused.
struct Ending {
    ran: bool,
    stopped: bool,
    last: u64,
    free: u64,
    all: u64,
    tries: u32,
}

impl Ending {
    const fn new() -> Self {
        Self { ran: false, stopped: false, last: 0, free: 0, all: 0, tries: 0 }
    }

    /// `free`: the player is alive and sees the game. `waiting`: the mission is there again, but not started.
    fn step(&mut self, now: u64, running: bool, free: bool, waiting: bool) -> End {
        let passed = now.saturating_sub(self.last).min(1000);
        self.last = now;
        if self.tries > 0 {
            // the story is about to restart; this whole struct is new once it has
            self.all += passed;
            if self.all < TRY_AGAIN || self.tries > 3 {
                return End::Nothing;
            }
            self.all = 0;
            self.tries += 1;
            return if self.tries > 3 { End::GiveUp } else { End::GoBack };
        }
        if running {
            let again = std::mem::take(&mut self.stopped);
            self.ran = true;
            return if again { End::StartedAgain } else { End::Nothing };
        }
        if !self.ran {
            return End::Nothing;
        }
        if !self.stopped {
            (self.stopped, self.free, self.all) = (true, 0, 0);
            return End::Stopped;
        }
        self.all += passed;
        self.free = if free { self.free + passed } else { 0 };
        if self.free < if waiting { WAIT_QUIT } else { WAIT } && self.all < WAIT_ANYWAY {
            return End::Nothing;
        }
        (self.all, self.tries) = (0, 1);
        End::GoBack
    }
}

fn can_return(base: u64) -> bool {
    RETURN_NATIVES.iter().all(|&n| is_native(base, n)) && RETURN_CHECKS.iter().all(|&(at, b)| read_bytes(base + at, b.len()).as_deref() == Some(b))
}

/// Twice a second on the script thread, in replay mode only.
fn watch_end(now: u64) -> Option<()> {
    let mission = MISSION_THREAD.load(Ordering::SeqCst);
    if !replaying() || mission == 0 {
        return None;
    }
    let state = MACHINES.try_lock().ok()?.get(&mission).map_or(-1, |m| m.0);
    let running = state == 7 && thread_info(mission).is_some_and(|t| is_mission(&t.0));
    let base = BASE.load(Ordering::SeqCst);
    let mut ending = ENDING.try_lock().ok()?;
    let player = || unsafe {
        let ped = native(PLAYER_PED, &[]);
        (ped[0] != 0, ped[0] != 0 && yes(native(DEAD, &ped)), yes(native(FADED_OUT, &[])))
    };
    let (there, dead, dark) = if running || !ending.stopped { (false, false, false) } else { player() };
    match ending.step(now, running, there && !dead && !dark, (1..7).contains(&state)) {
        End::Nothing => {}
        End::Stopped => log(&format!("{} THE REPLAY STOPPED (state {state}): back to your save soon, unless it starts again", clock())),
        End::StartedAgain => log(&format!("{} the replay started again: staying in it", clock())),
        End::GoBack => {
            let saves = read::<i32>(base + SAVE_COUNT)?;
            log(&format!("{} BACK TO THE STORY: state {state}, player there {there}, dead {dead}, dark {dark}, {saves} saves, try {}", clock(), ending.tries));
            if saves <= 0 {
                log("error: the game knows no save, so it would start a new game: not restarting");
                ending.tries = 9;
            } else if !write(base + LOAD_NEWEST, &[1]) {
                log("error: could not ask for the newest save: not restarting");
                ending.tries = 9;
            } else {
                let answer = unsafe { native(RESTART, &[u64::from(STORY), 0]) };
                log(&format!("  the story restarts and loads the newest save (answer {})", answer[0] as u32));
            }
        }
        End::GiveUp => {
            write(base + LOAD_NEWEST, &[0]);
            log("error: the story did not restart: use Load Game in the pause menu");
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
static ORIG_CHECK: AtomicUsize = AtomicUsize::new(0);
static ORIG_GATE: AtomicUsize = AtomicUsize::new(0);
/// What was last written to the log, per "how" (0 to 2) and for the gate.
static LAST_CHECK: [AtomicU64; 4] = [const { AtomicU64::new(u64::MAX) }; 4];

/// Is this the replayed mission? `id` points at 16 bytes the engine reads itself.
unsafe fn replayed(id: *const [u64; 2]) -> bool {
    let id = unsafe { id.read_unaligned() };
    replaying() && is_mission(&id)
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

extern "win64" fn on_check(result: u64, ctx: u64, how: u64) -> u64 {
    let f: extern "win64" fn(u64, u64, u64) -> u64 = unsafe { std::mem::transmute(ORIG_CHECK.load(Ordering::SeqCst)) };
    let r = f(result, ctx, how);
    unsafe {
        let record = *((ctx + 0x18) as *const u64);
        if record != 0 && replayed(record as *const _) {
            let _ = catch_unwind(|| log_check(result, ctx));
            *(result as *mut u8) = 1;
            *((result + 4) as *mut u32) = 0;
            *((result + 8) as *mut u8) = 1;
            return r | 1;
        }
    }
    r
}

extern "win64" fn on_gate(thread: u64, ctx: u64, reason: u64) -> u64 {
    let f: extern "win64" fn(u64, u64, u64) -> u64 = unsafe { std::mem::transmute(ORIG_GATE.load(Ordering::SeqCst)) };
    let r = f(thread, ctx, reason);
    unsafe {
        if !replayed((thread + 8) as *const _) {
            return r;
        }
        let _ = catch_unwind(|| {
            let base = BASE.load(Ordering::SeqCst);
            let at: extern "win64" fn(u64) -> u32 = std::mem::transmute(base + PLACE_STEP);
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

/// The new code. On the way it tells the mod that the story starts, and in which mode.
fn ours(enc: &Encoding) -> Vec<u8> {
    let (mode, mission, started) = (MAIL[0].as_ptr() as u64, MAIL[1].as_ptr() as u64, STARTED.as_ptr() as u64);
    let mut code = enc.store(OURS_START);
    code.extend(enc.store(&[
        (0x30, &mode.to_le_bytes()), (0x03, &[]), (0x73, &[0]),    // argument 1, replay mode
        (0x30, &mission.to_le_bytes()), (0x21, &[]), (0x73, &[0]), // no mission yet: half an id fits none
        (0x30, &started.to_le_bytes()), (0x22, &[]), (0x73, &[0]),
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

static OUR_CALL: OnceLock<Vec<u8>> = OnceLock::new();

/// Puts the missing line back. `story` is the loaded story script, which is about to run.
fn add_service(base: u64, story: u64) -> Result<&'static str, String> {
    let enc = Encoding::read(base).ok_or("the interpreter looks different")?;
    let (launcher, our_call) = (enc.store(&[CALL_LAUNCHER]), enc.store(&[CALL_OURS]));
    let _ = OUR_CALL.set(our_call.clone());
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
    let code = ours(&enc);
    if code.len() > SPARE_LEN {
        return Err("the new code does not fit".into());
    }
    let there = read_bytes(spare, SPARE_LEN).ok_or("cannot read the spare code")?;
    if there.iter().any(|&b| b != 0) && !there.starts_with(&code) {
        return Err("the end of the service's script is not empty".into());
    }
    if !write(spare, &code) {
        return Err("could not write the new code".into());
    }
    match follow_stages(&enc, spare - SPARE) {
        Ok(n) => log(&format!("following {n} steps of the mission runner")),
        Err(e) => log(&format!("not following the mission runner: {e}")),
    }
    if !write(story_code + STORY_CALL, &our_call) {
        return Err("could not write the call".into());
    }
    Ok("added the replay service to the story script")
}


/// Every script id runs through here, very often: only plain reads that the interpreter is about to do itself.
extern "win64" fn on_interpret(thread: u64) {
    unsafe {
        if thread == 0 || *((thread + 0x10) as *const u8) != 1 {
            return;
        }
        let frame = *((thread + 0x48) as *const u64);
        let module = if frame != 0 { *((frame + 8) as *const u64) } else { 0 };
        let id = if module != 0 { *((module + 0x10) as *const u32) } else { 0 };
        if STARTED.load(Ordering::Relaxed) != 0 {
            let _ = catch_unwind(story_started);
        }
        if id == STORY {
            let _ = catch_unwind(|| watch_story(module));
        }
        if id != HOME {
            return;
        }
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let ms = now_ms();
        if LOOK_AT_CLOTHES.load(Ordering::Relaxed) != 0 && LOOK_AT_CLOTHES.swap(0, Ordering::SeqCst) != 0 && OUTFIT_ON.load(Ordering::Relaxed) != 0 {
            let _ = catch_unwind(remember_clothes);
        }
        if ms >= NEXT.load(Ordering::Relaxed) {
            NEXT.store(ms + 33, Ordering::Relaxed);
            let _ = catch_unwind(|| now_and_then(ms));
        }
    }
}

/// 30 times a second on the script thread.
fn now_and_then(ms: u64) {
    let due = |next: &AtomicU64, every: u64| ms >= next.load(Ordering::Relaxed) && { next.store(ms + every, Ordering::Relaxed); true };
    for (mark, stage) in MARKS.iter().zip(STAGES) {
        if mark.load(Ordering::Relaxed) != 0 {
            mark.store(0, Ordering::SeqCst);
            let id = if stage.5 { format!(" (mission {:016x}-{:016x})", MAIL[1].load(Ordering::SeqCst), MAIL[2].load(Ordering::SeqCst)) } else { String::new() };
            log(&format!("runner: {}{id}", stage.6));
        }
    }
    if !replaying() {
        if VERSIONS_ON.load(Ordering::Relaxed) != 0 && ms >= NEXT_VERSION.load(Ordering::Relaxed) {
            look_at_versions(ms);
        }
        return;
    }
    let _ = watch_load();
    if AMMO_ON.load(Ordering::Relaxed) != 0 && due(&NEXT_AMMO, 2000) {
        let _ = refill();
    }
    if OUTFIT_ON.load(Ordering::Relaxed) != 0 && due(&NEXT_DRESS, 500) {
        let _ = dress(ms);
    }
    if RETURN_ON.load(Ordering::Relaxed) != 0 && due(&NEXT_END, 500) {
        let _ = watch_end(ms);
    }
}

/// The added code says that the story starts, so whatever was known about the last replay is over. Not judged by where
/// the script is loaded, as up to v17: it can come back to the same place, and then the game's own saves stayed off.
fn story_started() {
    if STARTED.swap(0, Ordering::SeqCst) == 0 {
        return;
    }
    forget();
    log(if replaying() { "the story started in REPLAY mode" } else { "the story started in normal mode" });
}

/// Everything but MAIL, which the added code keeps itself.
fn forget() {
    MISSION_THREAD.store(0, Ordering::SeqCst);
    LINES_LEFT.store(if replaying() { 3000 } else { 200 }, Ordering::SeqCst);
    SAVES_SKIPPED.store(0, Ordering::SeqCst);
    MENU_LINES.store(150, Ordering::SeqCst);
    LAST_CHECK.iter().for_each(|m| m.store(u64::MAX, Ordering::SeqCst));
    if let Ok(mut g) = GIVEN.try_lock() {
        *g = Ammo { given: Vec::new(), seen: Vec::new(), who: 0 };
    }
    if let Ok(mut e) = ENDING.try_lock() {
        *e = Ending::new();
    }
    if let Ok(mut c) = CLOTHES.try_lock() {
        c.state = [Dress::new(), Dress::new()];
        c.loading = [None, None];
    }
    if let Ok(mut m) = MACHINES.try_lock() {
        m.clear();
    }
}

/// The story script is about to run: if it is fresh from the disk, put the missing line back.
unsafe fn watch_story(module: u64) {
    static TRIES: AtomicU32 = AtomicU32::new(0);
    static TOLD: Mutex<String> = Mutex::new(String::new());
    let (code, size) = unsafe { (*((module + 0xe8) as *const u64), *((module + 0xf8) as *const u32)) };
    if code != 0 && size == STORY_SIZE && OUR_CALL.get().is_some_and(|c| unsafe { std::slice::from_raw_parts((code + STORY_CALL) as *const u8, c.len()) } == &c[..]) {
        return;
    }
    if TRIES.load(Ordering::Relaxed) > 200 {
        return;
    }
    match add_service(BASE.load(Ordering::SeqCst), module) {
        Ok(t) => {
            TRIES.store(0, Ordering::Relaxed);
            MAIL.iter().for_each(|m| m.store(0, Ordering::SeqCst));
            forget();
            log(t);
        }
        Err(e) => {
            TRIES.fetch_add(1, Ordering::Relaxed);
            let line = format!("error: replay service not added: {e}");
            if let Ok(mut told) = TOLD.lock().map(|t| t).or_else(|p| Ok::<_, ()>(p.into_inner())) {
                if *told != line {
                    log(&line);
                    *told = line;
                }
            }
        }
    }
}

/// Calls `to(rcx)` in the middle of a function, where the stack is 16-byte aligned, with every register put back
/// afterwards; then runs `moved`, the instructions that made room for the jump here, and goes on at `back`.
fn stub(to: u64, moved: &[u8], back: u64) -> Vec<u8> {
    // push rax rcx rdx r8-r11; sub rsp,68h; save xmm0-5; call; and all of it back
    let mut code = vec![0x50, 0x51, 0x52, 0x41, 0x50, 0x41, 0x51, 0x41, 0x52, 0x41, 0x53, 0x48, 0x83, 0xec, 0x68];
    for n in 0..6u8 {
        code.extend([0xf3, 0x0f, 0x7f, 0x44 | (n << 3), 0x24, n * 0x10]);
    }
    code.extend([0x48, 0x83, 0xec, 0x20, 0x48, 0xb8]);
    code.extend(to.to_le_bytes());
    code.extend([0xff, 0xd0, 0x48, 0x83, 0xc4, 0x20]);
    for n in 0..6u8 {
        code.extend([0xf3, 0x0f, 0x6f, 0x44 | (n << 3), 0x24, n * 0x10]);
    }
    code.extend([0x48, 0x83, 0xc4, 0x68, 0x41, 0x5b, 0x41, 0x5a, 0x41, 0x59, 0x41, 0x58, 0x5a, 0x59, 0x58]);
    code.extend(moved);
    code.extend([0xff, 0x25, 0, 0, 0, 0]);
    code.extend(back.to_le_bytes());
    code
}

/// A jump from `site` to `to`, filled up with nops to the length of the moved instructions.
fn jump(site: u64, to: u64) -> Option<[u8; INTERPRET_BODY_MOVED]> {
    let mut b = [0x90; INTERPRET_BODY_MOVED];
    b[0] = 0xe9;
    b[1..5].copy_from_slice(&i32::try_from(to as i64 - (site as i64 + 5)).ok()?.to_le_bytes());
    Some(b)
}

fn hook_interpreter(h: &Host, base: u64) -> Result<(), String> {
    let site = base + INTERPRET_BODY;
    if read_bytes(site, INTERPRET_BODY_EXPECT.len()).as_deref() != Some(&INTERPRET_BODY_EXPECT[..]) {
        return Err("the script interpreter looks different".into());
    }
    let moved = &INTERPRET_BODY_EXPECT[..INTERPRET_BODY_MOVED];
    let code = stub(on_interpret as extern "win64" fn(u64) as usize as u64, moved, site + moved.len() as u64);
    // SAFETY: tested on a stand-in with the game's own bytes (tests.rs); the game does not run yet.
    unsafe {
        let at = h.hooks().alloc_near_stub(&code).ok_or("no memory near the script interpreter")?;
        let jump = jump(site, at as u64).ok_or("the memory is too far from the script interpreter")?;
        if !h.hooks().stage_patch(site as usize, moved, &jump) {
            return Err("another mod changes the same place in the script interpreter".into());
        }
    }
    Ok(())
}

/// Puts `to` in front of a function; other mods can do the same.
fn hook(h: &Host, base: u64, at: u64, expect: &[u8], to: usize, orig: &'static AtomicUsize) -> Result<(), String> {
    let (api, mut handle) = (h.raw().detours, 0u64);
    let desc = DetourDesc { size: size_of::<DetourDesc>() as u32, flags: 0, target: (base + at) as usize, expected: expect.as_ptr(), expected_len: expect.len(), detour: to, out_original: orig.as_ptr() };
    // SAFETY: `expect` is whole instructions of the function at `at`, and `to` takes the same values.
    match unsafe { (api.install)(api.ctx, &desc, &mut handle) } {
        HOOK_OK => Ok(()),
        status => Err(format!("{at:#x} cannot be hooked (status {status})")),
    }
}

type Hook = (u64, &'static [u8], usize, &'static AtomicUsize);

fn required() -> [Hook; 4] {
    [
        (REFRESH, REFRESH_EXPECT, on_refresh as extern "win64" fn(u64, u64) as usize, &ORIG_REFRESH),
        (CHECK, &CHECK_EXPECT, on_check as extern "win64" fn(u64, u64, u64) -> u64 as usize, &ORIG_CHECK),
        (GATE, &GATE_EXPECT, on_gate as extern "win64" fn(u64, u64, u64) -> u64 as usize, &ORIG_GATE),
        (IS_ACTIVE, &IS_ACTIVE_EXPECT, on_is_active as extern "win64" fn(u64) as usize, &ORIG_IS_ACTIVE),
    ]
}

fn wanted() -> [Hook; 3] {
    [
        (POST, POST_EXPECT, on_post as extern "win64" fn(u64, u32, u64, u64) -> u64 as usize, &ORIG_POST),
        (MENU_EVENT, MENU_EVENT_EXPECT, on_menu_event as extern "win64" fn(u64) -> u64 as usize, &ORIG_MENU_EVENT),
        (MAY_RUN, &MAY_RUN_EXPECT, on_may_run as extern "win64" fn(u64) as usize, &ORIG_MAY_RUN),
    ]
}

fn saves() -> [Hook; 2] {
    [
        (AUTO_SAVE, &SAVE_EXPECT, on_auto_save as extern "win64" fn(u64) as usize, &ORIG_SAVE[0]),
        (SCRIPT_SAVE, &SAVE_EXPECT, on_script_save as extern "win64" fn(u64) as usize, &ORIG_SAVE[1]),
    ]
}

/// What the hooks lean on without hooking it.
fn fits(base: u64) -> bool {
    read::<[u8; 8]>(base + UNLOCKED) == Some(UNLOCKED_EXPECT) && read_bytes(base + PLACE_STEP, PLACE_STEP_EXPECT.len()).as_deref() == Some(&PLACE_STEP_EXPECT[..]) && Encoding::read(base).is_some()
}

struct Replay;

impl NativeMod for Replay {
    fn init(host: Host) -> Result<Self, String> {
        let (base, stamp) = (host.title_base() as u64, host.title_timestamp());
        let _ = HOST.set(host);
        let h = HOST.get().ok_or("no host")?;
        BASE.store(base, Ordering::SeqCst);
        if stamp != TIMESTAMP || !fits(base) {
            return Err("this is another version of the game; no Replay button".into());
        }
        // What can only do harm half done comes first; the button itself last.
        for (at, expect, to, orig) in saves() {
            hook(h, base, at, expect, to, orig).map_err(|e| format!("saving could not be paused during a replay: {e}"))?;
        }
        AMMO_ON.store(u32::from(AMMO_NATIVES.iter().all(|&n| is_native(base, n))), Ordering::SeqCst);
        OUTFIT_ON.store(u32::from(can_dress(base)), Ordering::SeqCst);
        VERSIONS_ON.store(u32::from(is_native(base, LIST_THERE) && is_native(base, HAS_FLAG)), Ordering::SeqCst);
        RETURN_ON.store(u32::from(can_return(base)), Ordering::SeqCst);
        for (on, what) in [(&AMMO_ON, "no ammo in a replay"), (&OUTFIT_ON, "the mission picks the clothes"), (&RETURN_ON, "use Load Game after a replay")] {
            if on.load(Ordering::SeqCst) == 0 {
                log(&format!("error: some of the game's commands look different: {what}"));
            }
        }
        for (at, expect, to, orig) in wanted() {
            if let Err(e) = hook(h, base, at, expect, to, orig) {
                log(&format!("error: less in the log: {e}"));
            }
        }
        hook_interpreter(h, base)?;
        for (at, expect, to, orig) in required() {
            hook(h, base, at, expect, to, orig)?;
        }
        READY.store(true, Ordering::SeqCst);
        log("mission replay 18.2 ready: Progress > Story Recap");
        Ok(Self)
    }
}

declare_mod!(Replay);
