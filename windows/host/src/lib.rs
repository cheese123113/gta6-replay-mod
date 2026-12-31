// What Mission Replay needs from PengVIn's mod interface, done with Windows' own means, so that the mod is one source
// for both. Names and shapes follow the real `pengvin-mod` crate; only what the mod uses is here.
//
// Finds the game in this process, then starts the mod. Writes nothing but replay.log beside the DLL.
//
// Credit: the way this finds the game image is ported from "worldsmith by worldsmithh" (GPL-3.0-or-later,
// https://github.com/worldsmithh/WorldSmithTrainerVI), so this is GPL-3.0-or-later too.
#![cfg(windows)]

use std::ffi::c_void;
use std::io::Write;
use std::path::PathBuf;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::time::{Duration, Instant};

#[repr(C)]
struct Region {
    base: usize,
    allocation: usize,
    allocation_protect: u32,
    partition: u16,
    size: usize,
    state: u32,
    protect: u32,
    kind: u32,
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn GetCurrentProcess() -> *mut c_void;
    fn ReadProcessMemory(process: *mut c_void, at: *const c_void, to: *mut c_void, len: usize, done: *mut usize) -> i32;
    fn WriteProcessMemory(process: *mut c_void, at: *mut c_void, from: *const c_void, len: usize, done: *mut usize) -> i32;
    fn VirtualAlloc(at: *const c_void, len: usize, kind: u32, protect: u32) -> *mut c_void;
    fn VirtualProtect(at: *const c_void, len: usize, protect: u32, old: *mut u32) -> i32;
    fn VirtualQuery(at: *const c_void, out: *mut Region, len: usize) -> usize;
    fn FlushInstructionCache(process: *mut c_void, at: *const c_void, len: usize) -> i32;
    fn GetModuleFileNameW(module: *mut c_void, out: *mut u16, len: u32) -> u32;
}

const COMMIT: u32 = 0x1000;
const RESERVE: u32 = 0x2000;
const NO_ACCESS: u32 = 0x01;
const READ_WRITE: u32 = 0x04;
const RUN_READ: u32 = 0x20;
const RUN_READ_WRITE: u32 = 0x40;
const GUARD: u32 = 0x100;

// ---- the game, build 1.0.2.1 ----
const GUID: [u8; 16] = [0xba, 0x12, 0x69, 0x2a, 0x4f, 0xeb, 0x7f, 0x42, 0x4c, 0x4c, 0x44, 0x20, 0x50, 0x44, 0x42, 0x2e];
const AGE: u32 = 1;
const SIZE_OF_IMAGE: u32 = 0x0b06_d000;
/// What that build has in its header. Ports that rebuild the program may change it, the id above stays.
const TIMESTAMP: u32 = 1_794_606_036;
/// Two places the mod checks first; once they are there, the port is done putting the game into memory.
const LOADED: [(usize, [u8; 8]); 2] = [
    (0x03de_2550 + 19, [0xc5, 0xf9, 0x7f, 0xb4, 0x24, 0xc0, 0x04, 0x00]),
    (0x0238_3270, [0x85, 0xd2, 0x74, 0x0f, 0x48, 0x85, 0xc9, 0x74]),
];

fn read(at: usize, out: &mut [u8]) -> bool {
    let mut got = 0;
    // SAFETY: Windows checks the address itself; `out` is ours.
    unsafe { ReadProcessMemory(GetCurrentProcess(), at as _, out.as_mut_ptr().cast(), out.len(), &mut got) != 0 && got == out.len() }
}

fn array<const N: usize>(at: usize) -> Option<[u8; N]> {
    let mut b = [0; N];
    read(at, &mut b).then_some(b)
}

fn word(at: usize) -> Option<u32> {
    array(at).map(u32::from_le_bytes)
}

fn is_game(base: usize) -> Option<bool> {
    if array(base)? != *b"MZ" {
        return Some(false);
    }
    let pe = base + word(base + 0x3c)? as usize;
    if word(pe)? != 0x4550 || array(pe + 0x18)? != [0x0b, 0x02] {
        return Some(false);
    }
    let header = pe + 0x18;
    // Larp More Better rebuilds the game as larp.exe: same code at the same addresses, extra sections at the end.
    if word(header + 56)? < SIZE_OF_IMAGE {
        return Some(false);
    }
    let (list, size) = (base + word(header + 112 + 6 * 8)? as usize, word(header + 112 + 6 * 8 + 4)?);
    for k in 0..(size / 28).min(16) as usize {
        let entry = list + k * 28;
        if word(entry + 12)? != 2 {
            continue;
        }
        let id = base + word(entry + 20)? as usize;
        if array(id)? == *b"RSDS" {
            return Some(array(id + 4)? == GUID && word(id + 20)? == AGE);
        }
    }
    Some(false)
}

fn find_game() -> Option<usize> {
    let mut at = 0x1_0000;
    while at < 0x7fff_ffff_0000 {
        // SAFETY: a plain structure that Windows fills in.
        let mut r: Region = unsafe { std::mem::zeroed() };
        if unsafe { VirtualQuery(at as _, &mut r, size_of::<Region>()) } == 0 {
            break;
        }
        let readable = r.state == COMMIT && r.protect & (NO_ACCESS | GUARD) == 0;
        if readable && r.base % 0x1_0000 == 0 && is_game(r.base) == Some(true) {
            return Some(r.base);
        }
        at = r.base + r.size.max(0x1000);
    }
    None
}

// ---- changing memory ----
fn write(at: usize, bytes: &[u8]) -> bool {
    let mut done = 0;
    // SAFETY: Windows checks the address; the mod has checked what is there.
    unsafe { WriteProcessMemory(GetCurrentProcess(), at as _, bytes.as_ptr().cast(), bytes.len(), &mut done) != 0 && done == bytes.len() }
}

/// Also where it is read-only.
fn write_protected(at: usize, bytes: &[u8]) -> bool {
    let mut old = 0;
    unsafe {
        if VirtualProtect(at as _, bytes.len(), READ_WRITE, &mut old) == 0 {
            return false;
        }
        let ok = write(at, bytes);
        VirtualProtect(at as _, bytes.len(), old, &mut old);
        ok
    }
}

/// Replaces code that may be running: the first 8 bytes, with the jump in them, all at once.
fn write_code(at: usize, bytes: &[u8]) -> bool {
    let Some((head, tail)) = bytes.split_first_chunk::<8>() else { return false };
    let mut old = 0;
    unsafe {
        if VirtualProtect(at as _, bytes.len(), RUN_READ_WRITE, &mut old) == 0 {
            return false;
        }
        // also where the address is not a multiple of 8
        std::arch::asm!("xchg [{at}], {new}", at = in(reg) at, new = inout(reg) u64::from_le_bytes(*head) => _);
        std::ptr::copy_nonoverlapping(tail.as_ptr(), (at + 8) as *mut u8, tail.len());
        VirtualProtect(at as _, bytes.len(), old, &mut old);
        FlushInstructionCache(GetCurrentProcess(), at as _, bytes.len());
    }
    true
}

/// New code within reach of a 32-bit jump, below the game.
fn code_near(near: usize, code: &[u8]) -> Option<usize> {
    let start = near & !0xffff;
    for k in 1..16_000 {
        let at = start.checked_sub(k * 0x1_0000)?;
        unsafe {
            let p = VirtualAlloc(at as _, code.len(), COMMIT | RESERVE, READ_WRITE);
            if p.is_null() {
                continue;
            }
            std::ptr::copy_nonoverlapping(code.as_ptr(), p.cast(), code.len());
            let mut old = 0;
            if VirtualProtect(p, code.len(), RUN_READ, &mut old) == 0 {
                return None;
            }
            FlushInstructionCache(GetCurrentProcess(), p, code.len());
            return Some(p as usize);
        }
    }
    None
}

pub mod detours {
    use super::*;

    pub const HOOK_OK: u32 = 0;
    /// The function does not start as expected: another mod, or another build.
    pub const HOOK_DIFFERS: u32 = 1;
    pub const HOOK_NO_MEMORY: u32 = 2;
    pub const HOOK_FAILED: u32 = 3;

    #[repr(C)]
    pub struct DetourDesc {
        pub size: u32,
        pub flags: u32,
        pub target: usize,
        pub expected: *const u8,
        pub expected_len: usize,
        pub detour: usize,
        pub out_original: *mut usize,
    }

    #[derive(Clone, Copy)]
    pub struct Detours {
        pub ctx: *mut c_void,
        pub install: unsafe fn(*mut c_void, *const DetourDesc, *mut u64) -> u32,
    }

    /// `expected` has to be whole instructions, at least 8 bytes, that do not depend on where they are.
    pub(super) unsafe fn install(_: *mut c_void, desc: *const DetourDesc, handle: *mut u64) -> u32 {
        let d = unsafe { &*desc };
        let expected = unsafe { std::slice::from_raw_parts(d.expected, d.expected_len) };
        let mut now = vec![0; expected.len()];
        if expected.len() < 8 || !read(d.target, &mut now) || now != expected {
            return HOOK_DIFFERS;
        }
        // to the mod: mov rax, detour; jmp rax      16 bytes on, the original: its moved start, then back into it
        let mut code = vec![0x48, 0xb8];
        code.extend((d.detour as u64).to_le_bytes());
        code.extend([0xff, 0xe0, 0xcc, 0xcc, 0xcc, 0xcc]);
        code.extend(expected);
        code.extend([0xff, 0x25, 0, 0, 0, 0]);
        code.extend(((d.target + expected.len()) as u64).to_le_bytes());
        let Some(at) = code_near(d.target, &code) else { return HOOK_NO_MEMORY };
        let Ok(far) = i32::try_from(at as i64 - (d.target as i64 + 5)) else { return HOOK_NO_MEMORY };
        let mut jump = [0x90; 8];
        jump[0] = 0xe9;
        jump[1..5].copy_from_slice(&far.to_le_bytes());
        unsafe {
            (*d.out_original.cast::<AtomicUsize>()).store(at + 16, Ordering::SeqCst);
            *handle = at as u64;
        }
        if write_code(d.target, &jump) { HOOK_OK } else { HOOK_FAILED }
    }
}

// ---- the interface ----
#[derive(Clone, Copy, PartialEq)]
pub enum LogLevel {
    Info,
    Error,
}

pub struct RawApi {
    pub detours: detours::Detours,
}

// SAFETY: the context is always null.
unsafe impl Send for RawApi {}
unsafe impl Sync for RawApi {}

pub struct Host {
    base: usize,
    raw: RawApi,
}

pub struct Memory;
pub struct MemoryExt;
pub struct Hooks(usize);

impl Host {
    pub fn raw(&self) -> &RawApi {
        &self.raw
    }
    pub fn title_base(&self) -> usize {
        self.base
    }
    /// The build was told by its id, see `is_game`.
    pub fn title_timestamp(&self) -> u32 {
        TIMESTAMP
    }
    pub fn log(&self, level: LogLevel, text: &str) {
        write_log(level, text);
    }
    pub fn memory(&self) -> Memory {
        Memory
    }
    pub fn memory_ext(&self) -> MemoryExt {
        MemoryExt
    }
    pub fn hooks(&self) -> Hooks {
        Hooks(self.base)
    }
}

impl Memory {
    pub fn read(&self, at: usize, out: &mut [u8]) -> bool {
        read(at, out)
    }
    /// # Safety
    /// The bytes have to make sense to whoever reads them.
    pub unsafe fn write(&self, at: usize, bytes: &[u8]) -> bool {
        write(at, bytes)
    }
    /// Unlike in PengVIn, a fault in there is not caught.
    /// # Safety
    /// `at` is a function that takes these values (at most four).
    pub unsafe fn call_win64(&self, at: usize, args: &[u64]) -> Result<u64, u32> {
        if args.len() > 4 {
            return Err(0);
        }
        let mut a = [0; 4];
        a[..args.len()].copy_from_slice(args);
        // SAFETY: up to four values go in registers, so ones it does not take do no harm.
        Ok(unsafe { std::mem::transmute::<usize, extern "win64" fn(u64, u64, u64, u64) -> u64>(at)(a[0], a[1], a[2], a[3]) })
    }
}

impl MemoryExt {
    /// # Safety
    /// As `Memory::write`.
    pub unsafe fn patch_live(&self, at: usize, expected: Option<&[u8]>, bytes: &[u8]) -> bool {
        if let Some(e) = expected {
            let mut now = vec![0; e.len()];
            if !read(at, &mut now) || now != e {
                return false;
            }
        }
        write_protected(at, bytes)
    }
}

impl Hooks {
    /// # Safety
    /// `code` has to be code.
    pub unsafe fn alloc_near_stub(&self, code: &[u8]) -> Option<usize> {
        code_near(self.0, code)
    }
    /// Done right away here, not at the game's start: the game is running already.
    /// # Safety
    /// The new bytes have to be code that fits there.
    pub unsafe fn stage_patch(&self, at: usize, expected: &[u8], bytes: &[u8]) -> bool {
        let mut now = vec![0; expected.len()];
        expected.len() == bytes.len() && read(at, &mut now) && now == expected && write_code(at, bytes)
    }
}

pub trait NativeMod: Sized + Send + Sync + 'static {
    fn init(host: Host) -> Result<Self, String>;
}

// ---- the log and the start ----
static LOG: OnceLock<PathBuf> = OnceLock::new();

fn write_log(level: LogLevel, text: &str) {
    let Some(path) = LOG.get() else { return };
    if std::fs::metadata(path).is_ok_and(|m| m.len() > 8 * 1024 * 1024) {
        let _ = std::fs::remove_file(path);
    }
    if let Ok(mut f) = std::fs::OpenOptions::new().create(true).append(true).open(path) {
        let secs = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0.0, |d| d.as_secs_f64());
        let _ = writeln!(f, "[{secs:.3}] [{}] {text}", if level == LogLevel::Error { "ERROR" } else { "INFO" });
    }
}

fn wait_for_game() -> Option<usize> {
    let started = Instant::now();
    let mut found = None;
    while started.elapsed() < Duration::from_secs(300) {
        found = found.or_else(find_game);
        if let Some(base) = found {
            if LOADED.iter().all(|&(at, bytes)| array(base + at) == Some(bytes)) {
                return Some(base);
            }
            std::thread::sleep(Duration::from_millis(100));
        } else {
            std::thread::sleep(Duration::from_secs(1));
        }
    }
    write_log(LogLevel::Error, if found.is_some() { "the game is here, but its code looks different: another mod, or another build; staying off" } else { "game build 1.0.2.1 not found in this process after 5 minutes; staying off" });
    None
}

/// Called from DllMain, so everything else happens on a thread of its own.
pub fn start<M: NativeMod>(module: *mut c_void) {
    let mut name = [0u16; 1024];
    let n = unsafe { GetModuleFileNameW(module, name.as_mut_ptr(), name.len() as u32) } as usize;
    let _ = LOG.set(PathBuf::from(String::from_utf16_lossy(&name[..n])).with_file_name("replay.log"));
    std::thread::spawn(|| {
        write_log(LogLevel::Info, "mission replay loaded: waiting for the game");
        let Some(base) = wait_for_game() else { return };
        write_log(LogLevel::Info, &format!("game found at {base:#x}"));
        let detours = detours::Detours { ctx: std::ptr::null_mut(), install: detours::install };
        match M::init(Host { base, raw: RawApi { detours } }) {
            // it stays until the game closes
            Ok(m) => std::mem::forget(m),
            Err(e) => write_log(LogLevel::Error, &e),
        }
    });
}

#[macro_export]
macro_rules! declare_mod {
    ($kind:ty) => {
        #[unsafe(no_mangle)]
        #[allow(non_snake_case)]
        extern "system" fn DllMain(module: *mut ::core::ffi::c_void, reason: u32, _: *mut ::core::ffi::c_void) -> i32 {
            if reason == 1 {
                $crate::start::<$kind>(module);
            }
            1
        }
    };
}
