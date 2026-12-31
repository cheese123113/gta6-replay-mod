# Mission Replay for GTA 6

Brings back the Replay button the released game left out: **Progress > Story Recap**, on every finished mission.

- Works for missions the game keeps in several versions too, such as Checking Out.
- Both characters keep the clothes they had on, and empty guns get ammo.
- The game does not save over your story during a replay.
- When a replay ends or is quit, your newest save is loaded.

## Versions

Both are version 18.2.0 and share one source, `pengvin/src/lib.rs`.

| Folder | For |
| --- | --- |
| `pengvin/` | PengVIn on Linux |
| `windows/` | Windows ports that load `.dll` mods, such as Suspect. `windows/host` finds the game and does the hooking |
| `older-builds/` | Earlier Windows versions, up to 17 |

Known gaps in 18.2.0:

- The Windows version has only been built, never run or tested.
- Replaying Checking Out and the quicker return after quitting have not been tried in the game yet.
- After quitting, the world from before the mission shows for a moment until your save loads.

## Install

Close the game and back up your saves first.

- **PengVIn:** unpack the PengVIn zip into `~/.local/share/PengVIn/mods/`, then switch the mod on in PengVIn.
- **Suspect:** drop the Windows zip or `replay.dll` on the launcher's Mods page. Remove an older `replay.dll` first. It writes `replay.log` beside itself.

## Build (PengVIn)

Needs the `pengvin-mod` crate (MIT) from PengVIn's own source, `crates/pengvin-mod`, in a folder beside this repository.

    cd pengvin
    cargo build --release

Tests read the game's program and two of its scripts, which are not part of this repository:

    GAME_EXE=<game program> SCRIPTS=<folder with the raw scripts> cargo test --release -- --test-threads=1

## Build (Windows)

    cd windows
    cargo build --release --target x86_64-pc-windows-gnu

From Linux, `cargo zigbuild` with the same arguments does it without a Windows toolchain.

GPL-3.0-or-later.
