# Mission Replay for GTA 6

Brings back the Replay button the released game left out: **Progress > Story Recap**, on every finished mission.

- Works for missions the game keeps in several versions too, such as Checking Out.
- Both characters keep the clothes they had on, and empty guns get ammo.
- The game does not save over your story during a replay.
- When a replay ends or is quit, your newest save is loaded.

## Versions

| Folder | For | Version |
| --- | --- | --- |
| `pengvin/` | PengVIn on Linux | 18.2.0 |
| `src/` | Windows ports that load `.dll` mods | 17, without the fixes made since |

Known gaps in 18.2.0: replaying Checking Out and the quicker return after quitting have not been tried in the game yet. After quitting, the world from before the mission shows for a moment until your save loads.

## Install (PengVIn)

Close the game, back up your saves, and unpack the release zip into `~/.local/share/PengVIn/mods/`. Then switch the mod on in PengVIn.

## Build (PengVIn)

Needs the `pengvin-mod` crate (MIT) from PengVIn's own source, `crates/pengvin-mod`, in a folder beside this repository.

    cd pengvin
    cargo build --release

Tests read the game's program and two of its scripts, which are not part of this repository:

    GAME_EXE=<game program> SCRIPTS=<folder with the raw scripts> cargo test --release -- --test-threads=1

The PengVIn version is GPL-3.0-or-later.
