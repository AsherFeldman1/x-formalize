#!/bin/sh
# Regenerate the Aeneas extractions with Charon and Aeneas
# (nightly-2026.12.08-0a8562f; Rust nightly-2026-11-25):
#   aeneas/engine  -> aeneas/lean/VfEngine/VfEngine.lean
#   aeneas/scoring -> aeneas/lean/ValueModel/{Types,Funs}.lean
#   aeneas/guard   -> aeneas/lean/Guard/{Types,Funs}.lean
#   aeneas/mute    -> aeneas/lean/Mute/{Types,Funs}.lean
# ValueModel/FunsExternal.lean and Guard/FunsExternal.lean are written by hand
# (from the template Aeneas emits) and are not overwritten.
# Set AENEAS_BIN to the directory holding the `charon` and `aeneas` binaries.
set -eu
: "${AENEAS_BIN:=$HOME/tools/aeneas/release}"
root=$(cd "$(dirname "$0")/.." && pwd)

cd "$root/aeneas/engine"
PATH="$HOME/.cargo/bin:$PATH" "$AENEAS_BIN/charon" cargo --preset=aeneas
"$AENEAS_BIN/aeneas" -backend lean vf_engine.llbc -dest ../lean/VfEngine
rm -f vf_engine.llbc

cd "$root/aeneas/scoring"
PATH="$HOME/.cargo/bin:$PATH" "$AENEAS_BIN/charon" cargo --preset=aeneas
"$AENEAS_BIN/aeneas" -backend lean -split-files value_model.llbc -dest ../lean/ValueModel
rm -f value_model.llbc ../lean/ValueModel/FunsExternal_Template.lean

cd "$root/aeneas/guard"
PATH="$HOME/.cargo/bin:$PATH" "$AENEAS_BIN/charon" cargo --preset=aeneas
"$AENEAS_BIN/aeneas" -backend lean -split-files guard.llbc -dest ../lean/Guard
rm -f guard.llbc ../lean/Guard/FunsExternal_Template.lean

cd "$root/aeneas/mute"
PATH="$HOME/.cargo/bin:$PATH" "$AENEAS_BIN/charon" cargo --preset=aeneas
"$AENEAS_BIN/aeneas" -backend lean -split-files mute.llbc -dest ../lean/Mute
rm -f mute.llbc
