#!/bin/sh
# Regenerate aeneas/lean/VfEngine/VfEngine.lean from aeneas/engine with
# Charon and Aeneas (nightly-2026.12.08-0a8562f; Rust nightly-2026-11-25).
# Set AENEAS_BIN to the directory holding the `charon` and `aeneas` binaries.
set -eu
: "${AENEAS_BIN:=$HOME/tools/aeneas/release}"
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root/aeneas/engine"
PATH="$HOME/.cargo/bin:$PATH" "$AENEAS_BIN/charon" cargo --preset=aeneas
"$AENEAS_BIN/aeneas" -backend lean vf_engine.llbc -dest ../lean/VfEngine
rm -f vf_engine.llbc
