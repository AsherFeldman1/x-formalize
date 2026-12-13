#!/bin/sh
# Regenerate the Aeneas extractions with Charon and Aeneas
# (nightly-2026.12.08-0a8562f; Rust nightly-2026-11-25). Each crate
# aeneas/<crate> becomes aeneas/lean/<Lib>. ValueModel/FunsExternal.lean and
# Guard/FunsExternal.lean are written by hand (from the template Aeneas emits)
# and are not overwritten.
# Set AENEAS_BIN to the directory holding the `charon` and `aeneas` binaries.
set -eu
: "${AENEAS_BIN:=$HOME/tools/aeneas/release}"
root=$(cd "$(dirname "$0")/.." && pwd)

extract() {
  crate=$1 lib=$2
  shift 2
  cd "$root/aeneas/$crate"
  PATH="$HOME/.cargo/bin:$PATH" "$AENEAS_BIN/charon" cargo --preset=aeneas
  "$AENEAS_BIN/aeneas" -backend lean "$@" "$crate.llbc" -dest "../lean/$lib"
  rm -f "$crate.llbc" "../lean/$lib/FunsExternal_Template.lean"
}

extract vf_engine VfEngine
extract value_model ValueModel -split-files
extract guard Guard -split-files
extract mute Mute -split-files
