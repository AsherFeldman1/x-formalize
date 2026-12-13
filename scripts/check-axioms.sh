#!/bin/sh
# Print the axioms each headline theorem depends on, and fail unless every one
# uses only Lean's standard axioms (propext, Classical.choice, Quot.sound) or a
# subset of them. A `sorry` shows up as the axiom `sorryAx`.
#   scripts/check-axioms.sh          # the main project
#   scripts/check-axioms.sh aeneas   # the Aeneas refinements (needs Mathlib)
set -eu
root=$(cd "$(dirname "$0")/.." && pwd)
if [ "${1:-}" = aeneas ]; then
  dir="$root/aeneas/lean"
  imports="import VfEngine
import ValueModel
import Guard
import Mute"
  names="VfEngine.step_refines VfEngine.fold_loop_spec VfEngine.finish_refines
    VfEngine.fold_post_evaluates VfEngine.extracted_stricter
    value_model.offset_score_mono value_model.compute_weighted_score_anti
    value_model.compute_value_scores_spec value_model.valueScores_getD value_model.oonFactor_eq
    value_model.keeps_floor value_model.never_passes_first value_model.cold_start_bounded
    value_model.score_fresh_request_spec value_model.score_fresh_request_escape
    value_model.score_fresh_request_escape_final value_model.escaped_rank value_model.fuse_heads_total
    guard.compile_cond_spec guard.compile_guard_spec guard.compiled_guard_sound
    guard.compiled_guard_exact
    mute.for_you_keeps_eq mute.following_keeps_eq mute.following_drops_more
    mute.for_you_reads_own_text mute.quote_leaks_into_for_you mute.reply_leaks_into_for_you
    mute.quote_leak_example mute.for_you_hides_own_muted mute.following_hides_muted
    mute.for_you_breaks_hides_muted mute.for_you_breaks_hides_muted_example"
else
  dir="$root"
  imports="import XFormalize"
  names="XFormalize.Visibility.timelineHomeRecommendations_stricter
    XFormalize.Visibility.recommendationsStricter
    XFormalize.HomeMixer.failed_lookup_survives XFormalize.HomeMixer.outage_keeps_everything
    XFormalize.HomeMixer.unanswered_post_removed XFormalize.HomeMixer.vf_decides_when_answered
    XFormalize.HomeMixer.outage_breaks_vf_decides XFormalize.HomeMixer.outage_breaks_vf_decides_example
    XFormalize.Isolation.candidate_isolation
    XFormalize.Isolation.candidateSet_breaks_isolation
    XFormalize.Isolation.fa3_isolation XFormalize.Isolation.v2_isolation
    XFormalize.Visibility.Guard.compile_sound XFormalize.Visibility.Guard.compile_exact
    XFormalize.Visibility.Guard.rule_sound XFormalize.Visibility.Guard.rule_exact"
fi
file="$dir/.lake/CheckAxioms.lean"
mkdir -p "$dir/.lake"
{ echo "$imports"; for n in $names; do echo "#print axioms $n"; done; } > "$file"
out=$(cd "$dir" && lake env lean "$file")
echo "$out"
expected=$(echo "$names" | wc -w | tr -d " ")
ok=$(echo "$out" | awk '
  /does not depend on any axioms/ { n++; next }
  /depends on axioms: \[/ {
    s = $0; sub(/.*\[/, "", s); sub(/\].*/, "", s)
    k = split(s, a, ", "); good = 1
    for (i = 1; i <= k; i++)
      if (a[i] != "propext" && a[i] != "Classical.choice" && a[i] != "Quot.sound") good = 0
    n += good
  }
  END { print n + 0 }')
if [ "$ok" -ne "$expected" ]; then
  echo "error: $ok of $expected theorems use only the standard axioms" >&2
  exit 1
fi
echo "all $expected theorems use only the standard axioms"
