import ValueModel.Funs

/-!
# More reports, higher score: the top-200 label window

`score_fresh_request` (extracted from `aeneas/value_model`, which models
home-mixer's VMRanker and vm-ranker on a fresh request) fetches engagement-bait
labels only for the 200 posts with the highest local score. This file runs it
on a 301-post feed with vm-ranker's default weights, at `R = Float` (IEEE-754
binary64, like Rust's `f64`). One post is labeled PROMOTES_REPLIES. Raising its
report prediction from 1.0% to 1.2% lowers its local score below the 200th,
so its label is never fetched and its reply prediction counts: its final score
goes from 0.00089 to 1.693, and its rank from 301st to 201st.

The theorem is checked by `native_decide`, which runs the compiled extracted
code and so trusts Lean's compiler and C's `double` arithmetic. The exact bits
match what `tests/differential.rs` (`more_reports_escape_the_label_window`)
prints for X's unmodified code.
-/

open Aeneas Aeneas.Std Result

namespace value_model

/-- `f64::total_cmp`'s order as a key: flip every bit of a negative number,
only the sign bit of a non-negative one, and compare as unsigned. -/
def totalKey (x : Float) : UInt64 :=
  let b := x.toBits
  if b >>> 63 == 1 then ~~~b else b ^^^ 0x8000000000000000

def floatPartialCmp (a b : Float) : Option Ordering :=
  if a < b then some .lt else if a == b then some .eq else if b < a then some .gt else none

/-- `f64::max`: the other operand when one is NaN. -/
def floatMax (a b : Float) : Float :=
  if a.isNaN then b else if b.isNaN then a else if a < b then b else a

/-- `f64::clamp`, which panics on a NaN bound or `min > max`. -/
def floatClamp (x lo hi : Float) : Result Float :=
  if lo.isNaN || hi.isNaN || hi < lo then fail .panic
  else ok (if x < lo then lo else if hi < x then hi else x)

/-- The `Real` instance at `Float`: `impl Real for f64` in `aeneas/value_model`. -/
def FloatReal : Real Float where
  coremarkerCopyInst := BuiltinCopy Float
  corecmpPartialEqInst := { eq := fun a b => ok (a == b) }
  corecmpPartialOrdInst :=
    { partialEqInst := { eq := fun a b => ok (a == b) },
      partial_cmp := fun a b => ok (floatPartialCmp a b) }
  coreopsarithAddInst := { add := fun a b => ok (a + b) }
  coreopsarithSubInst := { sub := fun a b => ok (a - b) }
  coreopsarithMulInst := { mul := fun a b => ok (a * b) }
  coreopsarithDivInst := { div := fun a b => ok (a / b) }
  coreopsarithNegInst := { neg := fun a => ok (-a) }
  zero := ok 0.0
  one := ok 1.0
  negative_scores_offset := ok 0.001
  min_not_dwelled_power_offset := ok 1e-2
  min_skip_base := ok 1e-6
  max := fun a b => ok (floatMax a b)
  clamp := floatClamp
  is_finite := fun a => ok a.isFinite
  powf := fun a b => ok (a.pow b)
  from_u32 := fun k => ok (Float.ofNat k.val)
  total_lt := fun a b => ok (decide (totalKey a < totalKey b))

/-- vm-ranker's default weights (`vm-ranker/params.rs`; the head weights have
the same defaults in `home-mixer/params/param.rs`), as in `default_weights` in
`tests/differential.rs`. -/
def defaultWeights : ValueModelWeights Float where
  favorite := 0.708
  reply := 5.0
  retweet := 1.0
  photo_expand := 0.05
  video_open := 0.0
  click := 0.274
  open_link := 0.2
  profile_click := 0.0
  vqv := 0.0
  share := 2.118
  share_via_dm := 5.0
  share_via_copy_link := 20.0
  dwell := 0.05
  quote := 5.0
  quoted_click := 0.05
  quoted_vqv := 0.0
  follow_author := 4.0
  post_unexplored := 0.015
  post_unexplored_include_out_of_network := false
  post_video := 0.0
  grok_analyze := 0.0
  completion := 0.0
  completion_min_video_duration_ms := 30000#i32
  not_interested := -55.72
  block_author := -31.2
  mute_author := -58.8
  report := -234.0
  not_dwelled := -0.02
  cont_dwell_time := 0.0075
  cont_click_dwell_time := 0.385
  video_continuation := 0.0
  user_video_continuation := 0.0
  profile_visit_secs := 0.0
  min_video_duration_ms := 10000#i32
  enable_quoted_vqv_duration_check := false
  bidirectional_follow_reply_weight_boost := 15.0
  bidirectional_follow_dwell_weight_boost := 0.0
  enable_author_diversity := true
  author_diversity_decay := 0.5
  author_diversity_floor := 0.25
  oon_rescore_in_network_replies_retweets := true
  multiplier_pre_offset := false
  multiplicative := false
  not_dwelled_power_exponent := 0.0
  not_dwelled_power_offset := 0.0
  engage_bias := 0.0

def defaultContext : QueryScoringContext Float where
  effective_oon_weight := 0.75
  oon_factors := none
  in_network_factors := none

def noScores : PhoenixScores Float where
  favorite_score := none
  reply_score := none
  retweet_score := none
  photo_expand_score := none
  video_open_score := none
  click_score := none
  open_link_score := none
  profile_click_score := none
  vqv_score := none
  share_score := none
  share_via_dm_score := none
  share_via_copy_link_score := none
  dwell_score := none
  quote_score := none
  quoted_click_score := none
  quoted_vqv_score := none
  follow_author_score := none
  not_interested_score := none
  block_author_score := none
  mute_author_score := none
  report_score := none
  not_dwelled_score := none
  post_unexplored_score := none
  post_video_score := none
  grok_analyze_score := none
  completion_score := none
  dwell_time := none
  click_dwell_time := none
  home_video_continuation_secs := none
  home_profile_visit_secs := none

/-- An in-network post by `author` with only a reply and a report prediction. -/
def post (author : Nat) (reply : Float) (report : Option Float) : CandidateScoringInputs Float where
  phoenix_scores := { noScores with reply_score := some reply, report_score := report }
  author_id := ⟨BitVec.ofNat 64 author⟩
  in_network := some true
  is_reply := false
  is_retweet := false
  is_mutual_follow_author := false
  vqv_eligible := false
  quoted_vqv_eligible := false
  min_video_duration_ms := none
  cold_start_lift_to_rank := none
  weighted_score := none
  author_exploration_bonus := 0.0
  user_video_continuation_secs := none

/-- 199 strong posts, a pivot, the bait post (index 200), 100 weak posts. -/
def feed (report : Float) : List (CandidateScoringInputs Float) :=
  (List.range 199).map (post · 0.8 none) ++ [post 199 0.4 none, post 200 0.9 (some report)] ++
    (List.range 100).map (fun a => post (201 + a) 0.2 none)

def noLabel : EngagementIneligible := ⟨false, false, false⟩

/-- Only the bait post is labeled, PROMOTES_REPLIES. -/
def labels : List EngagementIneligible :=
  List.replicate 200 noLabel ++ [⟨true, false, false⟩] ++ List.replicate 100 noLabel

def toSlice {α : Type} (l : List α) : Slice α :=
  if h : l.length ≤ Usize.max then Slice.from l h else Slice.from [] (by simp)

/-- The bait post's final score and rank (1 + the number of posts scored
strictly higher), with the window at its default size, 200. -/
def baitOutcome (report : Float) : Option (Float × Nat) :=
  match score_fresh_request FloatReal defaultWeights defaultContext (toSlice (feed report))
      (toSlice labels) 200#usize |>.match with
  | .ok (vs, _) => vs.scores.val[200]?.map fun s =>
      (s, 1 + (vs.scores.val.filter (fun t => s < t)).length)
  | _ => none

theorem more_reports_escape_the_label_window :
    ((baitOutcome 0.010).map fun (s, r) => (s.toBits, r)) = some (0x3f4d38adc3ec77e0, 301) ∧
    ((baitOutcome 0.012).map fun (s, r) => (s.toBits, r)) = some (0x3ffb16872b020c48, 201) := by
  native_decide

end value_model
