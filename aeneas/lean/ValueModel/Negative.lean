import ValueModel.Laws

/-!
# Negative feedback never raises the weighted score

`compute_weighted_score` is the per-post sum of 30 weighted predictions. Five
are negative feedback: not interested, block, mute, report, and not dwelled.
`compute_weighted_score_anti` proves, on the extracted code, that raising any
of them never raises the sum, as long as their five weights are `≤ 0` (the
defaults in `home-mixer/params/param.rs` are −55.72, −31.2, −58.8, −234 and
−0.02).

The helpers first restate what each generated function returns as a plain
value, so the proof works on the formula rather than on monadic code.
-/

open Aeneas Aeneas.Std Result

namespace value_model

variable {R : Type} {I : Real R}

/-! ## Pure forms of the helpers `weighted_terms` calls -/

theorem ite_ok {α : Type} (b : Prop) [Decidable b] (x y : α) :
    (if b then ok x else ok y : Result α) = ok (if b then x else y) := by
  split <;> rfl

theorem ite_ok_bool {α : Type} (b : Bool) (x y : α) :
    (if b = true then ok x else ok y : Result α) = ok (if b = true then x else y) := by
  cases b <;> rfl

theorem index_make {α : Type} {n : Usize} (l : List α) (hl : l.length = n.val) (i : Usize) :
    Array.index_usize (Array.make n l hl) i =
      match l[i.val]? with | none => fail .arrayOutOfBounds | some x => ok x := by
  cases h : l[i.val]? <;> simp [Array.index_usize, Array.getElem?_Usize_eq, h]

section
variable (L : Laws I)

theorem apply_eq (s : Option R) (w : R) :
    apply I s w = ok (L.mul (s.getD L.zero) w) := by
  cases s <;> simp [apply, L.zero_eq, L.mul_eq, lift, core.option.Option.unwrap_or]

theorem product_eq (p q : Option R) :
    product I p q = ok (match p, q with | some a, some b => some (L.mul a b) | _, _ => none) := by
  cases p <;> cases q <;>
    simp [product, L.mul_eq, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem eligible_eq (c : CandidateScoringInputs R) :
    CandidateScoringInputs.bidirectional_boost_eligible I c =
      ok (!c.is_reply && !c.is_retweet && c.is_mutual_follow_author) := by
  unfold CandidateScoringInputs.bidirectional_boost_eligible
  cases c.is_reply <;> cases c.is_retweet <;> simp

theorem reply_weight_eq (w : ValueModelWeights R) (c : CandidateScoringInputs R) :
    ValueModelWeights.reply_weight_for I w c = ok
      (if (!L.eqb w.bidirectional_follow_reply_weight_boost L.zero) = true ∧
          (!c.is_reply && !c.is_retweet && c.is_mutual_follow_author) = true
       then L.add w.reply w.bidirectional_follow_reply_weight_boost else w.reply) := by
  simp only [ValueModelWeights.reply_weight_for, L.zero_eq, L.ne_eq, eligible_eq, L.add_eq, bind_ok]
  split_ifs <;> simp_all

theorem dwell_weight_eq (w : ValueModelWeights R) (c : CandidateScoringInputs R) :
    ValueModelWeights.dwell_weight_for I w c = ok
      (if (!L.eqb w.bidirectional_follow_dwell_weight_boost L.zero) = true ∧
          (!c.is_reply && !c.is_retweet && c.is_mutual_follow_author) = true
       then L.add w.dwell w.bidirectional_follow_dwell_weight_boost else w.dwell) := by
  simp only [ValueModelWeights.dwell_weight_for, L.zero_eq, L.ne_eq, eligible_eq, L.add_eq, bind_ok]
  split_ifs <;> simp_all

theorem completion_filter_eq (o : Option R) (c : CandidateScoringInputs R)
    (w : ValueModelWeights R) :
    core.option.Option.filter
        (weighted_terms.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RBool I) o (c, w) =
      ok (o.filter fun x => L.isFinite x &&
        c.min_video_duration_ms.any (fun d => decide (d > w.completion_min_video_duration_ms))) := by
  cases o with
  | none => rfl
  | some x =>
    simp only [core.option.Option.filter,
      weighted_terms.closure.Insts.CoreOpsFunctionFnOnceTupleShared4RBool.call_once, L.is_finite_eq,
      bind_ok, Option.filter]
    show (do let b ← (if L.isFinite x = true then core.option.Option.is_some_and (weighted_terms.closure.closure.Insts.CoreOpsFunctionFnOnceTupleI32Bool I) c.min_video_duration_ms w else ok false); ok (if b = true then some x else none)) = _
    by_cases hf : L.isFinite x = true <;>
    rcases hm : c.min_video_duration_ms with _ | d <;>
      simp [hf, core.option.Option.is_some_and,
        weighted_terms.closure.closure.Insts.CoreOpsFunctionFnOnceTupleI32Bool.call_once]

theorem completion_map_or_eq (o : Option R) :
    core.option.Option.map_or (weighted_terms.closure_1.Insts.CoreOpsFunctionFnOnceTupleRR I) o
        L.zero () = ok (match o with | none => L.zero | some x => L.clamp x L.zero L.one) := by
  cases o <;> simp [core.option.Option.map_or,
    weighted_terms.closure_1.Insts.CoreOpsFunctionFnOnceTupleRR.call_once, L.zero_eq, L.one_eq,
    L.clamp_eq _ L.zero_le_one]

theorem in_network_eq (o : Option Bool) :
    core.option.Option.Insts.CoreCmpPartialEqOption.eq core.cmp.PartialEqBool o (some true) =
      ok (o == some true) := by
  rcases o with _ | _ | _ <;> rfl

end

/-- `c` with the five negative-feedback predictions replaced. -/
def withNegative (c : CandidateScoringInputs R) (ni ba ma rp nd : Option R) :
    CandidateScoringInputs R :=
  { c with phoenix_scores := { c.phoenix_scores with
      not_interested_score := ni, block_author_score := ba, mute_author_score := ma,
      report_score := rp, not_dwelled_score := nd } }

/-- Raising any negative-feedback prediction (a missing one counts as `0`)
never raises the weighted score, when the five negative weights are `≤ 0`. -/
theorem compute_weighted_score_anti (L : Laws I) (w : ValueModelWeights R)
    (c : CandidateScoringInputs R) {ni ba ma rp nd : Option R}
    (hni : L.le (c.phoenix_scores.not_interested_score.getD L.zero) (ni.getD L.zero))
    (hba : L.le (c.phoenix_scores.block_author_score.getD L.zero) (ba.getD L.zero))
    (hma : L.le (c.phoenix_scores.mute_author_score.getD L.zero) (ma.getD L.zero))
    (hrp : L.le (c.phoenix_scores.report_score.getD L.zero) (rp.getD L.zero))
    (hnd : L.le (c.phoenix_scores.not_dwelled_score.getD L.zero) (nd.getD L.zero))
    (wni : L.le w.not_interested L.zero) (wba : L.le w.block_author L.zero)
    (wma : L.le w.mute_author L.zero) (wrp : L.le w.report L.zero)
    (wnd : L.le w.not_dwelled L.zero) :
    MonoOk L (compute_weighted_score I w (withNegative c ni ba ma rp nd))
      (compute_weighted_score I w c) := by
  obtain ⟨ps, aid, inn, isr, isrt, mf, vqv, qvqv, mvd, cs, wsc, aeb, uvc⟩ := c
  cases vqv <;> cases qvqv <;>
  simp only [compute_weighted_score, weighted_terms, withNegative, apply_eq L, product_eq L,
    reply_weight_eq L, dwell_weight_eq L, completion_filter_eq L, completion_map_or_eq L,
    in_network_eq, ite_ok_bool, L.zero_eq, L.one_eq, L.add_eq, L.mul_eq, L.neg_eq, bind_ok,
    index_make, ↓reduceIte, Bool.false_eq_true, uncurry_apply_pair]
  all_goals simp only [UScalar.ofNatCore_val_eq, List.length_cons, List.length_nil, zero_add,
    Nat.reduceAdd, Nat.reduceLT, getElem?_pos, List.getElem_cons_succ, List.getElem_cons_zero,
    bind_ok, uncurry_apply_pair]
  all_goals refine ⟨_, _, rfl, rfl, ?_⟩
  all_goals
    repeat' (first | exact L.le_refl _ | apply L.add_mono)
  all_goals first
    | exact L.mul_anti_nonpos wni hni | exact L.mul_anti_nonpos wba hba
    | exact L.mul_anti_nonpos wma hma | exact L.mul_anti_nonpos wrp hrp
    | exact L.mul_anti_nonpos wnd hnd

end value_model
