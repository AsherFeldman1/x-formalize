import VfEngine.Fold

/-!
# The Aeneas extraction of `fold_post` refines the hand-written model

`fold_post_fast` is the extracted `PostPolicy::fold_post` under `NoTrace`:
the user rules, then the post rules unless the user rules reached a verdict,
then `finish`. This file proves it computes exactly the model's
`evaluateFast` on rule lists already in `gated` order.
-/

open Aeneas Aeneas.Std Result

namespace VfEngine

open XFormalize.Visibility

/-! ## `relied_on_by` -/

theorem get_eq (a : Array vf_engine.Hydrators 3#usize) (b : vf_engine.Bucket) :
    ∃ h, vf_engine.Defaults.get a b = ok h ∧ h.val = (absDefaults a).get (absBucket b) := by
  have hl := a.property
  match h : a.val, hl with
  | [x, y, z], _ =>
    cases b <;>
      simp [vf_engine.Defaults.get, read_discriminant, Array.index_usize, absDefaults, absBucket,
        Defaults.get, lift, h, vf_engine.Bucket.read_discriminant]

@[step]
theorem get_spec (a : vf_engine.Defaults) (b : vf_engine.Bucket) :
    vf_engine.Defaults.get a b ⦃ h => h.val = (absDefaults a).get (absBucket b) ⦄ := by
  obtain ⟨h, e, h'⟩ := get_eq a b
  rw [e]; simpa using h'

/-- `relied_on_by`'s loop after its first `n` buckets. -/
def keepPrefix (d : Defaults) (b : Bucket) (n : Nat) : Defaults where
  withholding := if 0 < n then d.withholding else 0
  media := if 1 < n ∧ Bucket.media.rank ≤ b.rank then d.media else 0
  engagement := if 2 < n ∧ Bucket.engagement.rank ≤ b.rank then d.engagement else 0

@[step]
theorem relied_loop0_spec (self : vf_engine.Defaults) (keep : vf_engine.Bucket)
    (retained : vf_engine.Defaults) (i : Usize) (hi : i.val ≤ 3)
    (hr : absDefaults retained = keepPrefix (absDefaults self) (absBucket keep) i.val) :
    vf_engine.Defaults.relied_on_by_loop0 self keep retained
      (Array.make 3#usize [.Withholding, .Media, .Engagement]) i ⦃ r =>
      absDefaults r = (absDefaults self).keep (absBucket keep) ⦄ := by
  unfold vf_engine.Defaults.relied_on_by_loop0
  apply loop.spec_decr_nat (fun (p : vf_engine.Defaults × Usize) => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ absDefaults p.1 = keepPrefix (absDefaults self) (absBucket keep) p.2.val)
  · rintro ⟨r, j⟩ ⟨hj, hinv⟩
    simp only at hj hinv
    unfold vf_engine.Defaults.relied_on_by_loop0.body
    step*
    · have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by scalar_tac
      rcases hj3 with h | h | h <;> simp only [h, Array.make] at bucket_post <;>
        subst bucket_post i1_post i2_post <;> cases keep <;>
        simp [read_discriminant, vf_engine.Bucket.read_discriminant] <;> step* <;>
        simp_all [keepPrefix, Defaults.admit, Defaults.get, absBucket, Bucket.rank]
    · have : j.val = 3 := by scalar_tac
      rw [hinv, this]
      simp [keepPrefix, Defaults.keep]
  · exact ⟨hi, hr⟩

@[step]
theorem relied_loop1_spec (self : vf_engine.Defaults) (keep : vf_engine.Bucket)
    (retained : vf_engine.Defaults) (i : Usize) (hi : i.val ≤ 3)
    (hr : absDefaults retained = keepPrefix (absDefaults self) (absBucket keep) i.val) :
    vf_engine.Defaults.relied_on_by_loop1 self keep retained
      (Array.make 3#usize [.Withholding, .Media, .Engagement]) i ⦃ r =>
      absDefaults r = (absDefaults self).keep (absBucket keep) ⦄ := by
  unfold vf_engine.Defaults.relied_on_by_loop1
  apply loop.spec_decr_nat (fun (p : vf_engine.Defaults × Usize) => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ absDefaults p.1 = keepPrefix (absDefaults self) (absBucket keep) p.2.val)
  · rintro ⟨r, j⟩ ⟨hj, hinv⟩
    simp only at hj hinv
    unfold vf_engine.Defaults.relied_on_by_loop1.body
    step*
    · have hj3 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by scalar_tac
      rcases hj3 with h | h | h <;> simp only [h, Array.make] at bucket_post <;>
        subst bucket_post i1_post i2_post <;> cases keep <;>
        simp [read_discriminant, vf_engine.Bucket.read_discriminant] <;> step* <;>
        simp_all [keepPrefix, Defaults.admit, Defaults.get, absBucket, Bucket.rank]
    · have : j.val = 3 := by scalar_tac
      rw [hinv, this]
      simp [keepPrefix, Defaults.keep]
  · exact ⟨hi, hr⟩

@[step]
theorem defaults_default_spec :
    vf_engine.Defaults.Insts.CoreDefaultDefault.default ⦃ d => absDefaults d = ⟨0, 0, 0⟩ ⦄ := by
  simp [vf_engine.Defaults.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
    vf_engine.Hydrators.Insts.CoreDefaultDefault.default, absDefaults, Array.repeat,
    core.default.DefaultU64.default]
  rfl

@[step]
theorem withholding_kind_spec (w : vf_engine.Withholding) :
    vf_engine.Withholding.kind w ⦃ k => absKind k = P.wKind w ⦄ := by
  cases w <;> simp [vf_engine.Withholding.kind, absKind]

@[step]
theorem notice_kind_spec (n : vf_engine.Notice) :
    vf_engine.Notice.kind n ⦃ k => absKind k = P.nKind n ⦄ := by
  cases n <;> simp [vf_engine.Notice.kind, absKind]

set_option linter.unusedTactic false in
@[step]
theorem relied_on_by_spec (d : vf_engine.Defaults) (v : vf_engine.Verdict) :
    vf_engine.Defaults.relied_on_by d v ⦃ d' =>
      absDefaults d' = (absDefaults d).reliedOnBy (absVerdict v) ⦄ := by
  unfold vf_engine.Defaults.relied_on_by
  rcases v with ⟨w, _, _⟩ | ⟨n, _, _⟩ | ⟨_, _, _⟩ <;> step*
  all_goals first
    | (simp [retained_post, keepPrefix]; done)
    | (rw [d'_post]; simp [Defaults.reliedOnBy, absVerdict, absDecided, keep_post, ak_post]; done)
    | (simp [Defaults.reliedOnBy, absVerdict]; done)

/-! ## `finish` -/

/-- `Hydrators::has_must_have` against the stand-in `MUST_HAVE`. The model
leaves `hasMustHave` abstract, so any mask will do. -/
def hasMustHave (h : Nat) : Bool := (h &&& vf_engine.MUST_HAVE.val) != 0

@[step]
theorem has_must_have_spec (h : vf_engine.Hydrators) :
    vf_engine.Hydrators.has_must_have h ⦃ b => b = hasMustHave h.val ⦄ := by
  unfold vf_engine.Hydrators.has_must_have vf_engine.Hydrators.must_have
    vf_engine.Hydrators.intersection vf_engine.Hydrators.is_empty
  step*
  have hx : (x = 0#u64) ↔ x.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  simp only [hasMustHave, hx, x_post, UScalar.val_and]
  by_cases hz : h.val &&& vf_engine.MUST_HAVE.val = 0 <;> simp [hz]

@[step]
theorem all_spec (d : vf_engine.Defaults) :
    vf_engine.Defaults.all d ⦃ h => h.val = (absDefaults d).all ⦄ := by
  have hl := d.property
  match h : d.val, hl with
  | [x, y, z], _ =>
    simp [vf_engine.Defaults.all, Array.index_usize, vf_engine.Hydrators.union, lift, h, absDefaults,
      Defaults.all, UScalar.val_or]

def absEvaluation : vf_engine.Evaluation → Evaluation P
  | .Complete v h => .complete (absVerdict v) h.val
  | .Partial v h => .incomplete (absVerdict v) h.val

attribute [local step] finish_refines

@[step]
theorem finish_top_spec (f : vf_engine.Folded) (failed : vf_engine.Hydrators) (o : vf_engine.NoTrace) :
    vf_engine.finish NT f failed o ⦃ r => ∀ ex,
      absEvaluation r.1 = finish hasMustHave failed.val
        ⟨absDecision f.decision, f.terminal.map absVerdict, ex⟩ ⦄ := by
  unfold vf_engine.finish
  rcases f with ⟨d, t⟩
  rcases t with _ | v <;>
    simp only [vf_engine.NoTrace.Insts.Vf_engineObserver.retained] <;> step* <;>
    simp_all [finish, absEvaluation, absDecision]

/-! ## `fold_post` -/

@[step]
theorem folded_default_spec :
    vf_engine.Folded.Insts.CoreDefaultDefault.default ⦃ f =>
      absDecision f.decision = {} ∧ f.terminal = none ∧ engLen (absDecision f.decision) = 0 ⦄ := by
  unfold vf_engine.Folded.Insts.CoreDefaultDefault.default
    vf_engine.Decision.Insts.CoreDefaultDefault.default
  step*
  simp [absDecision, engLen, x_post]

/-- `evaluateFast` on rule lists already in `gated` order. -/
def evaluateGated (applies : Nat → Bool) (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (user post : List (Row P Unit)) : Evaluation P :=
  let u := foldFast applies user {}
  let folded := if u.terminal.isSome then u else foldFast applies post u
  finish hasMustHave failed folded

theorem evaluateFast_eq (applies : Nat → Bool) (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (user post : List (Row P Unit)) :
    evaluateFast applies hasMustHave failed user post =
      evaluateGated applies hasMustHave failed (gated user) (gated post) := rfl

/-- **The extracted `fold_post` under `NoTrace` computes exactly the model's
evaluation** of its user and post rule lists, given a request with no
exposures recorded yet and fewer than `usize::MAX` rules in all. -/
theorem fold_post_fast_refines (user post : Slice Wired) (es : vf_engine.Experiments)
    (failed : vf_engine.Hydrators) (hempty : es.exposed.length = 0)
    (hlen : user.length + post.length ≤ Usize.max) :
    vf_engine.fold_post_fast user post es failed ⦃ r =>
      absEvaluation r.1 = evaluateGated (absApplies es.on.val) hasMustHave failed.val
        (user.val.map absRow) (post.val.map absRow) ⦄ := by
  unfold vf_engine.fold_post_fast vf_engine.fold_post
  step*
  obtain ⟨user1, es1, o1⟩ := x
  simp only [vf_engine.NoTrace.Insts.Vf_engineObserver.TOTAL, Bool.false_eq_true, ↓reduceIte]
  simp only at x_post x_post1 x_post2 x_post3
  have hU := x_post
  have hU1 := x_post1
  have hx0 : absState es x.decision x.terminal = {} := by
    have : es.exposed.val = [] := List.eq_nil_of_length_eq_zero hempty
    simp only [absState, absExposed, this, List.map_nil, ‹absDecision x.decision = {}›,
      ‹x.terminal = none›, Option.map_none]
  rw [hx0] at hU
  have hut : (foldFast (absApplies es.on.val) (user.val.map absRow) {}).terminal =
      user1.terminal.map absVerdict := by rw [← hU]; rfl
  step*
  by_cases ht : user1.terminal.isSome = true <;> simp only [ht, ↓reduceIte, Bool.false_eq_true] <;> step*
  · obtain ⟨ev, o2⟩ := x
    step*
    rw [x_post (absExposed es1)]
    show finish _ _ (absState es1 user1.decision user1.terminal) = _
    rw [hU]
    simp [evaluateGated, hut, ht]
  · have hP := x_post
    obtain ⟨folded, es2, o2⟩ := x
    simp only at hP
    step*
    obtain ⟨ev, o3⟩ := x
    step*
    rw [x_post (absExposed es2)]
    show finish _ _ (absState es2 folded.decision folded.terminal) = _
    rw [hP, hU1, hU]
    simp [evaluateGated, hut, ht]

/-- **End to end: the extracted `fold_post` computes the model's
`evaluateFast`**, the function `timelineHomeRecommendations_stricter` is about,
when its rule lists are the model's rows in `gated` order. The sort itself is
not extracted. -/
theorem fold_post_fast_evaluates (user post : Slice Wired) (es : vf_engine.Experiments)
    (failed : vf_engine.Hydrators) (userRows postRows : List (Row P Unit))
    (hu : user.val.map absRow = gated userRows) (hp : post.val.map absRow = gated postRows)
    (hempty : es.exposed.length = 0) (hlen : user.length + post.length ≤ Usize.max) :
    vf_engine.fold_post_fast user post es failed ⦃ r =>
      absEvaluation r.1 = evaluateFast (absApplies es.on.val) hasMustHave failed.val userRows postRows ⦄ := by
  rw [evaluateFast_eq, ← hu, ← hp]
  exact fold_post_fast_refines user post es failed hempty hlen

end VfEngine
