import VfEngine.Fold

/-!
# The Aeneas extraction of `fold_post` refines the hand-written model

`fold_post` is the extracted `PostPolicy::fold_post`: the user rules, then the
post rules unless the user rules reached a verdict, then `finish` over the
post context's failed hydrators. This file proves it computes exactly the
model's `evaluateFast` on rule lists already in `gated` order, given that
both policies' guards are sound in the request (`PolicyOk`).
-/

open Aeneas Aeneas.Std Result

namespace VfEngine

open XFormalize.Visibility

/-! ## `relied_on_by` -/

@[step]
theorem withholding_kind_spec (w : vf_engine.Withholding) :
    vf_engine.Withholding.kind w ⦃ k => absKind k = P.wKind w ⦄ := by
  cases w <;> simp [vf_engine.Withholding.kind, absKind]

@[step]
theorem notice_kind_spec (n : vf_engine.Notice) :
    vf_engine.Notice.kind n ⦃ k => absKind k = P.nKind n ⦄ := by
  cases n <;> simp [vf_engine.Notice.kind, absKind]

@[step]
theorem relied_on_by_spec (d : vf_engine.Defaults) (v : vf_engine.Verdict) :
    vf_engine.Defaults.relied_on_by d v ⦃ h =>
      h.val = (absDefaults d).reliedOnBy (absVerdict v) ⦄ := by
  unfold vf_engine.Defaults.relied_on_by
  rcases v with ⟨w, _, _⟩ | ⟨n, _, _⟩ | ⟨_, _, _⟩ <;> simp only
  · cases w <;> step* <;>
      simp_all [Defaults.reliedOnBy, Defaults.upTo, absVerdict, absDecided, absDefaults,
        ActionKind.bucket, absBucket]
  · cases n <;> step* <;>
      simp_all [Defaults.reliedOnBy, Defaults.upTo, absVerdict, absDecided, absDefaults,
        ActionKind.bucket, absBucket]
  · step*
    simp_all [Defaults.reliedOnBy, Defaults.upTo, absVerdict, absDefaults, Nat.or_assoc]

/-! ## `finish` -/

/-- `Hydrators::has_must_have` against the stand-in `MUST_HAVE`. The model
leaves `hasMustHave` abstract, so any mask will do. -/
def hasMustHave (h : Nat) : Bool := (h &&& vf_engine.MUST_HAVE.val) != 0

@[step]
theorem has_must_have_spec (h : vf_engine.Hydrators) :
    vf_engine.Hydrators.has_must_have h ⦃ b => b = hasMustHave h.val ⦄ := by
  unfold vf_engine.Hydrators.has_must_have vf_engine.Hydrators.must_have
    vf_engine.Hydrators.intersection
  simp only [lift, is_empty_eq, hasMustHave]
  simp [bne]

def absEvaluation : vf_engine.Evaluation → Evaluation P
  | .Complete v h => .complete (absVerdict v) h.val
  | .Partial v h => .incomplete (absVerdict v) h.val

attribute [local step] finish_refines

@[step]
theorem finish_top_spec (f : vf_engine.Folded) (failed : vf_engine.Hydrators) :
    vf_engine.finish f failed ⦃ r => ∀ ex,
      absEvaluation r = finish hasMustHave failed.val
        ⟨absDecision f.decision, f.terminal.map absVerdict, ex⟩ ⦄ := by
  unfold vf_engine.finish
  rcases f with ⟨d, t⟩
  rcases t with _ | v <;> simp only <;> step* <;>
    simp_all [finish, absEvaluation, absDecision]

/-! ## `fold_from` and `fold_post` -/

/-- **The extracted `fold_from` computes the model's `foldFast`** over the
policy's rules, when the policy's guards are sound in this request. -/
@[step]
theorem fold_from_spec (p : vf_engine.Policy) (failed : vf_engine.Hydrators) (facts : U64)
    (hok : PolicyOk p failed facts) (es : vf_engine.Experiments) (d : vf_engine.Folded)
    (hcap : engLen (absDecision d.decision) + p.rules.length ≤ Usize.max)
    (hexp : es.exposed.length + p.rules.length ≤ Usize.max) :
    vf_engine.fold_from p failed es facts d ⦃ r =>
      absState r.2 r.1.decision r.1.terminal =
          foldFast (absApplies es.on.val) (p.rules.val.map absRow)
            (absState es d.decision d.terminal) ∧
        r.2.on = es.on ∧
        engLen (absDecision r.1.decision) ≤ engLen (absDecision d.decision) + p.rules.length ∧
        r.2.exposed.length ≤ es.exposed.length + p.rules.length ⦄ := by
  unfold vf_engine.fold_from
  rw [is_empty_eq]
  have := fold_loop_spec p failed facts hok es d 0#usize (by simp) (by simpa using hcap)
    (by simpa using hexp)
  simpa using this

@[step]
theorem defaults_default_spec :
    vf_engine.Defaults.Insts.CoreDefaultDefault.default ⦃ d => absDefaults d = {} ⦄ := by
  simp [vf_engine.Defaults.Insts.CoreDefaultDefault.default,
    vf_engine.Hydrators.Insts.CoreDefaultDefault.default, absDefaults,
    core.default.DefaultU64.default]
  rfl

@[step]
theorem folded_default_spec :
    vf_engine.Folded.Insts.CoreDefaultDefault.default ⦃ f =>
      absDecision f.decision = {} ∧ f.terminal = none ∧ engLen (absDecision f.decision) = 0 ⦄ := by
  unfold vf_engine.Folded.Insts.CoreDefaultDefault.default
    vf_engine.Decision.Insts.CoreDefaultDefault.default
  step*
  simp_all [absDecision, engLen]

@[step]
theorem fold_user_spec (u : vf_engine.Policy) (es : vf_engine.Experiments)
    (failed : vf_engine.Hydrators) (facts : U64) (hok : PolicyOk u failed facts)
    (hexp : es.exposed.length + u.rules.length ≤ Usize.max) (hlen : u.rules.length ≤ Usize.max) :
    vf_engine.fold_user u es failed facts ⦃ r =>
      absState r.2 r.1.decision r.1.terminal =
          foldFast (absApplies es.on.val) (u.rules.val.map absRow) ⟨{}, none, absExposed es⟩ ∧
        r.2.on = es.on ∧ engLen (absDecision r.1.decision) ≤ u.rules.length ∧
        r.2.exposed.length ≤ es.exposed.length + u.rules.length ⦄ := by
  unfold vf_engine.fold_user
  step*
  · have hnil : u.rules.val = [] := by
      apply List.eq_nil_of_length_eq_zero
      have := b_post ▸ ‹b = true›
      simpa using this
    simp [absState, hnil, foldFast, f_post, f_post1, engLen]
  · refine ⟨?_, r_post1, by omega, r_post3⟩
    rw [r_post]
    simp [absState, f_post, f_post1]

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

/-- **The extracted `fold_post` computes exactly the model's evaluation** of
its user and post rule lists, given guards sound in this request, no
exposures recorded yet, and fewer than `usize::MAX` rules in all. -/
theorem fold_post_refines (user post : vf_engine.Policy) (es : vf_engine.Experiments)
    (userFailed postFailed : vf_engine.Hydrators) (userFacts postFacts : U64)
    (hu : PolicyOk user userFailed userFacts) (hp : PolicyOk post postFailed postFacts)
    (hempty : es.exposed.length = 0) (hlen : user.rules.length + post.rules.length ≤ Usize.max) :
    vf_engine.fold_post user post es userFailed postFailed userFacts postFacts ⦃ r =>
      absEvaluation r.1 = evaluateGated (absApplies es.on.val) hasMustHave postFailed.val
        (user.rules.val.map absRow) (post.rules.val.map absRow) ⦄ := by
  have hex : absExposed es = [] := by
    simp [absExposed, List.eq_nil_of_length_eq_zero hempty]
  unfold vf_engine.fold_post
  step*
  rw [hex] at user1_post
  have hut : (foldFast (absApplies es.on.val) (user.rules.val.map absRow) {}).terminal =
      user1.terminal.map absVerdict := by rw [← user1_post]; rfl
  by_cases ht : user1.terminal.isSome = true
  · simp only [ht, ↓reduceIte]
    step*
    rw [e_post (absExposed experiments1)]
    show finish _ _ (absState experiments1 user1.decision user1.terminal) = _
    rw [user1_post]
    simp [evaluateGated, hut, ht]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    step*
    obtain ⟨folded, es2⟩ := x
    simp only at x_post x_post1 ⊢
    step*
    rw [e_post (absExposed es2)]
    show finish _ _ (absState es2 folded.decision folded.terminal) = _
    rw [x_post, user1_post1, user1_post]
    simp [evaluateGated, hut, ht]

/-- **End to end: the extracted `fold_post` computes the model's
`evaluateFast`**, the function `timelineHomeRecommendations_stricter` is about,
when its rule lists are the model's rows in `gated` order and its guards are
sound. The sort and the guard compiler are not extracted. -/
theorem fold_post_evaluates (user post : vf_engine.Policy) (es : vf_engine.Experiments)
    (userFailed postFailed : vf_engine.Hydrators) (userFacts postFacts : U64)
    (hu : PolicyOk user userFailed userFacts) (hp : PolicyOk post postFailed postFacts)
    (userRows postRows : List (Row P Unit))
    (hur : user.rules.val.map absRow = gated userRows)
    (hpr : post.rules.val.map absRow = gated postRows)
    (hempty : es.exposed.length = 0) (hlen : user.rules.length + post.rules.length ≤ Usize.max) :
    vf_engine.fold_post user post es userFailed postFailed userFacts postFacts ⦃ r =>
      absEvaluation r.1 =
        evaluateFast (absApplies es.on.val) hasMustHave postFailed.val userRows postRows ⦄ := by
  rw [evaluateFast_eq, ← hur, ← hpr]
  exact fold_post_refines user post es userFailed postFailed userFacts postFacts hu hp hempty hlen

end VfEngine
