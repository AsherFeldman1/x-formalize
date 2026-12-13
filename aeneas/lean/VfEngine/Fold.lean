import VfEngine.Refines

/-!
# The Aeneas extraction of `fold_from` refines the hand-written model

`fold_from` walks a policy's rules in `gated` order. Before evaluating a rule
it consults the rule's compiled guard (`RuleGuard`, `compiled.rs`): a mask of
request facts the rule needs, the labels it needs, and whether those facts
decide it outright. The model (`XFormalize.Visibility.foldFast`) has no
guards; it evaluates every rule. This file proves the extracted fold never
fails while the engagement-reason and exposure logs have room to grow, and
computes exactly `foldFast`, given that every guard is sound (`GuardSound`):
when the rule's inputs loaded, a guard that skips the rule only skips rules
that are `False`, and a guard that answers `True` only answers for rules that
are `True`. X tests the same agreement between the compiled fold and the
interpreter (`proptest/policy_fold.rs`); here it is proved for the fold, and
the guards' soundness is the assumption.
-/

open Aeneas Aeneas.Std Result

namespace VfEngine

open XFormalize.Visibility

/-! ## Abstraction maps for rules and experiments -/

abbrev Wired := vf_engine.Name × vf_engine.Rule × Option vf_engine.Experiment

/-- A rule as the policy stores it: the wired rule and its compiled guard. -/
abbrev Entry := Wired × vf_engine.RuleGuard

/-- A wired rule as a model row, stepped with action kind `k`. Its truth is
precomputed, so the row's audience is always true and its `when` is one leaf
answering that truth. -/
def rowOf (w : Wired) (k : vf_engine.ActionKind) : Row P Unit where
  «name» := absName w.1
  id := w.2.1.id.val
  kind := absKind k
  experiment := w.2.2.map (·.val)
  audience := .all []
  when := .leaf ()
  σ := fun _ => absTruth w.2.1.truth
  complete := w.2.1.complete.map absContribution

/-- A policy entry as a model row. The fold steps with the guard's kind, which
`RuleGuard::compile` sets to the rule's action kind. -/
def absRow (e : Entry) : Row P Unit := rowOf e.1 e.2.kind

@[simp] theorem absRow_experiment (e : Entry) : (absRow e).experiment = e.1.2.2.map (·.val) := rfl
@[simp] theorem absRow_id (e : Entry) : (absRow e).id = e.1.2.1.id.val := rfl
@[simp] theorem absRow_name (e : Entry) : (absRow e).name = absName e.1.1 := rfl
@[simp] theorem absRow_kind (e : Entry) : (absRow e).kind = absKind e.2.kind := rfl
@[simp] theorem absRow_complete (e : Entry) :
    (absRow e).complete = e.1.2.1.complete.map absContribution := rfl

theorem absRow_truthFast (e : Entry) : (absRow e).truthFast = absTruth e.1.2.1.truth := by
  rcases e with ⟨⟨_, ⟨_, t, _⟩, _⟩, _⟩
  rcases t with _ | _ | ⟨_ | _, _⟩ <;> rfl

theorem absTruth_eq_ff (t : vf_engine.Truth) : absTruth t = .ff ↔ t = .False := by
  rcases t with _ | _ | ⟨_, _⟩ <;> simp [absTruth]

theorem ite_true_eq_false (c : Prop) [Decidable c] (t : vf_engine.Truth) :
    (if c then vf_engine.Truth.True else t) = .False ↔ ¬c ∧ t = .False := by
  split <;> simp_all

theorem map_or_eq {α β} (f : α → β) (a b : Option α) : (a.or b).map f = (a.map f).or (b.map f) := by
  cases a <;> rfl

/-- `ExperimentSet::applies` for this request. -/
def absApplies (on : List vf_engine.Experiment) (n : Nat) : Bool :=
  on.any fun x => x.val == n

def absExposed (e : vf_engine.Experiments) : List Nat := e.exposed.val.map (·.val)

/-- The fold's state as the model sees it. -/
def absState (e : vf_engine.Experiments) (d : vf_engine.Decision)
    (t : Option vf_engine.Verdict) : Folded P :=
  ⟨absDecision d, t.map absVerdict, absExposed e⟩

/-- How many engagement reasons a decision holds. -/
def engLen (d : Decision P) : Nat :=
  match d.engagement with
  | none => 0
  | some e => e.value.length

/-! ## What the guards promise -/

/-- The rule's inputs loaded: none of the hydrators it requires failed
(`inputs_ok`, engine.rs:253). -/
def InputsOk (failed : vf_engine.Hydrators) (g : vf_engine.RuleGuard) : Bool :=
  failed.val &&& g.requirements.val == 0

/-- The request's facts contradict the guard's mask (engine.rs:247, 260). -/
def Mismatched (facts : U64) (m : U64 × U64) : Bool :=
  (facts.val ^^^ m.2.val) &&& m.1.val != 0

/-- **The assumption: the guard of one rule is sound in this request.** If the
rule's inputs loaded, a fact mismatch or a missing required label means the
rule is `False`, and an exact guard that accepts the facts and labels means it
is `True`. This is what `RuleGuard::compile` (`compiled.rs:96-121`) is meant to
guarantee; `XFormalize.Visibility.Guard` proves it of the compiler. -/
structure GuardSound (failed : vf_engine.Hydrators) (facts : U64) (m : U64 × U64) (e : Entry) :
    Prop where
  skip : InputsOk failed e.2 = true → (Mismatched facts m = true ∨ e.2.rejects = true) →
    e.1.2.1.truth = .False
  exact : InputsOk failed e.2 = true → Mismatched facts m = false → e.2.rejects = false →
    e.2.exact = true → e.1.2.1.truth = .True

/-- A policy as `Policy::gated` builds it (engine.rs:66-104): one hot mask per
rule, `has_experiments` set when some rule has an experiment, and every guard
sound in this request. -/
structure PolicyOk (p : vf_engine.Policy) (failed : vf_engine.Hydrators) (facts : U64) : Prop where
  len : p.hot_masks.length = p.rules.length
  sound : ∀ m e, (m, e) ∈ p.hot_masks.val.zip p.rules.val → GuardSound failed facts m e
  experiments : p.has_experiments = false → ∀ e ∈ p.rules.val, e.1.2.2 = none

/-! ## The model: one rule -/

/-- One rule of `foldFast`, before any terminal verdict. -/
def stepRow (applies : Nat → Bool) (r : Row P Unit) (s : Folded P) : Folded P :=
  if r.truthFast = .ff then s
  else advance applies r r.truthFast
    (if r.truthFast.resolvesTrue && !r.kind.suppressedBy s.decision.filled then r.complete
      else none) s

theorem foldFast_cons (applies : Nat → Bool) (r : Row P Unit) (rs : List (Row P Unit))
    (s : Folded P) :
    foldFast applies (r :: rs) s =
      if s.terminal.isSome then s else foldFast applies rs (stepRow applies r s) := by
  simp only [foldFast, stepRow]
  split
  · rfl
  · split <;> rfl

theorem admitsDefaults_of_suppressed {k : ActionKind} {f : Filled} (h : k.suppressedBy f = true) :
    k.admitsDefaults f = false := by
  simp [ActionKind.admitsDefaults, h]

/-- Stepping a rule whose slot is already filled changes nothing, which is why
the guarded fold may skip it. -/
theorem advance_suppressed (applies : Nat → Bool) (r : Row P Unit) (truth : Truth) (s : Folded P)
    (h : r.kind.suppressedBy s.decision.filled = true) : advance applies r truth none s = s := by
  have ha := admitsDefaults_of_suppressed h
  have hadm : admitted truth r.kind s.decision.filled = 0 := by
    unfold admitted; split <;> simp [ha]
  obtain ⟨⟨li, me, en, df⟩, t, ex⟩ := s
  simp only [Decision.filled] at h hadm
  cases hexp : r.experiment <;>
    simp [advance, Decision.step, Decision.filled, hadm, h, Defaults.admit_zero, hexp]

theorem stepRow_ff (applies : Nat → Bool) (r : Row P Unit) (s : Folded P)
    (h : r.truthFast = .ff) : stepRow applies r s = s := by
  simp [stepRow, h]

theorem stepRow_suppressed (applies : Nat → Bool) (r : Row P Unit) (s : Folded P)
    (h : r.kind.suppressedBy s.decision.filled = true) : stepRow applies r s = s := by
  unfold stepRow
  split
  · rfl
  · simp only [h, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    exact advance_suppressed applies r _ s h

/-- Why the guarded fold may skip a rule: its slot is filled, or it is `False`. -/
theorem stepRow_skip (applies : Nat → Bool) {failed : vf_engine.Hydrators} {facts : U64}
    {m : U64 × U64} (e : Entry) (s : Folded P) (hs : GuardSound failed facts m e)
    (h : (absKind e.2.kind).suppressedBy s.decision.filled = true ∨
      (InputsOk failed e.2 = true ∧ (Mismatched facts m = true ∨ e.2.rejects = true)) ∨
      e.1.2.1.truth = .False) :
    stepRow applies (absRow e) s = s := by
  rcases h with h | ⟨hi, hm⟩ | h
  · exact stepRow_suppressed _ _ _ h
  · exact stepRow_ff _ _ _ (by rw [absRow_truthFast, hs.skip hi hm]; rfl)
  · exact stepRow_ff _ _ _ (by rw [absRow_truthFast, h]; rfl)

/-- An exact guard that wasn't skipped only answers `True` for a rule that is `True`. -/
theorem truth_eq {failed : vf_engine.Hydrators} {facts : U64} {m : U64 × U64} {e : Entry}
    (hs : GuardSound failed facts m e) {ok' : Bool}
    (hok : ok' = true →
      InputsOk failed e.2 = true ∧ Mismatched facts m = false ∧ e.2.rejects = false) :
    (if e.2.exact && ok' then vf_engine.Truth.True else e.1.2.1.truth) = e.1.2.1.truth := by
  cases hx : e.2.exact <;> cases ok' <;> simp
  obtain ⟨h1, h2, h3⟩ := hok rfl
  exact (hs.exact h1 h2 h3 hx).symm

theorem inputsOk_of_nf {failed : vf_engine.Hydrators} {g : vf_engine.RuleGuard}
    (h : (failed.val == 0) = true) : InputsOk failed g = true := by
  simp at h; simp [InputsOk, h]

/-! ## Small helpers -/

theorem suppressed_by_eq (k : vf_engine.ActionKind) (f : vf_engine.Filled) :
    vf_engine.ActionKind.suppressed_by k f = ok ((absKind k).suppressedBy (absFilled f)) := by
  obtain ⟨_ | _, _ | _, _ | _⟩ := f <;> cases k <;>
    simp [vf_engine.ActionKind.suppressed_by, absKind, absFilled, ActionKind.suppressedBy]

theorem map_ite' (c : Prop) [Decidable c] (a : Option vf_engine.Contribution) :
    Option.map absContribution (if c then a else none) = if c then a.map absContribution else none := by
  split <;> rfl

theorem if_ok {α} (c : Prop) [Decidable c] (a b : α) :
    (if c then (ok a : Result α) else ok b) = ok (if c then a else b) := by
  split <;> rfl

@[step]
theorem is_false_spec (t : vf_engine.Truth) :
    vf_engine.is_false t ⦃ b => b = decide (absTruth t = .ff) ⦄ := by
  rcases t with _ | _ | ⟨_, _⟩ <;> simp [vf_engine.is_false, absTruth]

@[step]
theorem completed_if_spec (c : Bool) (x : Option vf_engine.Contribution) :
    vf_engine.completed_if c x ⦃ o => o = if c then x else none ⦄ := by
  cases c <;> simp [vf_engine.completed_if]

theorem u64_bne_zero (y : U64) : (y != 0#u64) = (y.val != 0) := by
  have : (y = 0#u64) ↔ y.val = 0 := ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  rw [Bool.eq_iff_iff]; simp [bne_iff_ne, this]

theorem mismatched_eq (facts mask expected : U64) :
    vf_engine.mismatched facts mask expected = ok (Mismatched facts (mask, expected)) := by
  simp [vf_engine.mismatched, lift, Mismatched, u64_bne_zero]

@[step]
theorem mismatched_spec (facts mask expected : U64) :
    vf_engine.mismatched facts mask expected ⦃ b => b = Mismatched facts (mask, expected) ⦄ := by
  rw [mismatched_eq]; simp

@[step]
theorem rule_truth_spec (exact ok' : Bool) (rule : vf_engine.Rule) :
    vf_engine.rule_truth exact ok' rule ⦃ t => t = if exact && ok' then .True else rule.truth ⦄ := by
  cases exact <;> cases ok' <;> simp [vf_engine.rule_truth]

@[step]
theorem rejects_labels_spec (g : vf_engine.RuleGuard) :
    vf_engine.RuleGuard.rejects_labels g ⦃ b => b = g.rejects ⦄ := by
  simp [vf_engine.RuleGuard.rejects_labels]

@[step]
theorem skips_spec (nf ok' : Bool) (facts mask expected : U64) (g : vf_engine.RuleGuard)
    (f : vf_engine.Filled) :
    vf_engine.skips nf ok' facts mask expected g f ⦃ b =>
      b = (if nf then (absKind g.kind).suppressedBy (absFilled f) || g.rejects
        else ok' && (Mismatched facts (mask, expected) || g.rejects)) ⦄ := by
  unfold vf_engine.skips
  cases nf <;> cases ok' <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

@[step]
theorem applies_loop_spec (es : vf_engine.Experiments) (x : vf_engine.Experiment) (found : Bool)
    (i : Usize) (hi : i.val ≤ es.on.length) :
    vf_engine.Experiments.applies_loop es x found i ⦃ b =>
      b = (found || decide (x ∈ es.on.val.drop i.val)) ⦄ := by
  unfold vf_engine.Experiments.applies_loop
  apply loop.spec_decr_nat (fun (p : Bool × Usize) => es.on.length - p.2.val)
    (fun p => p.2.val ≤ es.on.length ∧
      (p.1 || decide (x ∈ es.on.val.drop p.2.val)) = (found || decide (x ∈ es.on.val.drop i.val)))
  · rintro ⟨a, j⟩ ⟨hj, hinv⟩
    simp only at hj hinv
    unfold vf_engine.Experiments.applies_loop.body
    simp only [vf_engine.Experiment.Insts.CoreCmpPartialEqExperiment.eq]
    step*
    · have hjl : j.val < es.on.length := by scalar_tac
      split
      · rename_i heq
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← hinv, List.drop_eq_getElem_cons hjl, i2_post]
        have : x = es.on.val[j.val] := by simp at heq; rw [← heq, e_post]
        simp only [List.mem_cons, this, true_or, decide_true, Bool.or_true, Bool.true_or]
      · rename_i hne
        step*
        refine ⟨by scalar_tac, ?_, by scalar_tac⟩
        rw [← hinv, List.drop_eq_getElem_cons hjl, i2_post]
        have : x ≠ es.on.val[j.val] := by rintro rfl; simp [e_post] at hne
        simp only [List.mem_cons, this, false_or]
    · have : j.val = es.on.length := by scalar_tac
      simpa [this] using hinv
  · exact ⟨hi, rfl⟩

theorem mem_iff_val (on : List vf_engine.Experiment) (e : vf_engine.Experiment) :
    decide (e ∈ on) = absApplies on e.val := by
  simp only [absApplies, List.any_eq, beq_iff_eq, decide_eq_decide]
  constructor
  · intro h; exact ⟨e, h, rfl⟩
  · rintro ⟨x, hx, hv⟩
    have : x = e := UScalar.eq_of_val_eq hv
    exact this ▸ hx

@[step]
theorem skipped_spec (x : Option vf_engine.Experiment) (es : vf_engine.Experiments) :
    vf_engine.skipped x es ⦃ b => b = (match x.map (·.val) with
      | some n => !absApplies es.on.val n
      | none => false) ⦄ := by
  unfold vf_engine.skipped vf_engine.Experiments.applies
  rcases x with _ | e
  · simp
  · step*
    simp [b_post, mem_iff_val]

@[step]
theorem expose_if_spec (es : vf_engine.Experiments) (x : Option vf_engine.Experiment) (b : Bool)
    (hcap : es.exposed.length < Usize.max) :
    vf_engine.expose_if es x b ⦃ es' => es'.on = es.on ∧
      absExposed es' = (match x.map (·.val) with
        | some n => if b then absExposed es ++ [n] else absExposed es
        | none => absExposed es) ∧
      es'.exposed.length ≤ es.exposed.length + 1 ⦄ := by
  unfold vf_engine.expose_if
  rcases x with _ | e
  · simp
  · cases b
    · simp
    · simp only [vf_engine.Experiments.expose]
      step*
      simp [absExposed, v_post]

@[step]
theorem vec_clone_spec (v : alloc.vec.Vec vf_engine.LimitedEngagementReason) :
    alloc.vec.CloneVec.clone vf_engine.LimitedEngagementReason.Insts.CoreCloneClone v ⦃ v' => v' = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  apply WP.spec_bind (Slice.clone_spec (fun _ _ => rfl))
  intro s hs
  subst hs
  simp [WP.spec_ok]

@[step]
theorem clone_spec (d : vf_engine.Decision) : vf_engine.Decision.clone d ⦃ d' => d' = d ⦄ := by
  unfold vf_engine.Decision.clone vf_engine.clone_option
  rcases d with ⟨li, me, en, df⟩
  rcases li with _ | ⟨_, _, _⟩ <;> rcases me with _ | ⟨_, _, _⟩ <;> rcases en with _ | ⟨⟨_, _⟩, _, _⟩ <;>
    simp [vf_engine.Decided.Insts.CoreCloneClone.clone,
      vf_engine.LimitedEngagement.Insts.CoreCloneClone.clone,
      vf_engine.LimitedEngagementReason.Insts.CoreCloneClone.clone,
      vf_engine.MediaRestriction.Insts.CoreCloneClone.clone,
      vf_engine.LabelInterstitial.Insts.CoreCloneClone.clone,
      vf_engine.RuleId.Insts.CoreCloneClone.clone, vf_engine.Name.Insts.CoreCloneClone.clone] <;>
    step*

/-! ## One rule -/

theorem step_engLen (d : Decision P) (id : Nat) (n : String) (k : ActionKind) (t : Truth)
    (c : Option (Contribution P)) : engLen (d.step id n k t c).decision ≤ engLen d + 1 := by
  unfold Decision.step
  rcases d with ⟨li, me, en, df⟩
  rcases en with _ | ⟨v, _, _⟩ <;> rcases c with _ | (_ | _ | _ | _ | _) <;>
    simp only [] <;> split <;> simp [engLen, addReason]
  split <;> simp

theorem hcap_of_engLen (d : vf_engine.Decision) (h : engLen (absDecision d) ≤ Usize.max) :
    ∀ e, d.engagement = some e → e.value.rest.length < Usize.max := by
  intro e he
  simp [engLen, absDecision, he, absDecided, absLimited] at h
  omega

attribute [local step] step_refines

@[step]
theorem step_on_spec (d : vf_engine.Decision) (sk : Bool) (id : vf_engine.RuleId)
    (by_ : vf_engine.Name) (kind : vf_engine.ActionKind) (truth : vf_engine.Truth)
    (c : Option vf_engine.Contribution)
    (hcap : ∀ e, d.engagement = some e → e.value.rest.length < Usize.max) :
    vf_engine.step_on d sk id by_ kind truth c ⦃ r =>
      let o := Decision.step (P := P) (absDecision d) id.val (absName by_) (absKind kind)
        (absTruth truth) (c.map absContribution)
      r.1.terminal.map absVerdict = o.terminal ∧ r.1.changed = o.changed ∧
        absDecision r.2 = (if sk then absDecision d else o.decision) ∧
        engLen (absDecision r.2) ≤ engLen (absDecision d) + 1 ⦄ := by
  unfold vf_engine.step_on
  have hlen := step_engLen (absDecision d) id.val (absName by_) (absKind kind) (absTruth truth)
    (c.map absContribution)
  cases sk <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*

@[step]
theorem settle_spec (sk : Bool) (sel t : Option vf_engine.Verdict) :
    vf_engine.settle sk sel t ⦃ r => r = if sk then t else sel.or t ⦄ := by
  unfold vf_engine.settle
  cases sk <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> [cases sel <;> simp; simp]

@[step]
theorem step_gated_spec (f : vf_engine.Folded) (es : vf_engine.Experiments) (w : Wired)
    (k : vf_engine.ActionKind) (t : vf_engine.Truth) (c : Option vf_engine.Contribution)
    (hcap : engLen (absDecision f.decision) ≤ Usize.max) (hexp : es.exposed.length < Usize.max) :
    vf_engine.step_gated f es w k t c ⦃ x =>
      absState x.2 x.1.decision x.1.terminal =
          advance (absApplies es.on.val) (rowOf w k) (absTruth t) (c.map absContribution)
            (absState es f.decision f.terminal) ∧
        x.2.on = es.on ∧ x.2.exposed.length ≤ es.exposed.length + 1 ∧
        engLen (absDecision x.1.decision) ≤ engLen (absDecision f.decision) + 1 ⦄ := by
  have hc := hcap_of_engLen f.decision hcap
  obtain ⟨by_, rule, x⟩ := w
  unfold vf_engine.step_gated
  step*
  refine ⟨?_, experiments1_post, experiments1_post2, outcome_post3⟩
  simp only [advance, absState, rowOf]
  rw [experiments1_post1, outcome_post2, terminal_post, outcome_post1]
  rcases x with _ | xv
  · simp only [Option.map_none] at skipped1_post ⊢
    subst skipped1_post
    simp [map_or_eq, outcome_post]
  · simp only [Option.map_some] at skipped1_post ⊢
    subst skipped1_post
    by_cases ha : absApplies es.on.val xv.val = true <;> simp [ha, map_or_eq, outcome_post] <;>
      rfl

@[step]
theorem step_rule_spec (ne : Bool) (f : vf_engine.Folded) (es : vf_engine.Experiments) (w : Wired)
    (k : vf_engine.ActionKind) (t : vf_engine.Truth) (c : Option vf_engine.Contribution)
    (hne : ne = true → w.2.2 = none)
    (hcap : engLen (absDecision f.decision) ≤ Usize.max) (hexp : es.exposed.length < Usize.max) :
    vf_engine.step_rule ne f es w k t c ⦃ x =>
      absState x.2 x.1.decision x.1.terminal =
          advance (absApplies es.on.val) (rowOf w k) (absTruth t) (c.map absContribution)
            (absState es f.decision f.terminal) ∧
        x.2.on = es.on ∧ x.2.exposed.length ≤ es.exposed.length + 1 ∧
        engLen (absDecision x.1.decision) ≤ engLen (absDecision f.decision) + 1 ⦄ := by
  unfold vf_engine.step_rule
  cases ne
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact step_gated_spec f es w k t c hcap hexp
  · have hc := hcap_of_engLen f.decision hcap
    have hx := hne rfl
    obtain ⟨by_, rule, x⟩ := w
    simp only at hx
    subst hx
    simp only [↓reduceIte]
    have hlen := step_engLen (absDecision f.decision) rule.id.val (absName by_) (absKind k)
      (absTruth t) (c.map absContribution)
    step*
    and_intros
    all_goals try omega
    · simp [advance, absState, rowOf, outcome_post, terminal_post, map_or_eq]
    · rw [outcome_post] at hlen; exact hlen

/-! ## The loop -/

theorem zip_get_mem {α β} (l₁ : List α) (l₂ : List β) (j : Nat) (h₁ : j < l₁.length)
    (h₂ : j < l₂.length) : (l₁[j], l₂[j]) ∈ l₁.zip l₂ := by
  have : (l₁.zip l₂)[j]'(by simp [h₁, h₂]) = (l₁[j], l₂[j]) := by simp
  rw [← this]; exact List.getElem_mem _

theorem inputsOk_iff (failed : vf_engine.Hydrators) (g : vf_engine.RuleGuard) (h : vf_engine.Hydrators)
    (hh : h.val = failed.val &&& g.requirements.val) : (h.val == 0) = InputsOk failed g := by
  simp [InputsOk, hh]

@[step]
theorem intersection_spec (a b : vf_engine.Hydrators) :
    vf_engine.Hydrators.intersection a b ⦃ c => c.val = a.val &&& b.val ⦄ := by
  simp [vf_engine.Hydrators.intersection, lift, UScalar.val_and]

theorem fold_loop_spec (p : vf_engine.Policy) (failed : vf_engine.Hydrators) (facts : U64)
    (hok : PolicyOk p failed facts) (es : vf_engine.Experiments) (d : vf_engine.Folded)
    (i : Usize) (hi : i.val ≤ p.rules.length)
    (hcap : engLen (absDecision d.decision) + (p.rules.length - i.val) ≤ Usize.max)
    (hexp : es.exposed.length + (p.rules.length - i.val) ≤ Usize.max) :
    vf_engine.fold_from_loop p.rules p.hot_masks failed es facts d (failed.val == 0)
      (¬ p.has_experiments) i ⦃ r =>
      absState r.2 r.1.decision r.1.terminal =
          foldFast (absApplies es.on.val) ((p.rules.val.drop i.val).map absRow)
            (absState es d.decision d.terminal) ∧
        r.2.on = es.on ∧
        engLen (absDecision r.1.decision) ≤ engLen (absDecision d.decision) + (p.rules.length - i.val) ∧
        r.2.exposed.length ≤ es.exposed.length + (p.rules.length - i.val) ⦄ := by
  unfold vf_engine.fold_from_loop
  apply loop.spec_decr_nat
    (fun (q : vf_engine.Experiments × vf_engine.Folded × Usize) => p.rules.length - q.2.2.val)
    (fun q => q.2.2.val ≤ p.rules.length ∧ q.1.on = es.on ∧
      engLen (absDecision q.2.1.decision) + (p.rules.length - q.2.2.val) ≤ Usize.max ∧
      q.1.exposed.length + (p.rules.length - q.2.2.val) ≤ Usize.max ∧
      foldFast (absApplies es.on.val) ((p.rules.val.drop q.2.2.val).map absRow)
          (absState q.1 q.2.1.decision q.2.1.terminal) =
        foldFast (absApplies es.on.val) ((p.rules.val.drop i.val).map absRow)
          (absState es d.decision d.terminal) ∧
      engLen (absDecision q.2.1.decision) + (p.rules.length - q.2.2.val) ≤
        engLen (absDecision d.decision) + (p.rules.length - i.val) ∧
      q.1.exposed.length + (p.rules.length - q.2.2.val) ≤ es.exposed.length + (p.rules.length - i.val))
  · rintro ⟨es', f', j⟩ ⟨hj, hon, hcap', hexp', hinv, hb1, hb2⟩
    simp only at hj hon hcap' hexp' hinv hb1 hb2
    have hlen := hok.len
    unfold vf_engine.fold_from_loop.body
    by_cases hjl : j.val < p.rules.length
    swap
    · -- `j = rules.len`: the loop ends, as `foldFast` does on `[]`.
      have hj' : j.val = p.rules.length := by omega
      have : ¬ j < p.hot_masks.len := by scalar_tac
      simp only [this, ↓reduceIte, WP.spec_ok]
      simp only [hj', List.drop_length, List.map_nil, foldFast] at hinv
      exact ⟨hinv, hon, by omega, by omega⟩
    have hjm : j.val < p.hot_masks.length := by omega
    obtain ⟨e, he⟩ : ∃ e, p.rules.val[j.val]'hjl = e := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, p.hot_masks.val[j.val]'hjm = m := ⟨_, rfl⟩
    have hsound : GuardSound failed facts m e := hok.sound m e (by
      rw [← he, ← hm]; exact zip_get_mem _ _ _ hjm hjl)
    have hdrop : p.rules.val.drop j.val = e :: p.rules.val.drop (j.val + 1) := by
      rw [List.drop_eq_getElem_cons hjl, he]
    rw [hdrop, List.map_cons, foldFast_cons] at hinv
    have hne : (!p.has_experiments) = true → e.1.2.2 = none := by
      intro h; exact hok.experiments (by simpa using h) e (by rw [← he]; exact List.getElem_mem _)
    have hcapS : engLen (absDecision f'.decision) ≤ Usize.max := by omega
    have hexpS : es'.exposed.length < Usize.max := by omega
    have hjs : j < p.hot_masks.len := by scalar_tac
    simp only [hjs, ↓reduceIte]
    clear hdrop
    obtain ⟨⟨by_, rule, x⟩, g⟩ := e
    obtain ⟨mk, ex⟩ := m
    simp only at hne
    have hne' : p.has_experiments = false → x = none := by simpa using hne
    rcases ht : f'.terminal with _ | tv
    · have hnext : foldFast (absApplies es.on.val) ((p.rules.val.drop (j.val + 1)).map absRow)
          (stepRow (absApplies es.on.val) (absRow ((by_, rule, x), g)) (absState es' f'.decision none)) =
          foldFast (absApplies es.on.val) ((p.rules.val.drop i.val).map absRow)
            (absState es d.decision d.terminal) := by
        rw [ht] at hinv; simpa [absState] using hinv
      clear hinv
      simp only [vf_engine.Hydrators.intersection, lift, is_empty_eq]
      step*
      all_goals
        rw [hm] at mask_post
        simp only [Prod.mk.injEq] at mask_post
        obtain ⟨rfl, rfl⟩ := mask_post
      all_goals try
        rw [he] at wired_post
        simp only [Prod.mk.injEq] at wired_post
        obtain ⟨rfl, rfl⟩ := wired_post
      all_goals try step*
      all_goals try simp only [suppressed_by_eq]
      all_goals try split
      all_goals try step*
      all_goals first
        | (refine ⟨by omega, hon, by omega, by omega, ?_, by omega, by omega, by omega⟩
           rw [index1_post, ht, ← hnext, stepRow_skip _ _ _ hsound]
           clear hnext
           first
             | exact Or.inr (Or.inl ⟨inputsOk_of_nf ‹_›, Or.inl (by rwa [← b1_post])⟩)
             | (simp_all [InputsOk, absTruth_eq_ff, ite_true_eq_false] <;> tauto))
        | (refine ⟨by omega, by rw [folded1_post1, hon], by omega, by omega, ?_, by omega, by omega,
             by omega⟩
           rw [index1_post, folded1_post, ← hnext, hon, ht]
           clear hnext
           have htr : truth = rule.truth := by
             rw [truth_post]
             exact truth_eq (e := ((by_, rule, x), guard)) hsound
               (fun h => ⟨by first | exact inputsOk_of_nf ‹_› | simpa [InputsOk] using h,
                 by simp_all, by simp_all⟩)
           subst htr
           simp only [stepRow, absRow_truthFast]
           subst_vars
           clear truth_post
           congr 1
           have hnf : ¬ absTruth rule.truth = .ff := by
             simpa using ‹¬decide (absTruth rule.truth = Truth.ff) = true›
           simp only [hnf, ↓reduceIte]
           simp only [absRow, rowOf, absState, map_ite', f_post]
           first
             | simp [‹¬(absTruth rule.truth).resolvesTrue = true›]
             | simp [← ‹true = (absTruth rule.truth).resolvesTrue›])
    · rw [ht] at hinv
      simp only [absState, Option.map_some, Option.isSome_some, ↓reduceIte] at hinv
      step*
      refine ⟨?_, hon, by omega, by omega⟩
      simpa [absState, ht] using hinv
  · exact ⟨hi, rfl, hcap, hexp, rfl, le_refl _, le_refl _⟩

/-- `Decision::finish` refines the model's. -/
theorem finish_refines (d : vf_engine.Decision) :
    vf_engine.Decision.finish d ⦃ v => absVerdict v = (absDecision d).finish ⦄ := by
  simp [vf_engine.Decision.finish, WP.spec_ok, absVerdict, absDecision, Decision.finish]

end VfEngine
