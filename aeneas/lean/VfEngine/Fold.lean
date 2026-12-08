import VfEngine.Refines

/-!
# The Aeneas extraction of `fold_from` refines the hand-written model

`fold_fast` is the extracted serving fold (`fold_from` with `NoTrace`). This
file proves it never fails while the engagement-reason and exposure logs have
room to grow, and that it computes exactly `XFormalize.Visibility.foldFast`.
-/

open Aeneas Aeneas.Std Result

namespace VfEngine

open XFormalize.Visibility

/-! ## Abstraction maps for rules and experiments -/

abbrev Wired := vf_engine.Name × vf_engine.Rule × Option vf_engine.Experiment

/-- A wired rule as a model row. Its truth is precomputed, so the row's audience
is always true and its `when` is one leaf answering that truth. -/
def absRow (w : Wired) : Row P Unit where
  «name» := absName w.1
  id := w.2.1.id.val
  kind := absKind w.2.1.kind
  experiment := w.2.2.map (·.val)
  audience := .all []
  when := .leaf ()
  σ := fun _ => absTruth w.2.1.truth
  complete := w.2.1.complete.map absContribution

@[simp] theorem absRow_experiment (w : Wired) : (absRow w).experiment = w.2.2.map (·.val) := rfl
@[simp] theorem absRow_id (w : Wired) : (absRow w).id = w.2.1.id.val := rfl
@[simp] theorem absRow_name (w : Wired) : (absRow w).name = absName w.1 := rfl
@[simp] theorem absRow_kind (w : Wired) : (absRow w).kind = absKind w.2.1.kind := rfl
@[simp] theorem absRow_complete (w : Wired) :
    (absRow w).complete = w.2.1.complete.map absContribution := rfl

theorem map_or_eq {α β} (f : α → β) (a b : Option α) : (a.or b).map f = (a.map f).or (b.map f) := by
  cases a <;> rfl

theorem absRow_truthFast (w : Wired) : (absRow w).truthFast = absTruth w.2.1.truth := by
  rcases w with ⟨_, ⟨_, _, t, _⟩, _⟩
  rcases t with _ | _ | ⟨_ | _, _⟩ <;> rfl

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

/-! ## Small helpers -/

@[step]
theorem is_false_spec (t : vf_engine.Truth) :
    vf_engine.is_false t ⦃ b => b = decide (absTruth t = .ff) ⦄ := by
  rcases t with _ | _ | ⟨_, _⟩ <;> simp [vf_engine.is_false, absTruth]

@[step]
theorem completes_spec (total : Bool) (t : vf_engine.Truth) (after : Bool)
    (k : vf_engine.ActionKind) (f : vf_engine.Filled) :
    vf_engine.completes total t after k f ⦃ b =>
      b = ((absTruth t).resolvesTrue &&
        (total || (!after && ((absKind k).keptBy (absFilled f)).isNone))) ⦄ := by
  unfold vf_engine.completes
  step*
  rw [← o_post]; clear o_post; cases o <;> simp_all

@[step]
theorem completed_if_spec (c : Bool) (x : Option vf_engine.Contribution) :
    vf_engine.completed_if c x ⦃ o => o = if c then some x else none ⦄ := by
  cases c <;> simp [vf_engine.completed_if, core.bool.Bool.then_true, core.bool.Bool.then_false,
    vf_engine.completed_if.closure.Insts.CoreOpsFunctionFnOnceTupleOptionContribution,
    vf_engine.completed_if.closure.Insts.CoreOpsFunctionFnOnceTupleOptionContribution.call_once]

@[step]
theorem diagnostic_of_spec (t : Bool) (c : Option (Option vf_engine.Contribution)) :
    vf_engine.diagnostic_of t c ⦃ _ => True ⦄ := by
  cases t <;> simp [vf_engine.diagnostic_of]

@[step]
theorem flatten_spec (c : Option (Option vf_engine.Contribution)) :
    vf_engine.flatten c ⦃ x => x = c.bind id ⦄ := by
  rcases c with _ | _ <;> simp [vf_engine.flatten]

theorem changes_verdict_eq (e : vf_engine.Effect) :
    vf_engine.Effect.changes_verdict e = ok (absEffect e).changesVerdict := by
  cases e <;> rfl

@[step]
theorem exposes_spec (e : vf_engine.Effect) (h : vf_engine.Hydrators) :
    vf_engine.exposes e h ⦃ b => b = ((absEffect e).changesVerdict || h.val != 0) ⦄ := by
  simp only [vf_engine.exposes, changes_verdict_eq, vf_engine.Hydrators.is_empty]
  have : (h = 0#u64) ↔ h.val = 0 := ⟨fun h' => by rw [h']; rfl, fun h' => UScalar.eq_of_val_eq h'⟩
  by_cases hv : h.val = 0 <;> cases (absEffect e).changesVerdict <;> simp [this, hv]

@[step]
theorem skipped_effect_spec (x : Bool) (e : vf_engine.Effect) :
    vf_engine.skipped_effect x e ⦃ e' => e' = if x then .SkippedByExperiment else e ⦄ := by
  cases x <;> simp [vf_engine.skipped_effect]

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
    simp only [] <;> split <;> split <;> simp [engLen, addReason]
  -- Left over: adding a reason to an existing engagement, which grows it by at most one.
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
      r.1.1.map absVerdict = o.terminal ∧ absEffect r.1.2.1 = o.effect ∧ r.1.2.2.val = o.reads ∧
        absDecision r.2 = (if sk then absDecision d else o.decision) ∧
        engLen (absDecision r.2) ≤ engLen (absDecision d) + 1 ⦄ := by
  unfold vf_engine.step_on
  cases sk <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> step*
  have hlen := step_engLen (absDecision d) id.val (absName by_) (absKind kind) (absTruth truth)
    (c.map absContribution)
  rw [r_post] at hlen ⊢
  exact ⟨rfl, rfl, rfl, rfl, hlen⟩

@[step]
theorem settle_spec (sk x : Bool) (e : vf_engine.Effect) (h : vf_engine.Hydrators)
    (sel t : Option vf_engine.Verdict) :
    vf_engine.settle sk x e h sel t ⦃ r =>
      r.2 = (if sk then t else sel.or t) ∧
        (r.1.1, r.1.2.val) = (if sk then (if x then .SkippedByExperiment else e, 0) else (e, h.val)) ⦄ := by
  unfold vf_engine.settle vf_engine.Hydrators.empty
  cases sk <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · cases sel <;> simp
  · step*

/-- The model's `advance` on the abstraction of a rule and a state. -/
abbrev modelAdvance (es : vf_engine.Experiments) (w : Wired) (completed : Option (Option vf_engine.Contribution))
    (d : vf_engine.Decision) (t : Option vf_engine.Verdict) :=
  advance (absApplies es.on.val) (absRow w) (absTruth w.2.1.truth)
    ((completed.bind id).map absContribution) (absState es d t)

@[step]
theorem advance_spec (completed : Option (Option vf_engine.Contribution)) (by_ : vf_engine.Name)
    (rule : vf_engine.Rule) (x : Option vf_engine.Experiment) (es : vf_engine.Experiments)
    (d : vf_engine.Decision) (t : Option vf_engine.Verdict)
    (hcap : engLen (absDecision d) ≤ Usize.max) (hexp : es.exposed.length < Usize.max) :
    vf_engine.advance false completed by_ rule x es d t ⦃ r =>
      absState r.2.1 r.2.2.1 r.2.2.2 = (modelAdvance es (by_, rule, x) completed d t).1 ∧
        r.2.1.on = es.on ∧ r.2.1.exposed.length ≤ es.exposed.length + 1 ∧
        engLen (absDecision r.2.2.1) ≤ engLen (absDecision d) + 1 ⦄ := by
  have hc := hcap_of_engLen d hcap
  unfold vf_engine.advance
  simp only [Bool.false_eq_true, ↓reduceIte]
  step*
  refine ⟨?_, experiments1_post, experiments1_post2, selected_post4⟩
  subst contribution_post terminal1_post exposes1_post
  rw [selected_post1, selected_post2] at experiments1_post1
  rcases x with _ | xv
  · simp only [Option.map_none] at skipped1_post experiments1_post1
    subst skipped1_post
    simp only [modelAdvance, advance, absState, absRow_experiment, absRow_id, absRow_name, absRow_kind,
      Option.map_none]
    simp_all [map_or_eq]
  · simp only [Option.map_some] at skipped1_post experiments1_post1
    simp only [modelAdvance, advance, absState, absRow_experiment, absRow_id, absRow_name, absRow_kind,
      Option.map_some]
    subst skipped1_post
    by_cases ha : absApplies es.on.val xv.val = true <;> simp_all [map_or_eq]

/-! ## The loop -/

abbrev NT := vf_engine.NoTrace.Insts.Vf_engineObserver

@[step]
theorem fold_loop_spec (rules : Slice Wired) (es : vf_engine.Experiments) (o : vf_engine.NoTrace)
    (d : vf_engine.Decision) (t : Option vf_engine.Verdict) (i : Usize) (hi : i.val ≤ rules.length)
    (hcap : engLen (absDecision d) + (rules.length - i.val) ≤ Usize.max)
    (hexp : es.exposed.length + (rules.length - i.val) ≤ Usize.max) :
    vf_engine.fold_from_loop NT rules es o d t i ⦃ r =>
      absState r.1 r.2.2.1 r.2.2.2 =
          foldFast (absApplies es.on.val) ((rules.val.drop i.val).map absRow) (absState es d t) ∧
        r.1.on = es.on ∧
        engLen (absDecision r.2.2.1) ≤ engLen (absDecision d) + (rules.length - i.val) ∧
        r.1.exposed.length ≤ es.exposed.length + (rules.length - i.val) ⦄ := by
  unfold vf_engine.fold_from_loop
  apply loop.spec_decr_nat
    (fun (p : vf_engine.Experiments × vf_engine.NoTrace × vf_engine.Decision ×
      Option vf_engine.Verdict × Usize) => rules.length - p.2.2.2.2.val)
    (fun p => p.2.2.2.2.val ≤ rules.length ∧ p.1.on = es.on ∧
      engLen (absDecision p.2.2.1) + (rules.length - p.2.2.2.2.val) ≤ Usize.max ∧
      p.1.exposed.length + (rules.length - p.2.2.2.2.val) ≤ Usize.max ∧
      foldFast (absApplies es.on.val) ((rules.val.drop p.2.2.2.2.val).map absRow)
          (absState p.1 p.2.2.1 p.2.2.2.1) =
        foldFast (absApplies es.on.val) ((rules.val.drop i.val).map absRow) (absState es d t) ∧
      engLen (absDecision p.2.2.1) + (rules.length - p.2.2.2.2.val) ≤
        engLen (absDecision d) + (rules.length - i.val) ∧
      p.1.exposed.length + (rules.length - p.2.2.2.2.val) ≤ es.exposed.length + (rules.length - i.val))
  · rintro ⟨es', o', d', t', j⟩ ⟨hj, hon, hcap', hexp', hinv, hb1, hb2⟩
    simp only at hj hon hcap' hexp' hinv hb1 hb2
    unfold vf_engine.fold_from_loop.body
    simp only [vf_engine.NoTrace.Insts.Vf_engineObserver.TOTAL, vf_engine.NoTrace.Insts.Vf_engineObserver.row]
    step*
    -- `j < rules.len`: take rule `j`.
    · have hjl : j.val < rules.length := by scalar_tac
      rcases t with ⟨by_, rule, x⟩
      have hdrop : rules.val.drop j.val = (by_, rule, x) :: rules.val.drop (j.val + 1) := by
        rw [List.drop_eq_getElem_cons hjl, t_post]
      rw [hdrop] at hinv
      simp only [List.map_cons, foldFast] at hinv
      step*
      -- A verdict was already reached: the loop breaks, as `foldFast` stops.
      · rename_i hts
        simp only [absState, Option.isSome_map, hts, ↓reduceIte] at hinv
        exact ⟨hinv, hon, by omega, by omega⟩
      all_goals
        have hnt : t'.isSome = false := by simpa using ‹¬t'.isSome = true›
        simp only [absState, Option.isSome_map, absRow_truthFast, hnt, Bool.false_eq_true, ↓reduceIte] at hinv
      -- The rule is `False`: skipped by both.
      · rename_i hts
        have hff : absTruth rule.truth = .ff := by simpa [hts] using b1_post
        simp only [hff, ↓reduceIte] at hinv
        refine ⟨by scalar_tac, hon, by omega, by omega, ?_, by omega, by omega, by omega⟩
        simpa [absState, i2_post] using hinv
      -- Otherwise: `advance`, matched against the model's `advance` by `advance_spec`.
      · have hA := ‹absState experiments1 decision1 terminal1 = _›
        have hOn := ‹experiments1.on = es'.on›
        have hEx := ‹experiments1.exposed.length ≤ es'.exposed.length + 1›
        have hnf : absTruth rule.truth ≠ .ff := by
          intro hff; apply ‹¬_ = true›; simp [‹_ = decide (absTruth rule.truth = .ff)›, hff]
        simp only [hnf, ↓reduceIte] at hinv
        cases ‹vf_engine.Effect × U64›
        step*
        refine ⟨by scalar_tac, hOn.trans hon, by omega, by omega, ?_, by omega, by omega, by omega⟩
        rw [i2_post, hA]
        show _ = foldFast _ _
          { decision := absDecision d, terminal := Option.map absVerdict t, exposed := absExposed es }
        rw [← hinv]
        unfold modelAdvance absState
        rw [hon]
        congr 3
        subst completed_post b1_post
        rw [← f_post]
        clear t_post hdrop hinv hA
        split <;> split <;> simp_all
    -- `j = rules.len`: the loop ends, as `foldFast` does on `[]`.
    · have : j.val = rules.length := by scalar_tac
      simp only [this, List.drop_length, List.map_nil, foldFast] at hinv
      exact ⟨hinv, hon, by omega, by omega⟩
  · exact ⟨hi, rfl, hcap, hexp, rfl, le_refl _, le_refl _⟩

/-! ## The serving fold -/

@[step]
theorem fold_from_spec (rules : Slice Wired) (es : vf_engine.Experiments) (o : vf_engine.NoTrace)
    (start : vf_engine.Folded)
    (hcap : engLen (absDecision start.decision) + rules.length ≤ Usize.max)
    (hexp : es.exposed.length + rules.length ≤ Usize.max) :
    vf_engine.fold_from NT rules es o start ⦃ r =>
      absState r.2.1 r.1.decision r.1.terminal =
          foldFast (absApplies es.on.val) (rules.val.map absRow)
            (absState es start.decision start.terminal) ∧
        r.2.1.on = es.on ∧
        engLen (absDecision r.1.decision) ≤ engLen (absDecision start.decision) + rules.length ∧
        r.2.1.exposed.length ≤ es.exposed.length + rules.length ⦄ := by
  unfold vf_engine.fold_from
  step*
  simp_all

/-- **The extracted serving fold computes exactly the model's `foldFast`.** It
never fails as long as the engagement reasons and exposure log already held,
plus one per rule, fit in a `usize`. -/
theorem fold_fast_refines (rules : Slice Wired) (es : vf_engine.Experiments)
    (start : vf_engine.Folded)
    (hcap : engLen (absDecision start.decision) + rules.length ≤ Usize.max)
    (hexp : es.exposed.length + rules.length ≤ Usize.max) :
    vf_engine.fold_fast rules es start ⦃ r =>
      absState r.2 r.1.decision r.1.terminal =
          foldFast (absApplies es.on.val) (rules.val.map absRow)
            (absState es start.decision start.terminal) ∧
        r.2.on = es.on ⦄ := by
  unfold vf_engine.fold_fast
  step*

/-- From a fresh decision and an empty exposure log, the serving fold never
fails and computes exactly the model's `foldFast`. -/
theorem fold_fast_refines_fresh (rules : Slice Wired) (es : vf_engine.Experiments)
    (start : vf_engine.Folded) (hfresh : start.decision.engagement = none)
    (hempty : es.exposed.length = 0) :
    vf_engine.fold_fast rules es start ⦃ r =>
      absState r.2 r.1.decision r.1.terminal =
          foldFast (absApplies es.on.val) (rules.val.map absRow)
            (absState es start.decision start.terminal) ∧
        r.2.on = es.on ⦄ := by
  have hlen : rules.length ≤ Usize.max := by scalar_tac
  apply fold_fast_refines
  · simp [engLen, absDecision, hfresh, hlen]
  · simp [hempty, hlen]

/-- `Decision::finish` refines the model's. -/
theorem finish_refines (d : vf_engine.Decision) :
    vf_engine.Decision.finish d ⦃ v => absVerdict v = (absDecision d).finish ⦄ := by
  simp [vf_engine.Decision.finish, WP.spec_ok, absVerdict, absDecision, Decision.finish]

end VfEngine
