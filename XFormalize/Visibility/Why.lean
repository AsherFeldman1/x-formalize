import XFormalize.Visibility.Engine

/-!
# The "why" explanation matches the real decision

Serving evaluates rules with `NoTrace`: it stops at the first terminal verdict,
skips rules that are `False`, and short-circuits conditions. The "why" tool
re-evaluates with a tracing observer that visits every rule and every
condition node. X checks that the two agree with randomized tests
(`visibility-filtering/proptest/why_differential.rs`). Here it is proved for
every policy, context and experiment assignment.
-/

namespace XFormalize.Visibility

variable {P : Payloads} {Leaf : Type}

theorem Row.truthFast_eq_truthTotal (r : Row P Leaf) : r.truthFast = r.truthTotal := by
  simp only [Row.truthFast, Row.truthTotal, evalFast_eq_evalTotal]
  split
  · next h => rw [h]; rfl
  · rfl

theorem Defaults.admit_zero (d : Defaults) (b : Bucket) : d.admit b 0 = d := by
  cases b <;> simp [Defaults.admit]

/-- The contribution only matters when the rule resolves true and its slot is
free. -/
theorem Decision.step_congr (d : Decision P) (id : Nat) (name : String) (kind : ActionKind)
    (truth : Truth) (c₁ c₂ : Option (Contribution P))
    (h : truth.resolvesTrue = true → kind.keptBy d.filled = none → c₁ = c₂) :
    d.step id name kind truth c₁ = d.step id name kind truth c₂ := by
  unfold Decision.step
  by_cases hr : truth.resolvesTrue = true
  · cases hk : kind.keptBy d.filled with
    | none => rw [h hr hk]
    | some _ => simp [hr, hk]
  · simp [hr]

theorem advance_congr (applies : Nat → Bool) (r : Row P Leaf) (truth : Truth)
    (c₁ c₂ : Option (Contribution P)) (s : Folded P)
    (h : truth.resolvesTrue = true → r.kind.keptBy s.decision.filled = none → c₁ = c₂) :
    advance applies r truth c₁ s = advance applies r truth c₂ s := by
  unfold advance
  rw [Decision.step_congr s.decision r.id r.name r.kind truth c₁ c₂ h]

/-- Stepping a `False` rule changes nothing, which is why `NoTrace` may skip
it. -/
theorem advance_ff (applies : Nat → Bool) (r : Row P Leaf) (s : Folded P) :
    (advance applies r .ff none s).1 = s := by
  obtain ⟨d, t, ex⟩ := s
  cases hexp : r.experiment <;>
    simp [advance, Decision.step, Truth.resolvesTrue, Defaults.admit_zero,
      Effect.changesVerdict, hexp]

theorem foldFast_terminal (applies : Nat → Bool) (rs : List (Row P Leaf)) (s : Folded P)
    (h : s.terminal.isSome) : foldFast applies rs s = s := by
  cases rs <;> simp [foldFast, h]

theorem foldTotal_terminal (applies : Nat → Bool) (rs : List (Row P Leaf)) (s : Folded P)
    (h : s.terminal.isSome) : (foldTotal applies rs s).1 = s := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [foldTotal, h, ih]

/-- The trace fold ends in exactly the serving fold's state. -/
theorem foldTotal_fst (applies : Nat → Bool) (rs : List (Row P Leaf)) (s : Folded P) :
    (foldTotal applies rs s).1 = foldFast applies rs s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    by_cases ht : s.terminal.isSome
    · simp [foldTotal, foldFast, ht, foldTotal_terminal]
    · have ht' : s.terminal.isSome = false := by simpa using ht
      simp only [foldTotal, foldFast, ht', Bool.false_eq_true, ↓reduceIte,
        ← Row.truthFast_eq_truthTotal]
      by_cases hf : r.truthFast = .ff
      · simp [hf, Truth.resolvesTrue, advance_ff, ih]
      · simp only [hf, ↓reduceIte, ih]
        congr 2
        apply advance_congr
        intro hr hk
        simp [hr, hk]

/-- **The "why" explanation matches the real decision.** The tracing
evaluation behind the "why" tool returns exactly the evaluation serving
returns: same verdict, same fail-open defaults, same completeness. -/
theorem why_agrees (applies : Nat → Bool) (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (user post : List (Row P Leaf)) :
    (evaluateTotal applies hasMustHave failed user post).1 =
      evaluateFast applies hasMustHave failed user post := by
  simp only [evaluateTotal, evaluateFast, foldTotal_fst]
  split
  · next h => rw [foldFast_terminal _ _ _ h]
  · rfl

end XFormalize.Visibility
