import XFormalize.Visibility.Claims

/-!
# Every fallback is reported

Proof of `FailOpenReported`. Each rule that papers over a failed hydrator
with its default adds that hydrator to `Decision.defaults` and to its trace
row in the same step. When the post is shown, `relied_on_by` keeps every
bucket, so the evaluation's fail-open defaults are exactly the union of the
trace rows'.
-/

namespace XFormalize.Visibility

variable {P : Payloads} {Leaf : Type}

theorem Defaults.all_admit (d : Defaults) (b : Bucket) (x : Hydrators) :
    (d.admit b x).all = d.all ||| x := by
  cases b <;> simp only [Defaults.admit, Defaults.all] <;> ac_rfl

/-- `step` records exactly the hydrators it reports as read. -/
theorem Decision.step_defaults (d : Decision P) (id : Nat) (name : String) (kind : ActionKind)
    (truth : Truth) (c : Option (Contribution P)) :
    (d.step id name kind truth c).decision.defaults =
      d.defaults.admit kind.bucket (d.step id name kind truth c).reads := by
  unfold Decision.step
  dsimp only
  repeat' split
  all_goals rfl

theorem advance_defaults (applies : Nat → Bool) (r : Row P Leaf) (truth : Truth)
    (c : Option (Contribution P)) (s : Folded P) :
    (advance applies r truth c s).1.decision.defaults.all =
      s.decision.defaults.all ||| (advance applies r truth c s).2.2 := by
  unfold advance
  cases r.experiment with
  | none =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [Decision.step_defaults, Defaults.all_admit]
  | some e =>
    cases ha : applies e
    · simp [ha]
    · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Decision.step_defaults, Defaults.all_admit]

theorem foldl_traceDefaults (rows : List TraceRow) (acc : Hydrators) :
    rows.foldl (fun a row => a ||| row.defaultsAdmitted) acc = acc ||| traceDefaults rows := by
  induction rows generalizing acc with
  | nil => simp [traceDefaults]
  | cons row rows ih =>
    simp only [traceDefaults, List.foldl] at ih ⊢
    rw [ih (acc ||| row.defaultsAdmitted), ih (0 ||| row.defaultsAdmitted)]
    simp [Nat.or_assoc]

theorem traceDefaults_cons (row : TraceRow) (rows : List TraceRow) :
    traceDefaults (row :: rows) = row.defaultsAdmitted ||| traceDefaults rows := by
  simp only [traceDefaults, List.foldl]
  rw [foldl_traceDefaults]
  simp [traceDefaults]

theorem traceDefaults_append (a b : List TraceRow) :
    traceDefaults (a ++ b) = traceDefaults a ||| traceDefaults b := by
  simp only [traceDefaults, List.foldl_append]
  rw [foldl_traceDefaults]
  rfl

/-- Through the whole trace fold, the decision's defaults grow by exactly the
union of the emitted rows'. -/
theorem foldTotal_defaults (applies : Nat → Bool) (rs : List (Row P Leaf)) (s : Folded P) :
    (foldTotal applies rs s).1.decision.defaults.all =
      s.decision.defaults.all ||| traceDefaults (foldTotal applies rs s).2 := by
  induction rs generalizing s with
  | nil => simp [foldTotal, traceDefaults]
  | cons r rs ih =>
    by_cases ht : s.terminal.isSome
    · simp only [foldTotal, ht, ↓reduceIte, traceDefaults_cons, Nat.zero_or]
      exact ih s
    · have ht' : s.terminal.isSome = false := by simpa using ht
      simp only [foldTotal, ht', Bool.false_eq_true, ↓reduceIte, traceDefaults_cons]
      rw [ih, advance_defaults, Nat.or_assoc]

theorem finish_verdict (hasMustHave : Hydrators → Bool) (failed : Hydrators) (s : Folded P) :
    (finish hasMustHave failed s).verdict = s.terminal.getD s.decision.finish := by
  unfold finish
  split <;> rfl

theorem finish_failOpenDefaults (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (s : Folded P) :
    (finish hasMustHave failed s).failOpenDefaults =
      (s.decision.defaults.reliedOnBy (s.terminal.getD s.decision.finish)).all := by
  unfold finish
  split <;> rfl

/-- **Every fallback is reported.** -/
theorem failOpenReported : FailOpenReported (P := P) (Leaf := Leaf) := by
  intro applies hasMustHave failed user post e hshown
  obtain ⟨li, m, en, hv⟩ := hshown
  simp only [e, evaluateTotal, finish_verdict] at hv
  simp only [e, evaluateTotal, finish_failOpenDefaults, hv, Defaults.reliedOnBy]
  rw [foldTotal_defaults, foldTotal_defaults, traceDefaults_append]
  simp [Defaults.all]

end XFormalize.Visibility
