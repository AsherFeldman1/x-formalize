import XFormalize.Visibility.Engine

/-!
# Claims

The visibility-filtering claims, stated apart from their proofs so they can
be read on their own.

* `RecommendationsStricter`: proved as `recommendationsStricter`
  (`Recommendations.lean`).
* `FailOpenReported`: proved as `failOpenReported` (`FailOpen.lean`).

`why_agrees` (`Why.lean`) is stated and proved in one place.
-/

namespace XFormalize.Visibility

variable {P : Payloads} {Leaf : Type}

def Evaluation.verdict : Evaluation P → Verdict P
  | .complete v _ | .incomplete v _ => v

def Evaluation.failOpenDefaults : Evaluation P → Hydrators
  | .complete _ f | .incomplete _ f => f

/-- `rec` is `home` with extra rules inserted anywhere, each a drop satisfying
`E`. Drops always complete to a withholding (`rule_spec.rs:463`). Shared rows
are the same `Row` values, so a home rule sees the same data in both levels.
`E` records what is known about the inserted rules, such as that the home
level has no such rule. -/
inductive DropExtension (E : Row P Leaf → Prop) : List (Row P Leaf) → List (Row P Leaf) → Prop
  | nil : DropExtension E [] []
  | keep (r : Row P Leaf) {home rec : List (Row P Leaf)} :
      DropExtension E home rec → DropExtension E (r :: home) (r :: rec)
  | extra (r : Row P Leaf) {home rec : List (Row P Leaf)} :
      r.kind = .drop → (∃ w, r.complete = some (.withholding w)) → E r →
      DropExtension E home rec → DropExtension E home (r :: rec)

/-- **Recommendations are only ever stricter.** README: the rules added for
posts from accounts the viewer does not follow "can only drop … The same post
is allowed to a follower." In `rules/levels.rs`, `TIMELINE_HOME_RECOMMENDATIONS`
extends `TIMELINE_HOME`'s user and post lists with drops.

Claim: the recommendations verdict is the `TIMELINE_HOME` verdict, or the post is
withheld by one of the inserted drop rules. This must hold after `gated` re-sorts both levels by
severity. Both levels are evaluated on the same data: a rule shared by the two
lists has the same truth and contribution in each. The failed-hydrator sets may
differ, but they decide only whether the evaluation is complete, never the
verdict. -/
def RecommendationsStricter : Prop :=
  ∀ (E : Row P Leaf → Prop) (applies : Nat → Bool) (hasMustHave : Hydrators → Bool)
    (failedH failedR : Hydrators) (userH postH userR postR : List (Row P Leaf)),
    DropExtension E userH userR → DropExtension E postH postR →
    let vh := (evaluateFast applies hasMustHave failedH userH postH).verdict
    let vr := (evaluateFast applies hasMustHave failedR userR postR).verdict
    vr = vh ∨
      ∃ r ∈ userR ++ postR, E r ∧ r.kind = .drop ∧ ∃ w, vr = .withheld ⟨w, r.id, r.name⟩

/-- Bitwise OR of every trace row's admitted defaults. -/
def traceDefaults (rows : List TraceRow) : Hydrators :=
  rows.foldl (fun acc row => acc ||| row.defaultsAdmitted) 0

/-- **Every fallback is reported.** A partial evaluation yields its verdict
exactly as a complete one does (`Evaluation::verdict`,
`models/verdict.rs:385-398`), so the engine fails open when data is missing. What it promises is reporting: `fail_open_defaults`
goes to metrics (`metrics/mod.rs:292`) and the "why" tool (`why.rs:325`).

Claim: when a post is shown, the reported fail-open defaults are exactly the
hydrators whose failure some rule papered over with its default. These are
the rows the "why" trace marks. -/
def FailOpenReported : Prop :=
  ∀ (applies : Nat → Bool) (hasMustHave : Hydrators → Bool) (failed : Hydrators)
    (user post : List (Row P Leaf)),
    let e := evaluateTotal applies hasMustHave failed user post
    (∃ li m en, e.1.verdict = .shown li m en) →
    e.1.failOpenDefaults = traceDefaults e.2

end XFormalize.Visibility
