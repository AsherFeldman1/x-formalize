import XFormalize.Visibility.Engine

/-!
# Claims

The visibility-filtering claims, stated apart from their proofs so they can
be read on their own.

* `RecommendationsStricter`: proved as `recommendationsStricter`
  (`Recommendations.lean`).
-/

namespace XFormalize.Visibility

variable {P : Payloads} {Leaf : Type}

def Evaluation.verdict : Evaluation P → Verdict P
  | .complete v _ | .incomplete v _ => v

def Evaluation.failOpenDefaults : Evaluation P → Hydrators
  | .complete _ f | .incomplete _ f => f

/-- `rec` is `home` with extra rules inserted anywhere, each a drop satisfying
`E`. Drops always complete to a withholding (`rule_spec.rs:467-469`). Shared rows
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

end XFormalize.Visibility
