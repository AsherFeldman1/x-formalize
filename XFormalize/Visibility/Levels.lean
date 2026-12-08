import XFormalize.Visibility.Tables
import XFormalize.Visibility.Spec
import XFormalize.Visibility.Recommendations

/-!
# The theorems on X's actual rule tables

`recommendationsStricter` holds for any pair of levels related by inserted
drops. Here the generated tables of `TIMELINE_HOME` and
`TIMELINE_HOME_RECOMMENDATIONS` are checked to be so related, by running
`extendsByDrops` in the kernel. That gives the README's claim for the levels
the For You feed actually uses.
-/

namespace XFormalize.Visibility

open Tables

/-- In `levels.rs`, `TIMELINE_HOME_RECOMMENDATIONS` is `TIMELINE_HOME` with
only drops added, in both the user and the post list. -/
theorem timelineHome_extendsByDrops :
    extendsByDrops timelineHomeUser timelineHomeRecommendationsUser = true ∧
      extendsByDrops timelineHomePost timelineHomeRecommendationsPost = true := by
  decide

variable {P : Payloads} {Leaf : Type}

/-- **Recommendations are only ever stricter, for X's rules.** Interpret every
rule of `levels.rs` in one request: user rules through `instU`, post rules
through `instP`, each respecting action kinds. Then a post from an account the
viewer doesn't follow either gets exactly the verdict it would get in the
follow feed (`TIMELINE_HOME`), or is withheld by one of
`TIMELINE_HOME_RECOMMENDATIONS`'s drop rules. -/
theorem timelineHomeRecommendations_stricter (instU instP : RuleSpec → Row P Leaf)
    (hU : RespectsKinds instU) (hP : RespectsKinds instP) (applies : Nat → Bool)
    (hasMustHave : Hydrators → Bool) (failedH failedR : Hydrators) :
    let vh := (evaluateFast applies hasMustHave failedH
      (timelineHomeUser.map instU) (timelineHomePost.map instP)).verdict
    let vr := (evaluateFast applies hasMustHave failedR
      (timelineHomeRecommendationsUser.map instU) (timelineHomeRecommendationsPost.map instP)).verdict
    vr = vh ∨ ∃ r ∈ timelineHomeRecommendationsUser.map instU ++
        timelineHomeRecommendationsPost.map instP,
      r.kind = .drop ∧ ∃ w, vr = .withheld ⟨w, r.id, r.name⟩ :=
  recommendationsStricter applies hasMustHave failedH failedR _ _ _ _
    (extendsByDrops_sound hU _ _ timelineHome_extendsByDrops.1)
    (extendsByDrops_sound hP _ _ timelineHome_extendsByDrops.2)

end XFormalize.Visibility
