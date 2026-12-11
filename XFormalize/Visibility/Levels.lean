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

/-- Every rule of `TIMELINE_HOME`, user and post. -/
def timelineHomeAll : List RuleSpec := timelineHomeUser ++ timelineHomePost

/-- In `levels.rs`, `TIMELINE_HOME_RECOMMENDATIONS` is `TIMELINE_HOME` with
only drops added, in both the user and the post list, and `TIMELINE_HOME` has
none of the added rules. -/
theorem timelineHome_extendsByDrops :
    extendsByDrops timelineHomeAll timelineHomeUser timelineHomeRecommendationsUser = true ∧
      extendsByDrops timelineHomeAll timelineHomePost timelineHomeRecommendationsPost = true := by
  decide

variable {P : Payloads} {Leaf : Type}

/-- **Recommendations are only ever stricter, for X's rules.** Interpret every
rule of `levels.rs` in one request: user rules through `instU`, post rules
through `instP`, each respecting action kinds. Then a post from an account the
viewer doesn't follow either gets exactly the verdict it would get in the
level For You uses for accounts you follow (`TIMELINE_HOME`), or is withheld by a drop rule that
`TIMELINE_HOME_RECOMMENDATIONS` adds and `TIMELINE_HOME` does not have. -/
theorem timelineHomeRecommendations_stricter (instU instP : RuleSpec → Row P Leaf)
    (hU : RespectsKinds instU) (hP : RespectsKinds instP) (applies : Nat → Bool)
    (hasMustHave : Hydrators → Bool) (failedH failedR : Hydrators) :
    let vh := (evaluateFast applies hasMustHave failedH
      (timelineHomeUser.map instU) (timelineHomePost.map instP)).verdict
    let vr := (evaluateFast applies hasMustHave failedR
      (timelineHomeRecommendationsUser.map instU) (timelineHomeRecommendationsPost.map instP)).verdict
    vr = vh ∨
      (∃ s ∈ timelineHomeRecommendationsUser, s ∉ timelineHomeAll ∧ s.kind = .drop ∧
        ∃ w, vr = .withheld ⟨w, (instU s).id, (instU s).name⟩) ∨
      (∃ s ∈ timelineHomeRecommendationsPost, s ∉ timelineHomeAll ∧ s.kind = .drop ∧
        ∃ w, vr = .withheld ⟨w, (instP s).id, (instP s).name⟩) := by
  intro vh vr
  let E : Row P Leaf → Prop := fun r =>
    (∃ s ∈ timelineHomeRecommendationsUser, s ∉ timelineHomeAll ∧ s.kind = .drop ∧ r = instU s) ∨
      (∃ s ∈ timelineHomeRecommendationsPost, s ∉ timelineHomeAll ∧ s.kind = .drop ∧ r = instP s)
  have hu := extendsByDrops_sound (E := E) hU _ _
    (fun s hs hk ho => Or.inl ⟨s, hs, ho, hk, rfl⟩) timelineHome_extendsByDrops.1
  have hp := extendsByDrops_sound (E := E) hP _ _
    (fun s hs hk ho => Or.inr ⟨s, hs, ho, hk, rfl⟩) timelineHome_extendsByDrops.2
  rcases recommendationsStricter E applies hasMustHave failedH failedR _ _ _ _ hu hp with
    h | ⟨r, -, hE, -, w, hw⟩
  · exact Or.inl h
  · rcases hE with ⟨s, hs, ho, hk, rfl⟩ | ⟨s, hs, ho, hk, rfl⟩
    · exact Or.inr (Or.inl ⟨s, hs, ho, hk, w, hw⟩)
    · exact Or.inr (Or.inr ⟨s, hs, ho, hk, w, hw⟩)

end XFormalize.Visibility
