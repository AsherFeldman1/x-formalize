import VfEngine.Post
import XFormalize.Visibility.Levels

/-!
# X's claim, about the extracted code

`timelineHomeRecommendations_stricter` is proved about the model's
`evaluateFast`. `fold_post_fast_evaluates` shows the extracted Rust computes
`evaluateFast`. Together: run the extracted `fold_post` for the follow feed's
level and for the recommendations level, with the same rules seeing the same
request, and the recommendations verdict either equals the follow-feed verdict
or withholds the post by a drop rule that the follow feed's level does not have.
-/

open Aeneas Aeneas.Std Result

namespace VfEngine

open XFormalize.Visibility XFormalize.Visibility.Tables

/-- **For You only drops, checked on the extracted Rust.** `instU` and
`instP` give each named rule's row in this request; the same row serves both
levels. The four slices are the extracted engine's rule lists for the two
levels, wired in `gated` order. -/
theorem extracted_stricter (instU instP : RuleSpec → Row P Unit)
    (hU : RespectsKinds instU) (hP : RespectsKinds instP)
    (homeU homeP recU recP : Slice Wired)
    (hhu : homeU.val.map absRow = gated (timelineHomeUser.map instU))
    (hhp : homeP.val.map absRow = gated (timelineHomePost.map instP))
    (hru : recU.val.map absRow = gated (timelineHomeRecommendationsUser.map instU))
    (hrp : recP.val.map absRow = gated (timelineHomeRecommendationsPost.map instP))
    (es : vf_engine.Experiments) (hempty : es.exposed.length = 0)
    (hlenH : homeU.length + homeP.length ≤ Usize.max)
    (hlenR : recU.length + recP.length ≤ Usize.max)
    (failedH failedR : vf_engine.Hydrators) :
    vf_engine.fold_post_fast homeU homeP es failedH ⦃ home =>
    vf_engine.fold_post_fast recU recP es failedR ⦃ rec =>
      let vh := (absEvaluation home.1).verdict
      let vr := (absEvaluation rec.1).verdict
      vr = vh ∨
        (∃ s ∈ timelineHomeRecommendationsUser, s ∉ timelineHomeAll ∧ s.kind = .drop ∧
          ∃ w, vr = .withheld ⟨w, (instU s).id, (instU s).name⟩) ∨
        (∃ s ∈ timelineHomeRecommendationsPost, s ∉ timelineHomeAll ∧ s.kind = .drop ∧
          ∃ w, vr = .withheld ⟨w, (instP s).id, (instP s).name⟩) ⦄ ⦄ := by
  apply WP.spec_mono (fold_post_fast_evaluates homeU homeP es failedH _ _ hhu hhp hempty hlenH)
  intro home hhome
  apply WP.spec_mono (fold_post_fast_evaluates recU recP es failedR _ _ hru hrp hempty hlenR)
  intro rec hrec
  simp only [hhome, hrec]
  exact timelineHomeRecommendations_stricter instU instP hU hP _ _ _ _

end VfEngine
