import VfEngine.Post
import XFormalize.Visibility.Levels

/-!
# X's claim, about the extracted code

`timelineHomeRecommendations_stricter` is proved about the model's
`evaluateFast`. `fold_post_evaluates` shows the extracted Rust computes
`evaluateFast` when each policy's compiled guards are sound. Together: run the
extracted `fold_post` for the `TIMELINE_HOME` level and for the
recommendations level, with the same rules seeing the same request, and the
recommendations verdict either equals the `TIMELINE_HOME` verdict or withholds
the post by a drop rule that `TIMELINE_HOME` does not have.
-/

open Aeneas Aeneas.Std Result

namespace VfEngine

open XFormalize.Visibility XFormalize.Visibility.Tables

/-- **For You only drops, checked on the extracted Rust.** `instU` and
`instP` give each named rule's row in this request; the same row serves both
levels. The four policies are the extracted engine's rule lists for the two
levels, wired in `gated` order, with guards sound in this request. -/
theorem extracted_stricter (instU instP : RuleSpec → Row P Unit)
    (hU : RespectsKinds instU) (hP : RespectsKinds instP)
    (homeU homeP recU recP : vf_engine.Policy)
    (hhu : homeU.rules.val.map absRow = gated (timelineHomeUser.map instU))
    (hhp : homeP.rules.val.map absRow = gated (timelineHomePost.map instP))
    (hru : recU.rules.val.map absRow = gated (timelineHomeRecommendationsUser.map instU))
    (hrp : recP.rules.val.map absRow = gated (timelineHomeRecommendationsPost.map instP))
    (userFailed postFailed : vf_engine.Hydrators) (userFacts postFacts : U64)
    (hokHU : PolicyOk homeU userFailed userFacts) (hokHP : PolicyOk homeP postFailed postFacts)
    (hokRU : PolicyOk recU userFailed userFacts) (hokRP : PolicyOk recP postFailed postFacts)
    (es : vf_engine.Experiments) (hempty : es.exposed.length = 0)
    (hlenH : homeU.rules.length + homeP.rules.length ≤ Usize.max)
    (hlenR : recU.rules.length + recP.rules.length ≤ Usize.max) :
    vf_engine.fold_post homeU homeP es userFailed postFailed userFacts postFacts ⦃ home =>
    vf_engine.fold_post recU recP es userFailed postFailed userFacts postFacts ⦃ rec =>
      let vh := (absEvaluation home.1).verdict
      let vr := (absEvaluation rec.1).verdict
      vr = vh ∨
        (∃ s ∈ timelineHomeRecommendationsUser, s ∉ timelineHomeAll ∧ s.kind = .drop ∧
          ∃ w, vr = .withheld ⟨w, (instU s).id, (instU s).name⟩) ∨
        (∃ s ∈ timelineHomeRecommendationsPost, s ∉ timelineHomeAll ∧ s.kind = .drop ∧
          ∃ w, vr = .withheld ⟨w, (instP s).id, (instP s).name⟩) ⦄ ⦄ := by
  apply WP.spec_mono (fold_post_evaluates homeU homeP es userFailed postFailed userFacts postFacts
    hokHU hokHP _ _ hhu hhp hempty hlenH)
  intro home hhome
  apply WP.spec_mono (fold_post_evaluates recU recP es userFailed postFailed userFacts postFacts
    hokRU hokRP _ _ hru hrp hempty hlenR)
  intro rec hrec
  simp only [hhome, hrec]
  exact timelineHomeRecommendations_stricter instU instP hU hP _ _ _ _

end VfEngine
