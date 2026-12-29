import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_BEST_TERM
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.BasisBest
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D01_HAAR_BASIS

namespace JointExpansions.AN13
universe u v w

theorem countableBestTerm : Specs.JointExpansions.AN13.countableBestTerm.{u,v,w} := by
  intro ι 𝕂 H _ _ _ _ _ b f
  exact ⟨exists_coeffRearrangement b f, basisBest b f⟩

open Grid in
theorem haarBestTerm : Specs.JointExpansions.AN13.haarBestTerm := by
  intro d 𝕂 _
  haveI : Countable (Cube d) := by
    apply Function.Surjective.countable
      (f := fun q : Σ j, Index d j => (⟨q.1, q.2⟩ : Cube d))
    rintro ⟨j, k⟩
    exact ⟨⟨j, k⟩, rfl⟩
  obtain ⟨b, hb, _⟩ := haarBasis d 𝕂
  exact ⟨b, hb, countableBestTerm b⟩

end JointExpansions.AN13
