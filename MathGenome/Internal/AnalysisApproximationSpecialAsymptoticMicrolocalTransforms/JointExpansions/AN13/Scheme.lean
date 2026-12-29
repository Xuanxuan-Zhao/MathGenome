import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Scheme
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Best
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ScaleData

noncomputable section
namespace JointExpansions.AN13

abbrev Scheme (𝕜 : Type*) [RCLike 𝕜] (X : Type*) [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] := SchemeSpec.Scheme 𝕜 X

abbrev schemeError : SchemeSpec.schemeErrorType := @SchemeSpec.schemeError

abbrev errorTerm : SchemeSpec.errorTermType := @SchemeSpec.errorTerm

abbrev approximationNorm : SchemeSpec.approximationNormType := @SchemeSpec.approximationNorm

abbrev approximationSpace : SchemeSpec.approximationSpaceType := @SchemeSpec.approximationSpace

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (S : Scheme 𝕜 X) (f : X)

theorem schemeError_antitone : Antitone (fun n => schemeError S n f) := by
  intro m n h
  exact Metric.infDist_le_infDist_of_subset (S.nested h) ⟨0, S.zero_mem m⟩

theorem schemeError_le_norm (n : ℕ+) : schemeError S n f ≤ ‖f‖ := by
  rw [← dist_zero_right]
  exact Metric.infDist_le_dist_of_mem (S.zero_mem n)

end JointExpansions.AN13
