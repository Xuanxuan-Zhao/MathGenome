import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.ScaleData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.RealMethod

noncomputable section
namespace JointExpansions.AN13

abbrev kFunctional : RealMethodSpec.kFunctionalType := @RealMethodSpec.kFunctional

abbrev realMethodTerm : RealMethodSpec.realMethodTermType := @RealMethodSpec.realMethodTerm

abbrev realMethodNorm : RealMethodSpec.realMethodNormType := @RealMethodSpec.realMethodNorm

abbrev realMethodSpace : RealMethodSpec.realMethodSpaceType := @RealMethodSpec.realMethodSpace

abbrev realMethodAll : RealMethodSpec.realMethodAllType := @RealMethodSpec.realMethodAll

variable {𝕜 : Type*} [RCLike 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (i : InterpolationInclusion 𝕜 Y X) (f : X) {t : ℝ}

theorem kFunctional_nonneg (ht : 0 ≤ t) : 0 ≤ kFunctional i f t :=
  le_ciInf fun y => add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg y))

theorem kFunctional_le_cost (ht : 0 ≤ t) (y : Y) :
    kFunctional i f t ≤ ‖f - i.val y‖ + t * ‖y‖ := by
  apply ciInf_le _ y
  exact ⟨0, by rintro _ ⟨z, rfl⟩; exact add_nonneg (norm_nonneg _) (mul_nonneg ht (norm_nonneg z))⟩

@[simp] theorem mem_realMethodSpace (θ : InterpolationTheta) (q : ScaleExponent) :
    f ∈ realMethodSpace i θ q ↔ realMethodNorm i θ q f < ⊤ := Iff.rfl

end JointExpansions.AN13
