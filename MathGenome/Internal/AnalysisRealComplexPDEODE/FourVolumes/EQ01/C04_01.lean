import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.ConvolutionRules

open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Fundamental.Spec
namespace FourVolumes.EQ01.C04_01
variable {n : ℕ} {𝕜 : Type} [RCLike 𝕜]

theorem operatorConvolution (P : MvPolynomial (Fin n) 𝕜) {E F u : WholeDist n 𝕜}
    (h : IsProperConvolution E F u) :
    IsProperConvolution (Operator P E) F (Operator P u) := by
  classical
  unfold Operator
  induction P.support using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, zero_smul 𝕜 E, zero_smul 𝕜 u, add_zero] using
      (ConvolutionRules.bilinear E E F u u 0 0 h h).1
  | @insert α s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hd := ((ConvolutionRules.pair E F h.1).2 u h).2 (Finsupp.toMultiset α)
    simpa only [one_smul] using
      (ConvolutionRules.bilinear _ _ F _ _ (P.coeff α) 1 hd.1 ih).1

theorem rightInverse : Spec.rightInverse := by
  intro n 𝕜 _ P E hE F hF
  refine ⟨(ConvolutionRules.pair E F (ConvolutionRules.compact E F (.inr hF))).1, ?_⟩
  intro u hu
  have h := operatorConvolution P hu
  unfold IsFundamentalSolution at hE
  rw [hE] at h
  exact (ConvolutionRules.pair _ F h.1).1.unique h (ConvolutionRules.unit F).1

theorem homogeneousDifference : Spec.homogeneousDifference := by
  intro n 𝕜 _ P E E' h h'
  have sub (α : MultiIndex n) :
      P201.distributionDerivative α (E - E') =
      P201.distributionDerivative α E - P201.distributionDerivative α E' := by
    apply ContinuousLinearMap.ext
    intro φ
    change (-1 : 𝕜) ^ α.card • (E _ - E' _) =
      (-1 : 𝕜) ^ α.card • E _ - (-1 : 𝕜) ^ α.card • E' _
    exact smul_sub _ _ _
  calc
    Operator P (E - E') = Operator P E - Operator P E' := by
      simp only [Operator, sub, smul_sub, Finset.sum_sub_distrib]
    _ = 0 := sub_eq_zero.mpr (Eq.trans h (Eq.symm h'))

theorem smoothSolution : Spec.smoothSolution := by
  intro n 𝕜 _ P E hE f
  obtain ⟨hs,hc,h⟩ := ConvolutionRules.smooth E f
  exact ⟨hs, h, (rightInverse P E hE _ hc).2 _ h⟩

end FourVolumes.EQ01.C04_01
