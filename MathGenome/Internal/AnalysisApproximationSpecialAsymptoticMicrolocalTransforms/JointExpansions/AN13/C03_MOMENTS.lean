import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C03_MOMENTS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C03_PRODUCT_POLYNOMIAL
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

open MeasureTheory

namespace JointExpansions.AN13

theorem eq_of_monomial_moments (d : ℕ) (K : Set (Fin d → ℝ)) [CompactSpace K]
    (μ ν : Measure K) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.Regular] [ν.Regular]
    (hm : ∀ n : Fin d → ℕ, (∫ x : K, ∏ i, x.val i ^ n i ∂μ) =
      ∫ x : K, ∏ i, x.val i ^ n i ∂ν) : μ = ν := by
  have hint (ρ : Measure K) [IsFiniteMeasure ρ] (f : C(K, ℝ)) : Integrable f ρ :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc (ρ : Measure K) [IsFiniteMeasure ρ] :
      Continuous (fun f : C(K, ℝ) => ∫ x, f x ∂ρ) := by
    refine LipschitzWith.continuous (K := ⟨ρ.real Set.univ, measureReal_nonneg⟩) ?_
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [dist_eq_norm_sub]
    rw [← integral_sub (hint ρ f) (hint ρ g), mul_comm]
    exact norm_integral_le_of_norm_le_const
      (Filter.Eventually.of_forall fun x => (f - g).norm_coe_le_norm x)
  let z : Fin d → C(K, ℝ) := fun i =>
    ⟨fun x => x.val i, (continuous_apply i).comp continuous_subtype_val⟩
  have hd : DenseRange (MvPolynomial.aeval (R := ℝ) z) :=
    realCoordinatePolynomialsDense d K
  have heq : (fun f : C(K, ℝ) => ∫ x, f x ∂μ) = (fun f : C(K, ℝ) => ∫ x, f x ∂ν) := by
    apply hd.equalizer (hc μ) (hc ν)
    funext p
    simp only [Function.comp_apply]
    induction p using MvPolynomial.induction_on' with
    | monomial n a =>
      rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
      simp only [ContinuousMap.mul_apply, algebraMap_apply, smul_eq_mul,
        mul_one, ContinuousMap.prod_apply, ContinuousMap.pow_apply, integral_const_mul]
      exact congrArg (a * ·) (hm n)
    | add p q hp hq =>
      simp only [map_add, ContinuousMap.add_apply]
      rw [integral_add (hint μ _) (hint μ _),
        integral_add (hint ν _) (hint ν _), hp, hq]
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact congrFun heq f.toContinuousMap

end JointExpansions.AN13
