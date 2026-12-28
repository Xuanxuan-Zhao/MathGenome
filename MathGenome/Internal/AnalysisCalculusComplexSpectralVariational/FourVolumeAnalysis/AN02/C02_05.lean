import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C02_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.CurveTaylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Set Specs.D04.C03.HigherInterfaces.Model

namespace FourVolumeAnalysis.AN02

private theorem weightedNormBound {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (v : ℝ → F) (C : ℝ) (hv : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ C) :
    ‖(k.factorial : ℝ)⁻¹ • (∫ t in (0 : ℝ)..1, (1-t)^k • v t)‖ ≤
      C / ((k+1).factorial : ℝ) := by
  have hmajor : Continuous (fun t : ℝ => (1-t)^k * C) :=
    ((continuous_const.sub continuous_id).pow k).mul continuous_const
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)]
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      (hmajor.intervalIntegrable 0 1)) (by positivity)) ?_
  · refine Filter.Eventually.of_forall fun t ht => ?_
    have hw := pow_nonneg (sub_nonneg.mpr ht.2) k
    rw [norm_smul, Real.norm_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (hv t ⟨ht.1.le, ht.2⟩) hw
  · rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^k) 1,
      sub_self, sub_zero, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero k),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
    exact le_of_eq (by ring)

theorem segmentTaylor :
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (U : Set E) (f : E → F) (x h : E),
    IsOpen U → ContDiffOn ℝ (↑(k+1 : ℕ)) f U →
    (∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ U) →
    f (x+h) - taylorPolynomial k f x h =
      (k.factorial : ℝ)⁻¹ • (∫ t in (0 : ℝ)..1, (1-t)^k •
        differentialDiagonal (higherDifferential (k+1) f (x + t • h)) h) ∧
    ∀ M : ℝ, (∀ t ∈ Icc (0 : ℝ) 1, ‖higherDifferential (k+1) f (x + t • h)‖ ≤ M) →
      ‖f (x+h) - taylorPolynomial k f x h‖ ≤ M * ‖h‖^(k+1) / ((k+1).factorial : ℝ) := by
  intro E F _ _ _ _ _ k U f x h hU hf hs
  let g := fun (j : ℕ) (t : ℝ) =>
    differentialDiagonal (higherDifferential j f (x + t • h)) h
  have hc (j : ℕ) (hj : j ≤ k+1) : ContinuousOn (g j) (Icc 0 1) := by
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => E) F (fun _ => h)
    have hl : Continuous (fun t : ℝ => x + t • h) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact ev.continuous.comp_continuousOn
      ((((finite_regularity _ U f hU).mp hf).1 j hj).comp hl.continuousOn hs)
  have hd (j : ℕ) (hj : j ≤ k) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (g j) (g (j+1) t) t :=
    D04.differentialDiagonal_line_hasDerivAt j U f x h t
      (D04.timesDifferentiableAt_of_le (Nat.succ_le_succ hj) U f _
        (finite_pointwise (k+1) U f hU hf _ (hs t ⟨ht.1.le, ht.2.le⟩)))
  have eq : f (x+h) - taylorPolynomial k f x h =
      (k.factorial : ℝ)⁻¹ • (∫ t in (0 : ℝ)..1, (1-t)^k • g (k+1) t) := by
    simpa only [g, one_smul, zero_smul, add_zero, taylorPolynomial, differentialDiagonal, higher_zero] using
      curveTaylor k g hc hd
  refine ⟨eq, fun M hM => ?_⟩
  rw [eq]
  apply weightedNormBound
  intro t ht
  exact (diagonal_bound (higherDifferential (k+1) f (x + t • h)) h).trans
    (mul_le_mul_of_nonneg_right (hM t ht) (by positivity))

end FourVolumeAnalysis.AN02
