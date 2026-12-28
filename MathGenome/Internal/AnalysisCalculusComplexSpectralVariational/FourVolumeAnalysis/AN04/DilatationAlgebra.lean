import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.DilatationAlgebra
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Linarith

noncomputable section
open Complex
open scoped ComplexConjugate
namespace FourVolumeAnalysis.AN04.DilatationAlgebra

theorem decomposition (L : ℂ →L[ℝ] ℂ) (z : ℂ) :
    L z = coeffA L * z + coeffB L * conj z := by
  have hz : z = z.re • (1 : ℂ) + z.im • I := by
    simp [Complex.real_smul]
  conv_lhs => rw [hz, map_add, map_smul, map_smul]
  apply Complex.ext <;> simp [Complex.real_smul, coeffA, coeffB] <;> ring

theorem determinant (L : ℂ →L[ℝ] ℂ) :
    LinearMap.det L.toLinearMap = ‖coeffA L‖ ^ 2 - ‖coeffB L‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two, Complex.sq_norm, Complex.sq_norm]
  simp [LinearMap.toMatrix_apply, coe_basisOneI, coe_basisOneI_repr,
    normSq_apply, coeffA, coeffB]
  ring

private theorem aligned (a b : ℂ) :
    ∃ z : ℂ, z ≠ 0 ∧ ‖a * z + b * conj z‖ = (‖a‖ + ‖b‖) * ‖z‖ := by
  by_cases ha : a = 0
  · exact ⟨1, one_ne_zero, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨1, one_ne_zero, by simp [hb]⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = conj a * b :=
    ⟨_, cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)⟩
  have hn : ‖z‖ ^ 2 = ‖a‖ * ‖b‖ := by
    rw [← norm_pow, hz, norm_mul, norm_conj]
  refine ⟨z, fun h => ?_, ?_⟩
  · simp [h, ha, hb] at hz
  have hc : a * z * conj (b * conj z) = ((normSq (z ^ 2) : ℝ) : ℂ) := by
    rw [← mul_conj, map_mul, starRingEnd_self_apply]
    calc
      _ = z ^ 2 * (a * conj b) := by ring
      _ = _ := by rw [hz, map_mul, starRingEnd_self_apply]
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [Complex.sq_norm, normSq_add, hc, ofReal_re, normSq_eq_norm_sq,
    normSq_eq_norm_sq, normSq_eq_norm_sq, norm_mul, norm_mul, norm_conj, norm_pow]
  simp only [mul_pow, hn]
  ring

theorem operatorNorm (L : ℂ →L[ℝ] ℂ) : ‖L‖ = ‖coeffA L‖ + ‖coeffB L‖ := by
  apply le_antisymm
  · apply L.opNorm_le_bound (by positivity)
    intro z
    rw [decomposition, add_mul]
    exact (norm_add_le _ _).trans (by rw [norm_mul, norm_mul, norm_conj])
  · obtain ⟨z, hz, he⟩ := aligned (coeffA L) (coeffB L)
    have h := L.le_opNorm z
    rw [decomposition, he] at h
    exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

private theorem scalar_iff (a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 1 ≤ K) :
    (a + b) ^ 2 ≤ K * (a ^ 2 - b ^ 2) ↔ b ≤ (K - 1) / (K + 1) * a := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < K + 1),
    sq, sq_sub_sq, mul_comm (a + b) (a - b), ← mul_assoc]
  constructor
  · intro h
    rcases (add_nonneg ha hb).eq_or_lt with hz | hz
    · have h₁ : a = 0 := by linarith
      have h₂ : b = 0 := by linarith
      simp [h₁, h₂]
    · have := le_of_mul_le_mul_right h hz
      linarith
  · intro h
    exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg ha hb)

theorem dilatation_iff (L : ℂ →L[ℝ] ℂ) (K : ℝ) (hk : 1 ≤ K) :
    ‖L‖ ^ 2 ≤ K * LinearMap.det L.toLinearMap ↔
      ‖coeffB L‖ ≤ (K - 1) / (K + 1) * ‖coeffA L‖ := by
  rw [operatorNorm, determinant]
  exact scalar_iff _ _ _ (norm_nonneg _) (norm_nonneg _) hk

end FourVolumeAnalysis.AN04.DilatationAlgebra
