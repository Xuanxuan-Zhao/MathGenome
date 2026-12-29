import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.C02_LEBESGUE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.AverageProjection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.DirichletLower
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.C02_FABER

namespace JointExpansions.AN13

theorem faberProjection :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (P : C(CosInterval, ℝ) →L[ℝ] C(CosInterval, ℝ)),
      LinearMap.IsProj (intervalPoly ℝ (-1) 1 n) P →
      c * Real.log ((n : ℝ) + 1) ≤ 2 * ‖P‖ + 1 := by
  obtain ⟨c, hc, h⟩ := DirichletLower.dirichletLower
  refine ⟨c, hc, fun n P hP => ?_⟩
  obtain ⟨_, _, _, _, _, _, S, hS, _, hl⟩ := h n
  apply hl.trans
  apply S.opNorm_le_bound (by positivity)
  intro f
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [← Complex.norm_real, hS]
  exact averageProjection n P hP.map_mem hP.map_id f x

theorem faberInterpolation :
    ∀ x : (n : ℕ) → Fin (n+1) → CosInterval, (∀ n, Function.Injective (x n)) →
      ∃ f : C(CosInterval, ℝ), ∀ M : ℝ, ∃ n : ℕ, M < ‖intervalInterpolant ℝ (x n) f‖ := by
  intro x hx
  by_contra h
  push Not at h
  let I := fun n => interpolationCLM ℝ (x n)
  have hI : ∀ f, ∃ M : ℝ, ∀ n, ‖I n f‖ ≤ M := by
    simpa only [I, interpolationCLM_apply] using h
  obtain ⟨K, hK⟩ := banach_steinhaus (g := I) hI
  obtain ⟨c, hc, hproj⟩ := faberProjection
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp ((2 * K + 1) / c))
  have hlarge : 2 * K + 1 < c * Real.log ((n : ℝ) + 1) := by
    rw [mul_comm c, ← div_lt_iff₀ hc, Real.lt_log_iff_exp_lt (by positivity)]
    exact hn.trans (lt_add_one _)
  have hsmall := hproj n (I n) (lebesgueInterpolation ℝ (x n) (hx n)).2.1
  linarith [hK n]

end JointExpansions.AN13
