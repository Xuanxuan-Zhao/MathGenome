import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Translations
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Ehrling

namespace FourVolumes.EQ01
universe u v w

/-- Ehrling's inequality for a compact inclusion followed by a continuous injection. -/
theorem ehrling {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : Type v} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {Y : Type w} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (i : X →L[ℝ] B) (j : B →L[ℝ] Y) (h : IsCompactInclusionChain i j)
    (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧ ∀ x : X,
      ‖i x‖ ≤ ε * ‖x‖ + C * ‖j (i x)‖ := by
  obtain ⟨K, hK, hsub⟩ := h.2.1.image_closedBall_subset_compact ε⁻¹
  let S := K ∩ {b : B | ‖b‖ = 1}
  have hS : IsCompact S := hK.inter_right (isClosed_eq continuous_norm continuous_const)
  have hj (b : B) (hb : b ∈ S) : 0 < ‖j b‖ := by
    apply norm_pos_iff.mpr
    intro hz
    have he : b = 0 := h.2.2 (hz.trans (map_zero j).symm)
    have hu : ‖b‖ = 1 := hb.2
    simp [he] at hu
  have hc : ContinuousOn (fun b => ‖j b‖⁻¹) S :=
    j.continuous.norm.continuousOn.inv₀ fun b hb => (hj b hb).ne'
  obtain ⟨M, hM⟩ := hS.bddAbove_image hc
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : ‖i x‖ ≤ ε * ‖x‖
  · exact hx.trans (le_add_of_nonneg_right (mul_nonneg
      (zero_le_one.trans (le_max_right _ _)) (norm_nonneg _)))
  have hlt := lt_of_not_ge hx
  have hi := lt_of_le_of_lt (mul_nonneg hε.le (norm_nonneg x)) hlt
  have hb : ‖i x‖⁻¹ • i x ∈ S := by
    constructor
    · refine hsub ⟨‖i x‖⁻¹ • x, ?_, map_smul i _ _⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg
        (inv_pos.mpr hi).le, inv_mul_le_iff₀ hi, ← div_eq_mul_inv, le_div_iff₀ hε, mul_comm]
      exact hlt.le
    · change ‖‖i x‖⁻¹ • i x‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hi).le, inv_mul_cancel₀ hi.ne']
  have hu : ‖j (‖i x‖⁻¹ • i x)‖⁻¹ ≤ max M 1 :=
    (hM (Set.mem_image_of_mem _ hb)).trans (le_max_left _ _)
  have hv := (inv_le_iff_one_le_mul₀ (hj _ hb)).mp hu
  rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hi).le,
    mul_left_comm, ← div_eq_inv_mul, one_le_div hi] at hv
  exact hv.trans (le_add_of_nonneg_left (mul_nonneg hε.le (norm_nonneg x)))

end FourVolumes.EQ01
