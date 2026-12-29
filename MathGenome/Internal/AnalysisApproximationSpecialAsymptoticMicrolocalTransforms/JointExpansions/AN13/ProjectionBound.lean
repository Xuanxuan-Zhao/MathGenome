import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.ProjectionBound

namespace JointExpansions.AN13

universe u v

/-- Lebesgue's error estimate for a bounded projection onto a subspace. -/
theorem projectionBound {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (V : Submodule 𝕜 X) (P : X →L[𝕜] X) (hP : LinearMap.IsProj V P)
    (f : X) : ‖f - P f‖ ≤ (1 + ‖P‖) * Metric.infDist f (V : Set X) := by
  have hc : 0 < 1 + ‖P‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg P)
  rw [mul_comm, ← div_le_iff₀ hc]
  apply (Metric.le_infDist ⟨0, V.zero_mem⟩).2
  intro v hv
  rw [div_le_iff₀ hc, dist_eq_norm, mul_comm, add_mul, one_mul]
  calc
    ‖f - P f‖ = ‖(f - v) - P (f - v)‖ := by
      rw [map_sub, hP.map_id v hv, sub_sub_sub_cancel_right]
    _ ≤ ‖f - v‖ + ‖P (f - v)‖ := norm_sub_le _ _
    _ ≤ ‖f - v‖ + ‖P‖ * ‖f - v‖ := add_le_add_right (P.le_opNorm _) _

end JointExpansions.AN13
