import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_CONSTRAINT_LIFT
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.EquationRange
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.ApproxEquations

namespace JointAnalysis.AN08
universe u v

/-- Lift the finite system by correcting an approximate solution within the range. -/
theorem constraintLift : Spec.constraintLift.{u,v} := by
  intro 𝕜 X _ _ _ N m s A f y b M ξ hξ hy hb ρ hρ
  obtain ⟨L, hL, hc, Q, hQ⟩ := equationRange (Matrix.of A) f
  -- A negative M is possible only if there are no coordinates.
  have hw := ApproxEquations.mem_closure 𝕜 X N m s A f y b (max M 0)
    (le_max_right _ _) ξ (fun j => (hξ j).trans (le_max_left _ _)) hy hb L hL
  have hr : (y, b) ∈ L.range :=
    closure_minimal (Set.image_subset_range _ _) hc hw
  have hp : 0 < 1 + ‖Q‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg Q)
  obtain ⟨_, ⟨z, hz, rfl⟩, hd⟩ :=
    Metric.mem_closure_iff.mp hw (ρ / (1 + ‖Q‖)) (div_pos hρ hp)
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  let d : L.range := ⟨(y, b) - L z, L.range.sub_mem hr ⟨z, rfl⟩⟩
  have hd' : ‖d‖ < ρ / (1 + ‖Q‖) := by
    rw [dist_eq_norm] at hd
    exact hd
  have hcorr : ‖Q d‖ ≤ ρ := calc
    _ ≤ ‖Q‖ * ‖d‖ := Q.le_opNorm d
    _ ≤ ‖d‖ * (1 + ‖Q‖) := by
      rw [mul_comm ‖Q‖]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg d)
    _ ≤ ρ := ((lt_div_iff₀ hp).mp hd').le
  have he : L (z + Q d) = (y, b) := by
    rw [map_add, hQ]
    rw [add_comm]
    exact sub_add_cancel _ _
  rw [hL] at he
  refine ⟨z + Q d, ?_, congrFun (congrArg Prod.fst he), congrFun (congrArg Prod.snd he)⟩
  intro j
  have hM : 0 ≤ M := (norm_nonneg (ξ j)).trans (hξ j)
  rw [max_eq_left hM] at hz
  exact (norm_le_pi_norm _ j).trans ((norm_add_le _ _).trans (add_le_add hz hcorr))

end JointAnalysis.AN08
