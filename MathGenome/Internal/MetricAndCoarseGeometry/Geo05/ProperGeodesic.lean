import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.LengthMidpoints
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MidpointCriteria
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-! Geodesicity of proper length spaces, used in C01.03 and C02.03. -/

namespace Geo05

universe u

/-- Properness turns approximate midpoints in a length space into exact midpoints. -/
theorem geodesic_of_proper_lengthSpace {X : Type u} [MetricSpace X] [ProperSpace X]
    (hX : LengthSpace X) : Geodesic X := by
  apply geodesic_iff_hasExactMidpoints.mpr
  intro x y
  let r := dist x y / 2
  let f := fun z : X => max (dist x z) (dist z y)
  have hf : Continuous f :=
    (continuous_const.dist continuous_id).max (continuous_id.dist continuous_const)
  obtain ⟨m, _, hm⟩ := (isCompact_closedBall x (r + 1)).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self (by dsimp [r]; positivity)⟩ hf.continuousOn
  have hle : f m ≤ r := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨z, _, hxz, hzy⟩ :=
      hasApproximateMidpoints_of_lengthSpace hX x y (min ε 1) (lt_min hε zero_lt_one)
    have hz : z ∈ Metric.closedBall x (r + 1) := by
      rw [Metric.mem_closedBall, dist_comm]
      exact hxz.trans (add_le_add_right (min_le_right ε 1) r)
    have hdist : f z ≤ r + min ε 1 := max_le hxz hzy
    exact ((isMinOn_iff.mp hm z hz).trans hdist).trans
      (add_le_add_right (min_le_left ε 1) r)
  refine ⟨m, le_rfl, ?_, ?_⟩
  · simpa only [add_zero] using (le_max_left (dist x m) (dist m y)).trans hle
  · simpa only [add_zero] using (le_max_right (dist x m) (dist m y)).trans hle

end Geo05
