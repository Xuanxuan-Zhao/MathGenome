import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.BallReach
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith

namespace Geo05

universe u

/-- Compactness of smaller positive closed balls passes to the limiting
closed ball in a complete length space. -/
theorem isCompact_closedBall_of_forall_lt {X : Type u} [MetricSpace X] [CompleteSpace X]
    (hX : LengthSpace X) {o : X} {R : ℝ} (hR : 0 < R)
    (hcompact : ∀ r : ℝ, 0 < r → r < R → IsCompact (Metric.closedBall o r)) :
    IsCompact (Metric.closedBall o R) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, Metric.isClosed_closedBall.isComplete⟩
  refine Metric.totallyBounded_iff.mpr ?_
  intro ε hε
  let δ : ℝ := min (R / 2) (ε / 4)
  let r : ℝ := R - δ
  have hδ : 0 < δ := lt_min (half_pos hR) (by linarith)
  have hδR : δ ≤ R / 2 := min_le_left _ _
  have hδε : δ ≤ ε / 4 := min_le_right _ _
  have hr : 0 < r := by dsimp [r]; linarith
  have hrR : r < R := sub_lt_self R hδ
  obtain ⟨centers, hfinite, hcover⟩ :=
    Metric.totallyBounded_iff.mp (hcompact r hr hrR).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨centers, hfinite, ?_⟩
  intro x hx
  obtain ⟨z, hz, hzx⟩ := exists_dist_le_of_lengthSpace hX hr.le hrR.le
    (Metric.mem_closedBall'.mp hx) (show 0 < ε / 4 by linarith)
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hcover (Metric.mem_closedBall'.mpr hz))
  refine Set.mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
  have hdist : dist x y ≤ dist z x + dist z y := dist_triangle_left x y z
  have hzy' := Metric.mem_ball.mp hzy
  dsimp [r] at hzx
  linarith

end Geo05
