import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed

open scoped NNReal

namespace Geo05

universe u v

abbrev IsPointedApproximation : Specs.Geo05.IsPointedApproximationType.{u, v} :=
  @Specs.Geo05.IsPointedApproximation

abbrev PointedApproxConverges : Specs.Geo05.PointedApproxConvergesType.{u, v} :=
  @Specs.Geo05.PointedApproxConverges

abbrev UniformLocalCovering : Specs.Geo05.UniformLocalCoveringType.{u} :=
  @Specs.Geo05.UniformLocalCovering

/-- An approximation sends the source ball into the target ball of radius `R + ε`. -/
theorem IsPointedApproximation.dist_le {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {o : X} {p : Y} {R : ℝ} {ε : ℝ≥0}
    {f : Metric.closedBall o R → Y} (hf : IsPointedApproximation o p R ε f)
    (x : Metric.closedBall o R) : dist (f x) p ≤ R + (ε : ℝ) := by
  let base : Metric.closedBall o R := ⟨o, Metric.mem_closedBall_self hf.radius_pos.le⟩
  have hbase : f base = p := hf.map_basepoint
  have herror := distortion_le_iff.mp hf.distortion_le x base
  rw [hbase] at herror
  have hx : dist x base ≤ R := Metric.mem_closedBall.mp x.property
  calc
    dist (f x) p ≤ (ε : ℝ) + dist x base := sub_le_iff_le_add.mp (abs_le.mp herror).2
    _ ≤ (ε : ℝ) + R := add_le_add_right hx _
    _ = R + (ε : ℝ) := add_comm _ _

end Geo05
