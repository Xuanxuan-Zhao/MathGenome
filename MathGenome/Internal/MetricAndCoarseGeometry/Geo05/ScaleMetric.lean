import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ScaleMetric

namespace Geo05.Scaled

/-- The metric of the rescaled copy, with the scale and its positivity explicit. -/
@[instance_reducible]
noncomputable def metricSpace (X : Type*) [MetricSpace X] (r : ℝ) (hr : 0 < r) :
    MetricSpace (Scaled X r hr) :=
  inferInstance

/-- Distances in the rescaled copy are original distances divided by the scale. -/
theorem dist_eq {X : Type*} [MetricSpace X] {r : ℝ} {hr : 0 < r}
    (x y : Scaled X r hr) : dist x y = dist x.unscaled y.unscaled / r :=
  rfl

/-- The divided-distance formula on original points, such as a chosen basepoint. -/
@[simp]
theorem dist_equiv {X : Type*} [MetricSpace X] {r : ℝ} (hr : 0 < r)
    (x y : X) : dist (equiv X r hr x) (equiv X r hr y) = dist x y / r :=
  rfl

end Geo05.Scaled
