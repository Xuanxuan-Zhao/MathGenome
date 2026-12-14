import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0101
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LengthDistance
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers

set_option autoImplicit false

namespace Geo0701.C0101

universe u

theorem tangent_norm_formula : Specs.C0101.tangent_norm_formula.{u} := by
  intro n kind M _ S g p v
  rfl

theorem metric_distance : Specs.C0101.metric_distance.{u} :=
  P202.Geometry.LengthDistance.metric_distance

theorem length_formula : Specs.C0101.length_formula.{u} :=
  ⟨P202.Geometry.MetricFoundation.speed_integrable,
    P202.Geometry.MetricFoundation.length_formula⟩

theorem lengthDistance_metric : Specs.C0101.lengthDistance_metric.{u} := by
  intro n M _ _ S g
  exact P202.Geometry.CompleteExponentialMinimizers.lengthDistance_metric g

theorem lengthDistance_continuous : Specs.C0101.lengthDistance_continuous.{u} := by
  intro n M _ _ S g
  exact P202.Geometry.CompleteExponentialMinimizers.lengthDistance_continuous g

end Geo0701.C0101
