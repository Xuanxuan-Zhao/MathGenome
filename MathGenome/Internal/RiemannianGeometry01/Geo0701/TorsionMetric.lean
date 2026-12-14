import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TorsionMetric
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TorsionAndMetric

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Geo0701.TorsionMetric

open Geo0701Specs.TorsionMetric
open P202.ConnectionData

universe u v w

theorem torsion_formula : torsionFormulaType.{u} := by
  intro n a M _ S C X Y p
  exact P202.Geometry.TorsionAndMetric.torsion_apply C X Y p

theorem torsion_tensor_exists_unique : torsionTensorType.{u} :=
  P202.Geometry.TorsionAndMetric.torsion_tensor_exists_unique

theorem torsion_coordinates_smooth : torsionCoordinatesType.{u} :=
  P202.Geometry.TorsionAndMetric.tangent_tensor_coordinates_smooth

theorem metric_tensor_calculus : metricTensorType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B h C T
  exact P202.Geometry.TorsionAndMetric.metric_tensor_calculus B h C T

theorem tangent_metric_calculus : tangentMetricTensorType.{u} :=
  P202.Geometry.TorsionAndMetric.tangent_metric_calculus

theorem metric_map_product : metricMapType.{u,v,w} := by
  intro n m r a b M L _ _ S R ι E _ _ _ B h C hc F hF P
  exact P202.Geometry.TorsionAndMetric.metric_map_product B h C hc F hF P

theorem metric_curve_product_c1 : metricCurveType.{u,v,w} := by
  intro n r a M _ S ι E _ _ _ B h C hc c f g J t ht hJ hc1 hcont hf hg
  exact P202.Geometry.TorsionAndMetric.metric_curve_product_c1 B h C hc ht hJ hc1 hcont hf hg

theorem two_parameter_identity : twoParameterType.{u} :=
  P202.Geometry.TorsionAndMetric.two_parameter_identity

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem induced_metric : inducedMetricType.{u} := by
  intro n a M _ S g C
  let B := tangentBundle S
  obtain ⟨T⟩ := SmoothManifolds.BundleOperations.exists_tensor B B
  refine ⟨T, ?_⟩
  letI := T.space.topology
  let N := P202.Geometry.InducedConnections.tensorConnection B B T C C
  refine ⟨N, P202.Geometry.InducedConnections.tensorConnection_rule B B T C C, ?_⟩
  obtain ⟨D⟩ := SmoothManifolds.BundleOperations.exists_dual T.space.bundle
  refine ⟨D, ?_⟩
  letI := D.space.topology
  let K := P202.Geometry.InducedConnections.dualConnection T.space.bundle D N
  refine ⟨K, P202.Geometry.InducedConnections.dualConnection_rule T.space.bundle D N, ?_⟩
  exact ⟨P202.Geometry.TorsionAndMetric.metricSection B g T D, fun _ => rfl,
    P202.Geometry.TorsionAndMetric.metric_compatible_iff_parallel B g C T N
      (P202.Geometry.InducedConnections.tensorConnection_rule B B T C C) D K
      (P202.Geometry.InducedConnections.dualConnection_rule T.space.bundle D N)⟩

theorem canonical_metric_map_product : canonicalMetricMapType.{u,v,w} := by
  intro n m r a b M L _ _ S R ι E _ _ _ B h C hc F hF
  let P := P202.PullbackData.bundle B R F hF
  letI := P.space.topology
  obtain ⟨CP, hCP, _⟩ := P202.Geometry.ConnectionCalculus.canonical_pullback_exists_unique B C F hF
  exact ⟨CP, hCP, metric_map_product B h C hc F hF P CP hCP⟩

theorem canonical_two_parameter_identity : canonicalTwoParameterType.{u} := by
  intro n a b M L _ _ S R e he hfull C F hF
  let B := tangentBundle S
  let P := P202.PullbackData.bundle B R F hF
  letI := P.space.topology
  obtain ⟨τ, hτ, _⟩ := torsion_tensor_exists_unique C
  obtain ⟨CP, hCP, _⟩ := P202.Geometry.ConnectionCalculus.canonical_pullback_exists_unique B C F hF
  exact ⟨τ, hτ, CP, hCP, two_parameter_identity e he hfull C τ hτ F hF P CP hCP⟩

end Geo0701.TorsionMetric
