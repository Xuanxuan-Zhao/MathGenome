import MathGenome.TopologyRiemannianGeometry.Topics.P202.Geometry
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0211

set_option autoImplicit false

namespace Geo0701.C0211

open P202.Geometry

universe u

theorem scalarModel : Specs.C0211.scalarModelType :=
  ConstantCurvaturePolar.scalar_model

theorem normalJacobi : Specs.C0211.normalJacobiType.{u} :=
  ConstantCurvaturePolar.normal_jacobi

/-- The pullback pairing uses the polar differential, whose chart
interpretation is given by `ConstantCurvaturePolar.polar_derivative`. -/
theorem polarMetric : Specs.C0211.polarMetricType.{u} :=
  ConstantCurvaturePolar.polar_metric

theorem normalBallMetric : Specs.C0211.normalBallMetricType.{u} :=
  ConstantCurvaturePolar.normal_ball_metric

end Geo0701.C0211
