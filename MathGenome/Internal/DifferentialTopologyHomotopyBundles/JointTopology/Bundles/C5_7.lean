import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_7
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerForm
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.C0519

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

namespace JointTopology.Bundles.GaussBonnet
universe u

/-- Evaluate the tangent Euler class using the comparison for metric
connections. Both uses of orientation and the curvature normalization
are shared with the frame-based formulation of the Euler form. -/
theorem integral : integralType.{u} :=
  Geo0702.Euler.C0519.integral_of_euler_class_comparison.{u}
    Geo0702.Euler.EulerNumber.eulerNumber.{u} EulerForm.comparison.{u,u}

end JointTopology.Bundles.GaussBonnet
