import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0303
import MathGenome.TopologyRiemannianGeometry.Topics.P202.Geometry

set_option autoImplicit false

namespace Geo0701.C0303

universe u

/-- C03.03, Killing–Hopf classification with the Riemannian universal cover
and its deck quotient. -/
theorem killingHopf : Geo0701Specs.C0303.killingHopfType.{u} :=
  P202.Geometry.KillingHopf.killingHopf.{u}

end Geo0701.C0303
