import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0302
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry

set_option autoImplicit false

namespace Geo0701.C0302

universe u

/-- C03.02, forward direction. -/
theorem completeLocalIsometry : Geo0701Specs.C0302.completeLocalIsometryType.{u} :=
  P202.Geometry.CompleteLocalIsometry.complete_local_isometry

/-- C03.02, converse. -/
theorem coveringComplete : Geo0701Specs.C0302.coveringCompleteType.{u} :=
  P202.Geometry.CompleteLocalIsometry.covering_complete

end Geo0701.C0302
