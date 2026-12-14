import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0412
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.BonnetMyers

set_option autoImplicit false

namespace Geo0701.C0412

universe u

theorem bonnet_myers : Specs.Geo0701.C0412.bonnet_myersType.{u} :=
  P202.Geometry.BonnetMyers.bonnet_myers

theorem euclidean_line : Specs.Geo0701.C0412.euclidean_lineType :=
  P202.Geometry.BonnetMyers.euclidean_line

end Geo0701.C0412
