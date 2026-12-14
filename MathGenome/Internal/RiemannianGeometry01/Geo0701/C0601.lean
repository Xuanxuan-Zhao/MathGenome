import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0601
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GaussWeingarten

set_option autoImplicit false

namespace Geo0701.C0601

open P202.ConnectionData

universe u

/-- The Gauss and Weingarten decompositions for a Riemannian isometric immersion. -/
theorem gaussWeingarten : Geo0701.Specs.C0601.gaussWeingartenType.{u} := by
  intro n m a b M N _ _ S T g h F i hi C K hC hK
  exact P202.Geometry.GaussWeingarten.exists_geometry g h F i hi C K hC hK
    (P202.PullbackData.bundle (tangentBundle T) S F i.smooth)

end Geo0701.C0601
