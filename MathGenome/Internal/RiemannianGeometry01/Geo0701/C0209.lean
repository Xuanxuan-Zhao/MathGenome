import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0209
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.NoInteriorConjugate

set_option autoImplicit false

namespace Geo0701.C0209

universe u

/-- A length-minimizing affine geodesic has no interior conjugate parameter. -/
theorem no_interior_conjugate : Geo0701Specs.C0209.no_interior_conjugateType.{u} := by
  intro n M inst S g C hC R hR a b γ hγ hmin c hac hcb
  exact @P202.Geometry.NoInteriorConjugate.no_interior_conjugate.{u}
    n M inst S g C hC R hR a b γ (lt_trans hac hcb) hγ hmin c hac hcb

end Geo0701.C0209
