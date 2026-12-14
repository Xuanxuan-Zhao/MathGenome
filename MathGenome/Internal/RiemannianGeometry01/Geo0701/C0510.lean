import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0510
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutLocusNull

set_option autoImplicit false

namespace Geo0701.C0510

universe u

/-- The cut locus of each point of a complete connected Riemannian manifold
of positive dimension has zero Riemannian volume. -/
theorem cut_locus_null : Geo0701Specs.C0510.cut_locus_nullType.{u} :=
  P202.Geometry.CutLocusNull.cut_locus_null

end Geo0701.C0510
