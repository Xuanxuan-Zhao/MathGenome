import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0605
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0605Existence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0605Rigidity

set_option autoImplicit false

namespace Geo0702.Immersion.C0605

universe u

/-- Local isometric realization with the prescribed shape and chosen unit normal. -/
theorem local_existence : Specs.Geo0702.Immersion.C0605.LocalExistence.{u} :=
  Geo0702.Immersion.C0605Existence.local_existence

/-- One Euclidean motion compares the immersions and their chosen normals. -/
theorem uniqueness : Specs.Geo0702.Immersion.C0605.Uniqueness :=
  Geo0702.Immersion.C0605Rigidity.uniqueness

end Geo0702.Immersion.C0605
