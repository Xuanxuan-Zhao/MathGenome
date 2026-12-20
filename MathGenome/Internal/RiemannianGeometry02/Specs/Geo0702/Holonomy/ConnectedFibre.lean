import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Principal
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.OneSheet

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.ConnectedFibre

open SmoothManifolds.AtlasData SmoothManifolds.LieBracketData
open Specs.Geo0702.Core.Principal

universe u

/-- A smooth principal bundle with connected total space over a simply connected
smooth base has connected structure group in its given Lie group topology. -/
def ConnectedFibreType : Prop :=
  ∀ {M P G : Type u} [TopologicalSpace M] [TopologicalSpace P]
    [TopologicalSpace G] [Group G] [SimplyConnectedSpace M] [ConnectedSpace P]
    {n d : ℕ} {S : SmoothManifold n .euclidean M} {L : SmoothManifold d .euclidean G}
    {H : LieGroupStructure L}, SmoothPrincipalBundle S L H P → ConnectedSpace G

end Specs.Geo0702.Holonomy.ConnectedFibre
