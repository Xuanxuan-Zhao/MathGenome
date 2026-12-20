import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.SurfaceRegionConstruction
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Homology.EulerPoincare

set_option autoImplicit false

open scoped BigOperators

namespace Specs.Geo0702.Surface.C0518

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData (SmoothManifold)
open P202Specs.SurfaceRegionConstruction (RegionDecomposition componentSet)
open P202Specs.EulerPoincare (HomologyFiniteType topologicalEuler)

universe u

/-- C05.18. A single graph contains the intrinsic boundary and cuts the surface
into chartwise planar regions occupying its local sectors. The Euler sum uses
the closures of those same complementary components in the original surface. -/
def SurfaceRegionsEuler : Prop :=
  ∀ {kind : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (S : SmoothManifold 2 kind M),
    ∃ R : RegionDecomposition S,
      let D := fun j : Fin R.regionCount => closure (componentSet R.graph.carrierᶜ (R.component j))
      ∃ hS : HomologyFiniteType ℚ M,
        ∃ hD : ∀ j : Fin R.regionCount, HomologyFiniteType ℚ (D j),
          topologicalEuler M hS =
            (R.graph.vertexCount : ℤ) - (R.graph.edgeCount : ℤ) +
              ∑ j : Fin R.regionCount, topologicalEuler (D j) (hD j)

end Specs.Geo0702.Surface.C0518
