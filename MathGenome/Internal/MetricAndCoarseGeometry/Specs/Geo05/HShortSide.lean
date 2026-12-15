import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimFunction

/-! The short-side localization estimate (1) in D02.04. -/

namespace Geo05.HShortSideSpec

universe u

open SegmentSpec HSlimSpec HSlimFunctionSpec

def shortSide_infDist_le : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], Geodesic X →
    ∀ (T : GeodesicTriangle X) (i : Fin 3) (α scale : ℝ),
      0 < α → 0 < scale → triangleSlimness T ≤ scale + 1 →
      dist (T.v i) (T.v (i + 1)) ≤ α * scale →
      ∀ p ∈ triangleSide T i,
        Metric.infDist p (otherTriangleSides T i) ≤
          slimnessFunction X ((4 * α + 4) * scale + 6) +
          slimnessFunction X ((2 * α + 4) * scale + 6)

end Geo05.HShortSideSpec
