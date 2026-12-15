import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSlimFunction

/-! The short connecting segment in the localization argument of D02.04. -/

open unitInterval

namespace Geo05.HShortBridgeSpec

open SegmentSpec HSlimSpec HSlimFunctionSpec

universe u

/-- A point near the original side lies on a short bridge from `z` to a comparison side. -/
def exists_shortBridge : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], Geodesic X →
    ∀ (T : GeodesicTriangle X) (i : Fin 3) (x y : X) (ell : ℝ),
      1 ≤ ell →
      x ∈ triangleSide T i →
      y ∈ otherTriangleSides T i →
      triangleSlimness T = ell →
      Metric.infDist x (otherTriangleSides T i) = ell →
      dist x y = ell →
      (∀ t ≥ ell, slimnessFunction X t ≤ (1 / 100 : ℝ) * t) →
      ∀ (xy : GeodesicSegment x y) (s : I),
        dist x (xy.val s) = ell / 3 →
        ∃ w ∈ otherTriangleSides T i,
          dist w x ≤ 4 * ell / 3 ∧ dist w (xy.val s) ≤ 5 * ell / 3 ∧
          ∃ (zw : GeodesicSegment (xy.val s) w) (r : I),
            dist x (zw.val r) ≤ (16 / 3 : ℝ) * (1 / 100 : ℝ) * ell

end Geo05.HShortBridgeSpec
