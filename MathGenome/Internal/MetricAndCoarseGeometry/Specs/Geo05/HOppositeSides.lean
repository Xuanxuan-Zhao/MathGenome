import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HShortBridge
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.SegmentLaws

/-! The triangle on opposite comparison sides in the localization argument of D02.04. -/

open Set unitInterval

namespace Geo05.HOppositeSidesSpec

open SegmentSpec HSlimSpec HSlimFunctionSpec

universe u

/-- The bridge is side zero of a triangle whose other sides are the original tails to
the third vertex. The two alternatives record the two possible assignments of the tails. -/
def exists_oppositeSidesBridge : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X], Geodesic X →
    ∀ (T : GeodesicTriangle X) (i : Fin 3) (x y : X) (ell : ℝ),
      1 ≤ ell →
      x ∈ triangleSide T i →
      y ∈ otherTriangleSides T i →
      triangleSlimness T = ell →
      Metric.infDist x (otherTriangleSides T i) = ell →
      dist x y = ell →
      (∀ t ≥ ell, slimnessFunction X t ≤ (1 / 100 : ℝ) * t) →
      ∃ (S : GeodesicTriangle X) (r : I),
        S.v 1 = y ∧ S.v 2 = T.v (i + 2) ∧
        dist (S.v 0) y ≤ 7 * ell / 3 ∧
        dist x ((S.side 0).val r) ≤ 10 * (1 / 100 : ℝ) * ell ∧
        S.perimeter ≤ T.perimeter ∧
        otherTriangleSides S 0 ⊆ otherTriangleSides T i ∧
        (∀ j : Fin 3, j ≠ i → ¬(S.v 0 ∈ triangleSide T j ∧ y ∈ triangleSide T j)) ∧
        ∃ p q : I,
          ((S.v 0 = (T.side (i + 1)).val p ∧ y = (T.side (i + 2)).val q ∧
            (∀ t : I, (S.side 1).val t = (T.side (i + 2)).val (Icc.convexComb q 0 t)) ∧
            (∀ t : I, (S.side 2).val t = (T.side (i + 1)).val (Icc.convexComb p 1 (σ t)))) ∨
           (S.v 0 = (T.side (i + 2)).val p ∧ y = (T.side (i + 1)).val q ∧
            (∀ t : I, (S.side 1).val t = (T.side (i + 1)).val (Icc.convexComb q 1 t)) ∧
            (∀ t : I, (S.side 2).val t = (T.side (i + 2)).val (Icc.convexComb p 0 (σ t)))))

end Geo05.HOppositeSidesSpec
