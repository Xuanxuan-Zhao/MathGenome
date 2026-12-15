import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

/-! The flat numerical comparison and the affine comparison in the Euclidean plane. -/

set_option autoImplicit false

open unitInterval
open LinearAlgebraicGroups.Geometry (EuclideanPlane IsComparisonTriangle)

namespace Geo05.FlatBridgeSpec

universe u

/-- All side-point comparisons in one triangle agree with the affine planar formulation. -/
def upperComparison_zero_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] (T : SegmentSpec.GeodesicTriangle X),
    ComparisonSpec.upperComparison 0 T ↔
      ∀ (w : Fin 3 → EuclideanPlane), IsComparisonTriangle T.v w →
        ∀ (i j : Fin 3) (s t : I),
          dist ((T.side i).val s) ((T.side j).val t) ≤
            dist ((1 - (s : ℝ)) • w i + (s : ℝ) • w (i + 1))
                 ((1 - (t : ℝ)) • w j + (t : ℝ) • w (j + 1))

/-- The MathGenome convention adds nonemptiness to the source's CAT(0) condition. -/
def cat0_iff : Prop :=
  ∀ (X : Type u) [MetricSpace X],
    LinearAlgebraicGroups.Geometry.CAT0 X ↔ Nonempty X ∧ ComparisonSpec.cat 0 X

end Geo05.FlatBridgeSpec
