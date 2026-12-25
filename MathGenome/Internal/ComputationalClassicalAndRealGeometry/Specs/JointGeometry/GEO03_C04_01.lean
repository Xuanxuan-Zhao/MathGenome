import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_01_Order
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C04_01_Metric
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Set.Basic

namespace JointGeometry

universe u

namespace CoordinateOrder.Spec

open CoordinateOrder
open CoordinateMetric (Plane ray)

/-- Incidence, strict betweenness, Pasch and conditional congruence and secants
in the ordered-field coordinate plane. -/
def incidenceOrderCongruence : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F],
    let I := incidence F
    I.HasUniqueJoins ∧ I.HasUniqueParallels ∧ (∃ a b c : Plane F, I.Triangle a b c) ∧
    (∀ a b c : Plane F, a ≠ c →
      (StrictBetween a b c ↔ ∃! t : F, 0 < t ∧ t < 1 ∧ b = interpolate a c t)) ∧
    (∀ (a b c : Plane F) (l : Line F),
      StrictBetween a b c → I.Incident a l → I.Incident c l → I.Incident b l) ∧
    (∀ (a v : Plane F), v ≠ 0 → ∀ s t r : F,
      StrictBetween (linePoint a v s) (linePoint a v t) (linePoint a v r) ↔
        (s < t ∧ t < r) ∨ (r < t ∧ t < s)) ∧
    (∀ a b c : Plane F, StrictBetween a b c ↔ StrictBetween c b a) ∧
    (∀ (l : Line F) (a b c : Plane F), I.Triangle a b c →
      ¬ I.Incident a l → ¬ I.Incident b l → ¬ I.Incident c l →
      MeetsOpenSide l a b →
      (MeetsOpenSide l a c ∧ ¬ MeetsOpenSide l b c) ∨
        (MeetsOpenSide l b c ∧ ¬ MeetsOpenSide l a c)) ∧
    (CoordinateMetric.Spec.squareRootHypothesis F →
      (∀ (A v : Plane F) (r : F), v ≠ 0 → 0 < r →
        ∃! X : Plane F, X ∈ ray A v ∧ CoordinateMetric.Spec.squaredLength (X - A) = r ^ 2) ∧
      (∀ A B C A' B' C' : Plane F, I.Triangle A B C → I.Triangle A' B' C' →
        CoordinateMetric.Spec.segmentCongruence A B A' B' →
        CoordinateMetric.Spec.segmentCongruence A C A' C' →
        CoordinateMetric.Spec.normalizedDot (B - A) (C - A) =
          CoordinateMetric.Spec.normalizedDot (B' - A') (C' - A') →
        ∃ e : Plane F ≃ₗ[F] Plane F,
          (∀ x y, CoordinateMetric.Spec.dot (e x) (e y) = CoordinateMetric.Spec.dot x y) ∧
          A' + e (A - A) = A' ∧ A' + e (B - A) = B' ∧ A' + e (C - A) = C') ∧
      (∀ (C : Plane F) (r : F) (l : Line F) (P : Plane F),
        0 < r → I.Incident P l → CoordinateMetric.Spec.squaredLength (P - C) < r ^ 2 →
        ∃ X Y : Plane F, X ≠ Y ∧ ∀ Z : Plane F,
          (I.Incident Z l ∧ CoordinateMetric.Spec.squaredLength (Z - C) = r ^ 2) ↔
            Z = X ∨ Z = Y))

end CoordinateOrder.Spec

namespace CoordinateMetric.Spec

/-- The diagonal through the center of the rational unit circle has empty intersection
with the circle. -/
def rationalDiagonalUnitCircle : Prop :=
  let O : Plane ℚ := (0, 0)
  let v : Plane ℚ := (1, 1)
  let r : ℚ := 1
  let L := affineLine O v
  let S : Set (Plane ℚ) := {X | squaredLength (X - O) = r ^ 2}
  0 < r ∧ v ≠ 0 ∧
    (∀ X : Plane ℚ, (X ∈ L ↔ X.1 = X.2) ∧
      (X ∈ L ↔ (CoordinateOrder.incidence ℚ).Incident X (.graph 1 0))) ∧
    O ∈ L ∧ squaredLength (O - O) < r ^ 2 ∧ L ∩ S = ∅

end CoordinateMetric.Spec
end JointGeometry
