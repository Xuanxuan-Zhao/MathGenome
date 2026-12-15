import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Relations
import Mathlib.Topology.MetricSpace.ProperSpace

open scoped ENNReal NNReal

namespace Specs.Geo05

universe u v

abbrev IsPointedBallRelationType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y],
    X → Y → ℝ → ℝ≥0 → Set (X × Y) → Prop

/-- A relation supported on two closed outer balls and covering both closed inner balls. -/
structure IsPointedBallRelation {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (o : X) (p : Y) (R : ℝ) (ε : ℝ≥0) (S : Set (X × Y)) : Prop where
  subset_balls : S ⊆ (Metric.closedBall o R).prod (Metric.closedBall p R)
  mem_basepoints : (o, p) ∈ S
  distortion_le : Relations.relationDistortionValue S ≤ (ε : ℝ≥0∞)
  covers_left : ∀ x ∈ Metric.closedBall o (R - (ε : ℝ)), ∃ y, (x, y) ∈ S
  covers_right : ∀ y ∈ Metric.closedBall p (R - (ε : ℝ)), ∃ x, (x, y) ∈ S

abbrev IsPointedBallRelationValue : IsPointedBallRelationType.{u, v} :=
  @IsPointedBallRelation

/-- The local map and bounded-ball relation criteria of C03.04. -/
def pointedApproxConverges_iff_relations : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] (o : ∀ i, X i) (p : Y),
    PointedApproxConverges X Y o p ↔
      ∀ R : ℝ, 0 < R → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < R →
        ∀ᶠ i in Filter.atTop, ∃ S : Set (X i × Y), IsPointedBallRelation (o i) p R ε S

end Specs.Geo05
