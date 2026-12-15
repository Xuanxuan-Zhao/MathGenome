import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation

open scoped ENNReal NNReal

namespace Specs.Geo05

universe u v

set_option linter.checkUnivs false

abbrev IsPointedApproximationType :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (o : X) (_p : Y) (R : ℝ) (_ε : ℝ≥0), (Metric.closedBall o R → Y) → Prop

/-- A map on the full closed source ball which preserves the basepoint and
covers the smaller target ball up to the stated error. -/
structure IsPointedApproximation {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (o : X) (p : Y) (R : ℝ) (ε : ℝ≥0) (f : Metric.closedBall o R → Y) : Prop where
  radius_pos : 0 < R
  error_pos : 0 < ε
  error_lt_radius : (ε : ℝ) < R
  map_basepoint : f ⟨o, Metric.mem_closedBall_self radius_pos.le⟩ = p
  distortion_le : distortion f ≤ (ε : ℝ≥0∞)
  denseWithin : IsDenseWithin ε (Metric.closedBall p (R - (ε : ℝ))) (Set.range f)

-- A value declaration for the binding of the structure's predicate.
abbrev IsPointedApproximationValue : IsPointedApproximationType.{u, v} :=
  @IsPointedApproximation

abbrev PointedApproxConvergesType :=
  ∀ (X : ℕ → Type u) (Y : Type v) [∀ i, MetricSpace (X i)] [MetricSpace Y],
    (∀ i, X i) → Y → Prop

/-- Pointed convergence in the local approximation convention. -/
def PointedApproxConverges : PointedApproxConvergesType.{u, v} :=
  fun _X Y _ _ o p => ∀ R : ℝ, 0 < R → ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) < R →
    ∀ᶠ i in Filter.atTop, ∃ f : Metric.closedBall (o i) R → Y,
      IsPointedApproximation (o i) p R ε f

abbrev UniformLocalCoveringType :=
  ∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)], (∀ i, X i) → Prop

/-- At every positive radius and mesh, the closed balls have internal nets
with a common cardinality bound. -/
def UniformLocalCovering : UniformLocalCoveringType.{u} :=
  fun _X _ o => ∀ R : ℝ, 0 < R → ∀ ε : ℝ≥0, 0 < ε →
    ∃ k : ℕ, ∀ i, HasNet ε (Metric.closedBall (o i) R) k

def IsPointedApproximation.dist_le : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : X} {p : Y} {R : ℝ} {ε : ℝ≥0} {f : Metric.closedBall o R → Y},
    IsPointedApproximation o p R ε f →
      ∀ x : Metric.closedBall o R, dist (f x) p ≤ R + (ε : ℝ)

end Specs.Geo05
