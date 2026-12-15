import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed

open scoped NNReal

namespace Specs.Geo05

universe u v w

/-- Finite matched landmarks covering the two balls give a pointed approximation.
The common index type permits repeated landmarks, and the landmarks are ambient points. -/
def exists_pointedApproximation_of_landmarks : Prop :=
  ∀ {X : Type u} {Y : Type v} {ι : Type w}
    [MetricSpace X] [MetricSpace Y] [Finite ι]
    {o : X} {p : Y} {R : ℝ} {ε : ℝ≥0} {h η : ℝ}
    (a : ι → X) (b : ι → Y) (base : ι),
    a base = o → b base = p →
    0 < R → 0 < ε → (ε : ℝ) < R →
    0 ≤ h → 0 ≤ η → 2 * h + η ≤ (ε : ℝ) →
    (∀ i j, |dist (b i) (b j) - dist (a i) (a j)| ≤ η) →
    (∀ x ∈ Metric.closedBall o R, ∃ i, dist x (a i) ≤ h) →
    (∀ y ∈ Metric.closedBall p (R - (ε : ℝ)), ∃ i, dist y (b i) ≤ h) →
    ∃ f : Metric.closedBall o R → Y, IsPointedApproximation o p R ε f

end Specs.Geo05
