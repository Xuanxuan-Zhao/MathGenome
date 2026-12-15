import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import Mathlib.Topology.MetricSpace.ProperSpace

open Filter Topology

namespace Specs.Geo05

universe u v

/-- Pairwise realizations used in the proof of C03.04. Each closed ball is
compared to the full opposite image, at an error uniform on the ball. -/
def exists_pointed_pair_realizations : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] (o : ∀ i, X i) (p : Y),
    PointedApproxConverges X Y o p →
      ∃ (Z : ℕ → Type (max u v)) (m : ∀ i, MetricSpace (Z i))
        (f : ∀ i, X i → Z i) (g : ∀ i, Y → Z i),
        letI : ∀ i, MetricSpace (Z i) := m
        (∀ i, Isometry (f i)) ∧ (∀ i, Isometry (g i)) ∧
        Tendsto (fun i => dist (f i (o i)) (g i p)) atTop (𝓝 0) ∧
        ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ →
          ∀ᶠ i in atTop,
            (∀ x ∈ Metric.closedBall (o i) R, ∃ y, dist (f i x) (g i y) < δ) ∧
            (∀ y ∈ Metric.closedBall p R, ∃ x, dist (g i y) (f i x) < δ)

end Specs.Geo05
