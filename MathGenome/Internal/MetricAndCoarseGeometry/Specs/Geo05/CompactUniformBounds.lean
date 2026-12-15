import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import Mathlib.Topology.MetricSpace.Bounded

open scoped NNReal

namespace Specs.Geo05

universe w u v

/-- The necessity direction of uniform compactness for compact metric spaces. -/
def compactUniformBounds : Prop :=
  ∀ {J : Type w} (X : J → Type u) [∀ j, MetricSpace (X j)]
    [∀ j, Nonempty (X j)] [∀ j, CompactSpace (X j)],
    (∀ s : ℕ → J, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type v) (_ : MetricSpace Y) (_ : CompactSpace Y), Nonempty Y ∧
        CompactApproxConverges (fun n => X (s (φ n))) Y) →
    (∃ C : ℝ, ∀ j, Metric.diam (Set.univ : Set (X j)) ≤ C) ∧
      (∀ ε : ℝ≥0, 0 < ε → ∃ k : ℕ, ∀ j, HasNet ε (Set.univ : Set (X j)) k)

end Specs.Geo05
