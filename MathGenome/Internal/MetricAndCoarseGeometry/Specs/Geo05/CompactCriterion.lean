import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import Mathlib.Topology.MetricSpace.Bounded

open scoped NNReal

namespace Specs.Geo05

universe u v

/-- Uniform compactness for families of nonempty compact metric spaces (C02.01). -/
def compactCriterion : Prop :=
  ∀ {J : Type v} (X : J → Type u) [∀ j, MetricSpace (X j)]
    [∀ j, Nonempty (X j)] [∀ j, CompactSpace (X j)],
    (∀ s : ℕ → J, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (Y : Type) (_ : MetricSpace Y) (_ : CompactSpace Y), Nonempty Y ∧
        CompactApproxConverges (fun n => X (s (φ n))) Y) ↔
    (∃ C : ℝ, ∀ j, Metric.diam (Set.univ : Set (X j)) ≤ C) ∧
      (∀ ε : ℝ≥0, 0 < ε → ∃ k : ℕ, ∀ j, HasNet ε (Set.univ : Set (X j)) k)

end Specs.Geo05
