import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Approximation
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH

open scoped NNReal

universe u v

namespace Specs.Geo05

/-- Uniform diameter and internal net bounds imply total boundedness in Gromov–Hausdorff space. -/
def totallyBounded_range_toGHSpace : Prop :=
  ∀ {J : Type v} (X : J → Type u) [∀ j, MetricSpace (X j)] [∀ j, CompactSpace (X j)]
    [∀ j, Nonempty (X j)],
    (∃ C : ℝ, ∀ j, Metric.diam (Set.univ : Set (X j)) ≤ C) →
    (∀ ε : ℝ≥0, 0 < ε → ∃ K : ℕ, ∀ j, HasNet ε (Set.univ : Set (X j)) K) →
    TotallyBounded (Set.range fun j => GromovHausdorff.toGHSpace (X j))

end Specs.Geo05
