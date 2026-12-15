import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.GH
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFiniteData

namespace Specs.Geo05

universe u v

/-- Compact Gromov–Hausdorff convergence yields approximation of the distance
matrix of every finite tuple in the limit. -/
def FiniteDistanceApproximationOfCompactGH : Prop :=
  ∀ (XSeq : ℕ → Type u) [∀ i, MetricSpace (XSeq i)]
    [∀ i, CompactSpace (XSeq i)] [∀ i, Nonempty (XSeq i)]
    (X : Type v) [MetricSpace X] [CompactSpace X] [Nonempty X],
    CompactGHConverges XSeq X → FiniteDistanceApproximation XSeq X

end Specs.Geo05
