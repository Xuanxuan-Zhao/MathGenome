import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFiniteData

namespace Geo05

universe u v

/-- Finite tuples in `X` can be approximated by tuples in `XSeq i` with
convergence of every pairwise distance as `i` tends to infinity. -/
def FiniteDistanceApproximation (XSeq : ℕ → Type u) (X : Type v)
    [∀ i, MetricSpace (XSeq i)] [MetricSpace X] : Prop :=
  Specs.Geo05.FiniteDistanceApproximation XSeq X

end Geo05
