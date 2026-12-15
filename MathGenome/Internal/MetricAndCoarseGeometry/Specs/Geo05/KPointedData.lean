import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFiniteData
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed

namespace Specs.Geo05

universe u v

/-- Under pointed approximation convergence, every finite tuple in the limit
has approximating tuples with all pairwise distances converging. -/
def PointedApproxConverges.finiteDistanceApproximation : Prop :=
  ∀ {XSeq : ℕ → Type u} {X : Type v} [∀ i, MetricSpace (XSeq i)] [MetricSpace X]
    {o : ∀ i, XSeq i} {p : X},
    PointedApproxConverges XSeq X o p → FiniteDistanceApproximation XSeq X

end Specs.Geo05
