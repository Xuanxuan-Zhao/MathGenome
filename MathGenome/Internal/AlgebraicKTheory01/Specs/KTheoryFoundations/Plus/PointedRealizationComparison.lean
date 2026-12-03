import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

open scoped Simplicial Topology

universe u v

namespace KTheoryFoundations.PointedRealizationComparisonSpec

open TopologyModelSpec

/-- A based weak equivalence between vertex-pointed realizations has a based
homotopy inverse, with the given map as its forward map. -/
def pointedRealizationComparison : Prop :=
  ∀ {X : SSet.{u}} {Y : SSet.{v}} (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (f : BasedMap (vertex x) (vertex y)), IsWeakEquivalence f.map →
      ∃ e : BasedHomotopyEquiv (vertex x) (vertex y), e.forward = f

end KTheoryFoundations.PointedRealizationComparisonSpec
