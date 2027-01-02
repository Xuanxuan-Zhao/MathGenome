import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedCollapse

open P202.Cellular P202Specs.Topology
namespace IndexGeometry.TOP08.FixedThomCyclesSpec
open NormalSpec FixedCollapseSpec

def exists_cocycleType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X], Finite (Σ k, Cell X k) →
    ∀ (A : Oriented X) (j k : ℕ), (∀ x, A.bundle.rank x + j = k) →
      ∃ a, ThomCocycle A j k a

end IndexGeometry.TOP08.FixedThomCyclesSpec
