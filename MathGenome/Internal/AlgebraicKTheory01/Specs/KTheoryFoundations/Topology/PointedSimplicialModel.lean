import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures

/-! A pointed abstract simplicial model for the realization of a simplicial set. -/

open CategoryTheory P202.Cellular
open scoped Simplicial

universe u

namespace KTheoryFoundations.TopologyPointedSimplicialModelSpec

open TopologyModelSpec

/-- The actual realization at a simplicial vertex has the pointed homotopy type
of a weak abstract simplicial realization at a barycentric vertex. -/
def pointedSimplicialModel : Prop :=
  ∀ (X : SSet.{u}) (a : X _⦋0⦌),
    ∃ (V : Type u) (K : AbstractSimplicialComplex V) (b : V)
      (hb : ({b} : Finset V) ∈ K.simplices),
      let p : K.Realization := ⟨Convexity.StdSimplex.single b, by
        simpa [Convexity.StdSimplex.single] using hb⟩
      Nonempty (BasedHomotopyEquiv (vertex a) p)

end KTheoryFoundations.TopologyPointedSimplicialModelSpec
