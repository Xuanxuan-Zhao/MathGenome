import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData
import Mathlib.Order.Filter.Ultrafilter.Defs

namespace Specs.JointFoundations.FND07

universe u

def lawsonLimit : Prop :=
  ∀ {L : Type u} [CompleteLattice L] (U : Ultrafilter L),
    let S : Set L := {a | principalUpper a ∈ U}
    Dir S ∧ (∀ F : Set L, F.Finite → F ⊆ S → sSup F ∈ S) ∧
      U.toFilter ≤ @nhds L (Topology.lawson L) (sSup S)

end Specs.JointFoundations.FND07
