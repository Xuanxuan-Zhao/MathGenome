import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.LawsonT1
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.BpiPowerset

namespace Specs.JointFoundations.FND07

universe u

def lawsonCompact : Prop :=
  BPI.{u} → ∀ (L : Type u) [CompleteLattice L], @CompactSpace L (Topology.lawson L)

def lowerLawsonAndCompactness : Prop :=
  lower_lawson_equations.{u} ∧ lawsonT1.{u} ∧ lawsonCompact.{u}

end Specs.JointFoundations.FND07
