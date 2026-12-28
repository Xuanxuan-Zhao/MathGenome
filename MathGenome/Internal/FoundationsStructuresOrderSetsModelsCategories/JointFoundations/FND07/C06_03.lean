import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LawsonT1
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.LawsonLimit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.BpiPowerset
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C06_03

namespace JointFoundations.FND07

universe u

/-- BPI gives a finer ultrafilter. Its Lawson limit is a cluster point
of the original proper filter, proving compactness. -/
theorem lawsonCompact (bpi : BPI.{u}) (L : Type u) [CompleteLattice L] :
    @CompactSpace L (Topology.lawson L) := by
  let := Topology.lawson L
  refine ⟨?_⟩
  intro F hF _
  obtain ⟨U, hU⟩ := extendFilter bpi F hF
  exact ⟨sSup {a : L | principalUpper a ∈ U}, Set.mem_univ _,
    Filter.neBot_of_le (le_inf (lawsonLimit U).2.2 hU)⟩

/-- FND07-C06-03. Only the compactness clause uses BPI. -/
theorem lowerLawsonAndCompactness :
    Specs.JointFoundations.FND07.lowerLawsonAndCompactness.{u} :=
  ⟨lower_lawson_equations, lawsonT1, lawsonCompact⟩

end JointFoundations.FND07
