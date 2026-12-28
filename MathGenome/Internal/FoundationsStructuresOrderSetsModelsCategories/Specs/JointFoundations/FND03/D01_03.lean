import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stationary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImagStationary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.SimpleLaws

namespace Specs.JointFoundations.FND03
universe u v w t

/-- FND03-D01-03. The first two clauses concern stable theories.
Kim's lemma uses uniform finite inconsistency on a Morley sequence.
The remaining laws use the ambient size for extraction (paper L10125–27). -/
def stationarityAndKim_type : Prop :=
  modelStationarity_type.{u,v,w,t} ∧
  Imaginary.Transfer.imagStationary_type.{u,v,w,t} ∧
  kimLemma_type.{u,v} ∧
  forks_iff_divides_type.{u,t} ∧
  typeForks_iff_divides_type.{u,t} ∧
  independent_symm_type.{u} ∧
  independent_trans_type.{u,t} ∧
  localCharacter_type.{u}

end Specs.JointFoundations.FND03
