import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D01_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImagStationary
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SimpleLaws

namespace JointFoundations.FND03
universe u v w t

/-- Stationarity and Kim's lemma in their respective settings (FND03-D01-03). -/
theorem stationarityAndKim :
    Specs.JointFoundations.FND03.stationarityAndKim_type.{u,v,w,t} :=
  ⟨modelStationarity, @Imaginary.Transfer.imagStationary, @kimLemma,
    @forks_iff_divides, @typeForks_iff_divides, @independent_symm,
    @independent_trans, @localCharacter⟩

end JointFoundations.FND03
