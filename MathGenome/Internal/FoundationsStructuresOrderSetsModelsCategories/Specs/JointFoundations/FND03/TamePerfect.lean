import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tame
import Mathlib.FieldTheory.Perfect

namespace JointFoundations.FND03.Valued.Laws
universe u

def tame_perfect : Prop :=
  ∀ {K : Type u} [Field K] {A : ValuationSubring K}, Tame A → PerfectField K

def tame_residue_perfect : Prop :=
  ∀ {K : Type u} [Field K] {A : ValuationSubring K}, Tame A → PerfectField (Residue A)

end JointFoundations.FND03.Valued.Laws
