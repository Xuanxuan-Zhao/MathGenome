import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Peano

namespace JointFoundations.FND01

universe u

/-- A Peano system on the carrier P with zero z and successor s. -/
abbrev Peano (P : Type u) (z : P) (s : P → P) : Prop :=
  Specs.JointFoundations.FND01.Peano P z s

end JointFoundations.FND01
