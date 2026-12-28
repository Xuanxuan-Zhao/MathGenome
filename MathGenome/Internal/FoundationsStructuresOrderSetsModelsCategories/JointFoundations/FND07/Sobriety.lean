import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Sobriety

namespace JointFoundations.FND07

universe u

/-- A nonempty closed set for which any two opens meeting it have intersection meeting it. -/
def IsIrreducibleClosed {X : Type u} [TopologicalSpace X] (F : Set X) : Prop :=
  IsClosed F ∧ IsIrreducible F

/-- Every irreducible closed set has a unique generic point. -/
def IsSober (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsIrreducibleClosed F → ∃! x : X, closure {x} = F

end JointFoundations.FND07
