import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.ScottData

namespace Specs.JointFoundations.FND07

universe u v

def dir_image_of_monotone : Prop :=
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q]
    {f : P → Q}, Monotone f → ∀ {D : Set P}, Dir D → Dir (f '' D)

def continuous_scott_iff : Prop :=
  ∀ {P : Type u} {Q : Type v} [PartialOrder P] [PartialOrder Q],
    IsDcpo P → IsDcpo Q → ∀ f : P → Q,
    @Continuous P Q (Topology.scott P Set.univ) (Topology.scott Q Set.univ) f ↔
      Monotone f ∧ ∀ D : Set P, Dir D →
        ∀ x : P, IsJoin D x → ∀ y : Q, IsJoin (f '' D) y → f x = y

end Specs.JointFoundations.FND07
