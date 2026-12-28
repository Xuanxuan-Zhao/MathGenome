import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Topology.Order.LawsonTopology

namespace Specs.JointFoundations.FND07

universe u

def scottOpen_iff : Prop :=
  ∀ {P : Type u} [PartialOrder P] (U : Set P),
    @IsOpen P (Topology.scott P Set.univ) U ↔ IsUpperSet U ∧
      ∀ D : Set P, Dir D → ∀ x : P, IsJoin D x → x ∈ U → (D ∩ U).Nonempty

def lower_eq_generateFrom : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    Topology.lower P = TopologicalSpace.generateFrom
      {U : Set P | ∃ a : P, (principalUpper a)ᶜ = U}

def lawson_eq_generateFrom : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    Topology.lawson P = TopologicalSpace.generateFrom
      ({U : Set P | ∃ a : P, (principalUpper a)ᶜ = U} ∪
       {U : Set P | @IsOpen P (Topology.scott P Set.univ) U})

end Specs.JointFoundations.FND07
