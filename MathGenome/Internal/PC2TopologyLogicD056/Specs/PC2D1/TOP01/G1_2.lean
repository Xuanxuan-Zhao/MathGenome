import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G1_1

universe u

namespace Specs.PC2D1.TOP01

def ultraFamily_extension : Prop :=
  ∀ {X : Type u} (A : Set (Set X)), hasFIP A →
    ∃ F : Set (Set X), ultraFamily F ∧ A ⊆ F

def ultraFamily_decision : Prop :=
  ∀ {X : Type u} (F : Set (Set X)), ultraFamily F → ∀ A : Set X,
    (A ∈ F ∨ Aᶜ ∈ F) ∧ ¬ (A ∈ F ∧ Aᶜ ∈ F)

end Specs.PC2D1.TOP01
