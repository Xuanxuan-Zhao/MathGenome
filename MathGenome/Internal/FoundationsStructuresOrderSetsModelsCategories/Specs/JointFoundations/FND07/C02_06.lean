import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.PrimeCharacteristic

universe u
namespace Specs.JointFoundations.FND07
open OrderDual

def finitePrimeSeparationType : Prop :=
  ∀ {L : Type u} [DistribLattice L] [Finite L] [Nonempty L]
    (I : OrderIdeal L) (F : OrderFilter L),
    (∀ x : L, x ∈ I → toDual x ∉ F) →
    ∃ (J : PrimeIdeal L) (G : PrimeFilter L), I ≤ J.val ∧
      (∀ x : L, x ∈ J.val → toDual x ∉ F) ∧
      (∀ x : L, toDual x ∈ G.val ↔ x ∉ J.val)

def finitePointSeparationType : Prop :=
  ∀ {L : Type u} [DistribLattice L] [Finite L] [Nonempty L]
    (a b : L), ¬ a ≤ b →
    ∃ G : PrimeFilter L, toDual a ∈ G.val ∧ toDual b ∉ G.val ∧
      ∃ bounds : BoundedOrder L, letI := bounds;
        ∃ f : BoundedLatticeMap L Bool, f a = true ∧ f b = false ∧
          ∀ x, f x = true ↔ toDual x ∈ G.val

end Specs.JointFoundations.FND07
