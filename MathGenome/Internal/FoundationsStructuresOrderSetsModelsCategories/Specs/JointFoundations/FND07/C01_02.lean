import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Order.UpperLower.Principal
import Mathlib.Order.Bounds.Basic

universe u v

namespace Specs.JointFoundations.FND07

def downLatticeType : Prop :=
  ∀ (P : Type u) [PartialOrder P],
    (∀ S : Set P, (∃ A : Down P, (A : Set P) = S) ↔
      ∀ ⦃p q : P⦄, q ≤ p → p ∈ S → q ∈ S) ∧
    (∀ A B : Down P, A ≤ B ↔ (A : Set P) ⊆ B) ∧
    (∀ F : Set (Down P), IsJoin F (sSup F) ∧ IsMeet F (sInf F) ∧
      (↑(sSup F) : Set P) = ⋃ A ∈ F, (A : Set P)) ∧
    (∀ F : Set (Down P), (↑(sInf F) : Set P) = ⋂ A ∈ F, (A : Set P))

def principalEmbeddingType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (p q : P),
    (LowerSet.Iic p : Set P) = principalLower p ∧
    (LowerSet.Iic p ≤ LowerSet.Iic q ↔ p ≤ q)

def principalMeetType : Prop :=
  ∀ {P : Type u} [PartialOrder P] (S : Set P) (m : P),
    IsMeet S m → IsMeet (LowerSet.Iic '' S) (LowerSet.Iic m)

def downExtensionType : Prop :=
  ∀ {P : Type u} {L : Type v} [PartialOrder P] [PartialOrder L],
    (∀ S : Set L, ∃ l, IsJoin S l) → ∀ f : P → L, Monotone f →
    ∃ g : Down P → L,
      (∀ A : Down P, IsJoin (f '' (A : Set P)) (g A)) ∧
      (∀ p, g (LowerSet.Iic p) = f p) ∧
      (∀ F : Set (Down P), IsJoin (g '' F) (g (sSup F))) ∧
      ∀ h : Down P → L, (∀ p, h (LowerSet.Iic p) = f p) →
        (∀ F : Set (Down P), IsJoin (h '' F) (h (sSup F))) → h = g

def principalJoinFailureType : Prop :=
  let S : Set (Set (Fin 2)) := {{0}, {1}}
  IsJoin S Set.univ ∧ ¬ IsJoin (LowerSet.Iic '' S) (LowerSet.Iic Set.univ)

end Specs.JointFoundations.FND07
