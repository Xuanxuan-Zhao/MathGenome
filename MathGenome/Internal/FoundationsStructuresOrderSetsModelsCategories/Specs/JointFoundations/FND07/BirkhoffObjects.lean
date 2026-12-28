import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.OrderData
import Mathlib.Order.Birkhoff

universe u
namespace Specs.JointFoundations.FND07

abbrev J (D : Type u) [SemilatticeSup D] := {j : D // SupIrred j}

def JType := ∀ (D : Type u) [SemilatticeSup D], Type u

def birkhoffLatticeType : Prop :=
  ∀ (D : Type u) [DistribLattice D] [Finite D] [Nonempty D],
    ∃ b : BoundedOrder D, letI := b
      (∀ j : D, SupIrred j ↔ j ≠ ⊥ ∧ ∀ x y : D, j = x ⊔ y → j = x ∨ j = y) ∧
      ∃ e : D ≃o Down (J D),
        (∀ a (j : J D), j ∈ e a ↔ j.val ≤ a) ∧
        (∀ A : Down (J D), IsJoin (Subtype.val '' (A : Set (J D))) (e.symm A)) ∧
        e ⊥ = ⊥ ∧ e ⊤ = ⊤ ∧
        (∀ a c, e (a ⊔ c) = e a ⊔ e c) ∧
        (∀ a c, e (a ⊓ c) = e a ⊓ e c)

def birkhoffPosetType : Prop :=
  ∀ (P : Type u) [PartialOrder P] [Finite P],
    (∀ A : Down P, SupIrred A ↔ ∃ p : P, LowerSet.Iic p = A) ∧
    ∃ e : P ≃o J (Down P), ∀ p, (e p).val = LowerSet.Iic p

end Specs.JointFoundations.FND07
