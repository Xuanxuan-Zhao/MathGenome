import Mathlib.Order.ModularLattice

universe u

namespace Specs.JointFoundations.FND07

def ModularLawType := ∀ (L : Type u) [Lattice L] [Nonempty L], Prop

def ModularLaw (L : Type u) [Lattice L] [Nonempty L] : Prop :=
  ∀ a b z : L, a ≤ z → a ⊔ (b ⊓ z) = (a ⊔ b) ⊓ z

def modularLaw_iff_isModularLattice : Prop :=
  ∀ (L : Type u) [Lattice L] [Nonempty L], ModularLaw L ↔ IsModularLattice L

def modularLaw_iff_intervalTransposition : Prop :=
  ∀ (L : Type u) [Lattice L] [Nonempty L], ModularLaw L ↔
    ∀ a b : L, ∃ e : Set.Icc (a ⊓ b) b ≃o Set.Icc a (a ⊔ b),
      (∀ x, (e x).val = a ⊔ x.val) ∧ (∀ y, (e.symm y).val = b ⊓ y.val)

def modularLaw_of_distribLattice : Prop :=
  ∀ (L : Type u) [DistribLattice L] [Nonempty L], ModularLaw L

end Specs.JointFoundations.FND07
