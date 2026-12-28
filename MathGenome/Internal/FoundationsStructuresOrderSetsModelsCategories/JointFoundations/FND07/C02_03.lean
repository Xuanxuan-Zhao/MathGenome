import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C02_03

universe u

namespace JointFoundations.FND07

abbrev ModularLaw (L : Type u) [Lattice L] [Nonempty L] : Prop :=
  Specs.JointFoundations.FND07.ModularLaw L

theorem modularLaw_iff_isModularLattice (L : Type u) [Lattice L] [Nonempty L] :
    ModularLaw L ↔ IsModularLattice L := by
  constructor
  · intro h
    exact ⟨fun {a} b {z} haz => (h a b z haz).ge⟩
  · intro h a b z haz
    exact (sup_inf_assoc_of_le b haz).symm

theorem modularLaw_iff_intervalTransposition (L : Type u) [Lattice L] [Nonempty L] :
    ModularLaw L ↔
      ∀ a b : L, ∃ e : Set.Icc (a ⊓ b) b ≃o Set.Icc a (a ⊔ b),
        (∀ x, (e x).val = a ⊔ x.val) ∧ (∀ y, (e.symm y).val = b ⊓ y.val) := by
  constructor
  · intro h a b
    let _ := (modularLaw_iff_isModularLattice L).mp h
    refine ⟨infIccOrderIsoIccSup' a b, fun x => ?_, fun y => ?_⟩
    · exact sup_comm x.val a
    · rfl
  · intro h a b z haz
    obtain ⟨e, he, hi⟩ := h a b
    let y : Set.Icc a (a ⊔ b) :=
      ⟨(a ⊔ b) ⊓ z, le_inf le_sup_left haz, inf_le_left⟩
    have hy := he (e.symm y)
    rw [e.apply_symm_apply, hi] at hy
    change (a ⊔ b) ⊓ z = a ⊔ (b ⊓ ((a ⊔ b) ⊓ z)) at hy
    rw [← inf_assoc, inf_eq_left.mpr (le_sup_right : b ≤ a ⊔ b)] at hy
    exact hy.symm

theorem modularLaw_of_distribLattice (L : Type u) [DistribLattice L] [Nonempty L] :
    ModularLaw L := by
  intro a b z haz
  rw [inf_sup_right, inf_eq_left.mpr haz]

end JointFoundations.FND07
