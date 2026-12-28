import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C02_03
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.C02_04
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.Diamond
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C02_05

universe u

namespace JointFoundations.FND07

open Specs.JointFoundations.FND07 (IsPentagon DiamondTable)

theorem distributive_laws_iff (L : Type u) [Lattice L] [Nonempty L] :
    (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ↔
    (∀ x y z : L, x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)) := by
  constructor
  · intro h
    let _ : DistribLattice L := DistribLattice.ofInfSupLe fun x y z => (h x y z).le
    exact sup_inf_left
  · intro h
    let _ : DistribLattice L := { le_sup_inf := fun x y z => (h x y z).ge }
    exact inf_sup_left

theorem diamond_sublattice {L : Type u} [Lattice L] [Nonempty L] {o i a b c : L}
    (h : DiamondTable o i a b c) :
    [o, i, a, b, c].Nodup ∧
    ∀ x ∈ ({o, i, a, b, c} : Set L), ∀ y ∈ ({o, i, a, b, c} : Set L),
      x ⊓ y ∈ ({o, i, a, b, c} : Set L) ∧ x ⊔ y ∈ ({o, i, a, b, c} : Set L) := by
  obtain ⟨oi, oa, ai, ob, bi, oc, ci, ab, bc, ca, mab, mbc, mca, jab, jbc, jca⟩ := h
  constructor
  · simp [oi.ne, oa.ne, ob.ne, oc.ne, ai.ne', bi.ne', ci.ne', ab, bc, ca.symm]
  · have mba := (inf_comm b a).trans mab
    have mcb := (inf_comm c b).trans mbc
    have mac := (inf_comm a c).trans mca
    have jba := (sup_comm b a).trans jab
    have jcb := (sup_comm c b).trans jbc
    have jac := (sup_comm a c).trans jca
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro x (rfl | rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl | rfl) <;>
      simp [oi.le, oa.le, ai.le, ob.le, bi.le, oc.le, ci.le,
        mab, mbc, mca, jab, jbc, jca, mba, mcb, mac, jba, jcb, jac]

theorem distributive_iff_no_pentagon_no_diamond (L : Type u) [Lattice L] [Nonempty L] :
    (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) ↔
    (¬ ∃ o p q i r : L, IsPentagon o p q i r) ∧
    (¬ ∃ o i a b c : L, DiamondTable o i a b c) := by
  constructor
  · intro h
    constructor
    · let _ : DistribLattice L := DistribLattice.ofInfSupLe fun x y z => (h x y z).le
      exact (modular_iff_no_pentagon L).mp
        ((modularLaw_iff_isModularLattice L).mp (modularLaw_of_distribLattice L))
    · rintro ⟨o, i, a, b, c, _, oa, ai, _, _, _, _, _, _, _, mab, _, mca, _, jbc, _⟩
      have e := h a b c
      rw [jbc, inf_eq_left.mpr ai.le, mab, inf_comm a c, mca, sup_idem] at e
      exact oa.ne e.symm
  · rintro ⟨hp, hd⟩ x y z
    let _ : IsModularLattice L := (modular_iff_no_pentagon L).mpr hp
    by_contra h
    exact hd ⟨_, _, _, _, _, diamondOfFailure x y z h⟩

end JointFoundations.FND07
