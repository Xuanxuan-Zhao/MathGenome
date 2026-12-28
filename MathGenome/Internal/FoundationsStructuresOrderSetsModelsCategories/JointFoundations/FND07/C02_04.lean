import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C02_04

universe u

namespace JointFoundations.FND07

open Specs.JointFoundations.FND07 (IsPentagon)

theorem pentagon_sublattice {L : Type u} [Lattice L] [Nonempty L] {o p q i r : L}
    (h : IsPentagon o p q i r) :
    [o, p, q, i, r].Nodup ∧
    ∀ x ∈ ({o, p, q, i, r} : Set L), ∀ y ∈ ({o, p, q, i, r} : Set L),
      x ⊓ y ∈ ({o, p, q, i, r} : Set L) ∧ x ⊔ y ∈ ({o, p, q, i, r} : Set L) := by
  obtain ⟨op, pq, qi, or', ri, mp, mq, jp, jq⟩ := h
  have oq := op.trans pq
  have pi' := pq.trans qi
  have oi := op.trans pi'
  constructor
  · have pr : p ≠ r := fun e => op.ne (mp.symm.trans (inf_eq_left.mpr e.le))
    have qr : q ≠ r := fun e => oq.ne (mq.symm.trans (inf_eq_left.mpr e.le))
    simp [op.ne, oq.ne, oi.ne, or'.ne, pq.ne, pi'.ne, pr, qi.ne, qr, ri.ne']
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have mp' := (inf_comm r p).trans mp
    have mq' := (inf_comm r q).trans mq
    have jp' := (sup_comm r p).trans jp
    have jq' := (sup_comm r q).trans jq
    rintro x (rfl | rfl | rfl | rfl | rfl) y (rfl | rfl | rfl | rfl | rfl) <;>
      simp [op.le, oq.le, oi.le, or'.le, pq.le, pi'.le, qi.le, ri.le,
        mp, mq, jp, jq, mp', mq', jp', jq']

theorem modular_iff_no_pentagon (L : Type u) [Lattice L] [Nonempty L] :
    IsModularLattice L ↔ ¬ ∃ o p q i r : L, IsPentagon o p q i r := by
  constructor
  · rintro h ⟨o, p, q, i, r, op, pq, qi, _, _, _, mq, jp, _⟩
    have e := sup_inf_assoc_of_le r pq.le
    rw [jp, inf_eq_right.mpr qi.le, inf_comm r q, mq, sup_eq_left.mpr op.le] at e
    exact pq.ne e.symm
  · intro hn
    constructor
    intro a b z az
    by_contra fail
    rw [inf_comm (a ⊔ b) z, inf_comm b z] at fail
    let o := z ⊓ b
    let p := a ⊔ o
    let i := a ⊔ b
    let q := z ⊓ i
    have oz : o ≤ z := inf_le_left
    have ob : o ≤ b := inf_le_right
    have op : o ≤ p := le_sup_right
    have ap : a ≤ p := le_sup_left
    have ai : a ≤ i := le_sup_left
    have bi : b ≤ i := le_sup_right
    have qz : q ≤ z := inf_le_left
    have qi : q ≤ i := inf_le_right
    have pz : p ≤ z := sup_le az oz
    have pi' : p ≤ i := sup_le ai (ob.trans bi)
    have pq : p < q := lt_of_le_not_ge (le_inf pz pi') fail
    have noQB : ¬ q ≤ b := fun h => pq.not_ge ((show q ≤ o from le_inf qz h).trans op)
    have noBP : ¬ b ≤ p := fun h => pq.not_ge (qi.trans (sup_le ap h))
    refine hn ⟨o, p, q, i, b, lt_of_le_not_ge op ?_, pq, lt_of_le_not_ge qi ?_,
      lt_of_le_not_ge ob ?_, lt_of_le_not_ge bi ?_, ?_, ?_, ?_, ?_⟩
    · exact fun po => noQB (qi.trans (sup_le (ap.trans (po.trans ob)) le_rfl))
    · exact fun iq => noBP ((show b ≤ o from le_inf (bi.trans (iq.trans qz)) le_rfl).trans op)
    · exact fun bo => noBP (bo.trans op)
    · exact fun ib => noQB (qi.trans ib)
    · exact le_antisymm (inf_le_inf_right _ pz) (le_inf op ob)
    · exact le_antisymm (inf_le_inf_right _ qz) (le_inf (op.trans pq.le) ob)
    · exact le_antisymm (sup_le pi' bi) (sup_le (ap.trans le_sup_left) le_sup_right)
    · exact le_antisymm (sup_le qi bi) (sup_le ((ap.trans pq.le).trans le_sup_left) le_sup_right)

end JointFoundations.FND07
