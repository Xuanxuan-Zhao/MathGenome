import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.Diamond

namespace JointFoundations.FND07
open Specs.JointFoundations.FND07
universe w
variable {L : Type w} [Lattice L]

private def lowerMedian (x y z : L) := x ⊓ y ⊔ y ⊓ z ⊔ z ⊓ x
private def upperMedian (x y z : L) := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)

private lemma rotateLower (x y z : L) :
    lowerMedian y z x = lowerMedian x y z := by
  unfold lowerMedian
  rw [sup_comm _ (x ⊓ y), sup_assoc]

private lemma rotateUpper (x y z : L) :
    upperMedian y z x = upperMedian x y z :=
  rotateLower (L := Lᵒᵈ) x y z

private lemma joinLower (x y z : L) : x ⊔ lowerMedian x y z = x ⊔ y ⊓ z := by
  unfold lowerMedian
  rw [← sup_assoc, ← sup_assoc, sup_inf_self, sup_eq_left.mpr
    (inf_le_right.trans le_sup_left)]

private lemma medianLe (x y z : L) : lowerMedian x y z ≤ upperMedian x y z := by
  have aux (a b c : L) : lowerMedian a b c ≤ a ⊔ b :=
    le_sup_right.trans ((joinLower a b c).le.trans (sup_le_sup_left inf_le_left _))
  refine le_inf (le_inf (aux x y z) ?_) ?_
  · rw [← rotateLower x y z]
    exact aux y z x
  · rw [rotateLower z x y]
    exact aux z x y

variable [IsModularLattice L]

private lemma meetLower (x y z : L) : x ⊓ lowerMedian x y z = x ⊓ y ⊔ x ⊓ z := by
  have h : x ⊓ y ⊔ x ⊓ z ≤ x := sup_le inf_le_left inf_le_left
  unfold lowerMedian
  rw [inf_comm z x, sup_right_comm, inf_comm x, sup_inf_assoc_of_le _ h,
    sup_eq_left.mpr (inf_le_inf_right _ inf_le_left |>.trans
      (by rw [inf_comm y x]; exact le_sup_left))]

private lemma pairLower (x y z : L) :
    (x ⊔ lowerMedian x y z) ⊓ (y ⊔ lowerMedian x y z) = lowerMedian x y z := by
  have hy : y ⊔ lowerMedian x y z = y ⊔ z ⊓ x := by
    rw [← rotateLower x y z, joinLower]
  rw [hy, joinLower, inf_comm, sup_comm y,
    sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_left),
    inf_comm y, sup_comm x, sup_inf_assoc_of_le _ inf_le_left]
  unfold lowerMedian
  ac_rfl

private lemma medianStrict (x y z : L)
    (h : x ⊓ (y ⊔ z) ≠ x ⊓ y ⊔ x ⊓ z) : lowerMedian x y z < upperMedian x y z := by
  refine lt_of_le_of_ne (medianLe x y z) fun e => h ?_
  rw [← meetLower, e]
  exact (joinLower (L := Lᵒᵈ) x y z).symm

private lemma middlePair (x y z : L) :
    let u := lowerMedian x y z
    let v := upperMedian x y z
    ((x ⊔ u) ⊓ v) ⊓ ((y ⊔ u) ⊓ v) = u ∧
    ((x ⊔ u) ⊓ v) ⊔ ((y ⊔ u) ⊓ v) = v := by
  intro u v
  have huv : u ≤ v := medianLe x y z
  constructor
  · apply le_antisymm
    · exact (inf_le_inf inf_le_left inf_le_left).trans (pairLower x y z).le
    · exact le_inf (le_inf le_sup_right huv) (le_inf le_sup_right huv)
  · rw [sup_comm x u, sup_comm y u, sup_inf_assoc_of_le _ huv, sup_inf_assoc_of_le _ huv]
    apply le_antisymm
    · exact sup_le (sup_le huv inf_le_right) (sup_le huv inf_le_right)
    · have e : (x ⊓ v) ⊔ (y ⊓ v) = v := pairLower (L := Lᵒᵈ) x y z
      exact e.ge.trans (sup_le_sup le_sup_right le_sup_right)

omit [IsModularLattice L] in
private lemma tableOfPairs {u v a b c : L} (h : u < v)
    (ab : a ⊓ b = u ∧ a ⊔ b = v) (bc : b ⊓ c = u ∧ b ⊔ c = v)
    (ca : c ⊓ a = u ∧ c ⊔ a = v) : DiamondTable u v a b c := by
  have different {p q : L} (pq : p ⊓ q = u ∧ p ⊔ q = v) : p ≠ q := by
    rintro rfl
    exact h.ne (by rw [← pq.1, ← pq.2, inf_idem, sup_idem])
  have inside {p q r : L} (pq : p ⊓ q = u ∧ p ⊔ q = v)
      (rp : r ⊓ p = u ∧ r ⊔ p = v) (ne : q ≠ r) : u < p ∧ p < v := by
    have uq : u ≤ q := pq.1.ge.trans inf_le_right
    have ur : u ≤ r := rp.1.ge.trans inf_le_left
    have qv : q ≤ v := le_sup_right.trans pq.2.le
    have rv : r ≤ v := le_sup_left.trans rp.2.le
    constructor
    · refine lt_of_le_of_ne (pq.1.ge.trans inf_le_left) fun e => ne ?_
      subst p
      exact (sup_eq_right.mpr uq).symm.trans
        (pq.2.trans (rp.2.symm.trans (sup_eq_left.mpr ur)))
    · refine lt_of_le_of_ne (le_sup_left.trans pq.2.le) fun e => ne ?_
      subst p
      exact (inf_eq_right.mpr qv).symm.trans
        (pq.1.trans (rp.1.symm.trans (inf_eq_left.mpr rv)))
  obtain ⟨ua, av⟩ := inside ab ca (different bc)
  obtain ⟨ub, bv⟩ := inside bc ab (different ca)
  obtain ⟨uc, cv⟩ := inside ca bc (different ab)
  exact ⟨h, ua, av, ub, bv, uc, cv, different ab, different bc, different ca,
    ab.1, bc.1, ca.1, ab.2, bc.2, ca.2⟩

/-- A failed meet-distributivity equation in a modular lattice gives
the explicit diamond of FND07-C02-05. -/
theorem diamondOfFailure {L : Type w} [Lattice L] [Nonempty L] [IsModularLattice L]
    (x y z : L) (h : x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z)) :
    let u := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
    let v := (x ⊔ y) ⊓ (y ⊔ z) ⊓ (z ⊔ x)
    DiamondTable u v ((x ⊔ u) ⊓ v) ((y ⊔ u) ⊓ v) ((z ⊔ u) ⊓ v) := by
  have bc := middlePair y z x
  have ca := middlePair z x y
  rw [rotateLower x y z, rotateUpper x y z] at bc
  rw [← rotateLower z x y, ← rotateUpper z x y] at ca
  exact tableOfPairs (medianStrict x y z h) (middlePair x y z) bc ca

end JointFoundations.FND07
