import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MonomialCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Sym.Card

namespace JointGeometry.MonomialCount

@[simp] theorem memExponentsUpTo (n d : ℕ) (a : Fin n → ℕ) :
    a ∈ exponentsUpTo n d ↔ exponentDegree a ≤ d := by
  unfold exponentsUpTo
  rw [Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  apply Finset.mem_map.mpr
  refine ⟨fun i => ⟨a i, Nat.lt_succ_of_le (le_trans ?_ h)⟩, Finset.mem_univ _, rfl⟩
  exact Finset.single_le_sum (f := a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)

@[simp] theorem memExponentsOfDegree (n d : ℕ) (a : Fin n → ℕ) :
    a ∈ exponentsOfDegree n d ↔ exponentDegree a = d := by
  simp only [exponentsOfDegree, Finset.mem_filter, memExponentsUpTo]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

theorem cardExponentsOfDegree (n d : ℕ) :
    (exponentsOfDegree n d).card = Nat.choose (n + d - 1) d := by
  let e : (exponentsOfDegree n d) ≃ Sym (Fin n) d :=
    (Equiv.subtypeEquivRight (memExponentsOfDegree n d)).trans
      (Sym.equivNatSumOfFintype (Fin n) d).symm
  simpa [Sym.card_sym_eq_choose] using Fintype.card_congr e

theorem cardExponentsOfDegreeZeroZero : (exponentsOfDegree 0 0).card = 1 := by
  simp [cardExponentsOfDegree]

theorem cardExponentsOfDegreeZeroPos (d : ℕ) (hd : 0 < d) :
    (exponentsOfDegree 0 d).card = 0 := by
  rw [cardExponentsOfDegree, Nat.zero_add]
  exact Nat.choose_eq_zero_of_lt (Nat.sub_lt hd (by decide))

private theorem exponentDegree_cons {n : ℕ} (x : ℕ) (a : Fin n → ℕ) :
    exponentDegree (Fin.cons x a) = x + exponentDegree a := by
  simp [exponentDegree, Fin.sum_univ_succ]

/-- Insert the unused degree as the first coordinate. The inverse drops that coordinate. -/
private def slackEquiv (n d : ℕ) : (exponentsUpTo n d) ≃ (exponentsOfDegree (n + 1) d) where
  toFun a := ⟨Fin.cons (d - exponentDegree a.val) a.val, by
    rw [memExponentsOfDegree, exponentDegree_cons]
    exact Nat.sub_add_cancel ((memExponentsUpTo _ _ _).mp a.property)⟩
  invFun b := ⟨Fin.tail b.val, by
    have h := (memExponentsOfDegree _ _ _).mp b.property
    rw [← Fin.cons_self_tail b.val, exponentDegree_cons] at h
    rw [memExponentsUpTo]
    exact (Nat.le_add_left _ _).trans_eq h⟩
  left_inv a := by
    apply Subtype.ext
    exact Fin.tail_cons (α := fun _ : Fin (n + 1) => ℕ) (d - exponentDegree a.val) a.val
  right_inv b := by
    have h := (memExponentsOfDegree _ _ _).mp b.property
    rw [← Fin.cons_self_tail b.val, exponentDegree_cons] at h
    apply Subtype.ext
    change Fin.cons (d - exponentDegree (Fin.tail b.val)) (Fin.tail b.val) = b.val
    have hslack : d - exponentDegree (Fin.tail b.val) = b.val 0 := by omega
    rw [hslack, Fin.cons_self_tail]

theorem cardExponentsUpTo (n d : ℕ) :
    (exponentsUpTo n d).card = Nat.choose (n + d) n := by
  have h := Fintype.card_congr (slackEquiv n d)
  rw [Fintype.card_coe, Fintype.card_coe, cardExponentsOfDegree] at h
  rw [show n + 1 + d - 1 = n + d by omega] at h
  exact h.trans Nat.choose_symm_add.symm

end JointGeometry.MonomialCount
