import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U233.Main
import MathGenome.Internal.NotesSupplements057.NotesR057.D12.U233.Reduce
import Mathlib.Algebra.BigOperators.Intervals

open D12Complex D12Complex.SymmetricCoefficientData Polynomial

namespace NotesR057.D12.U233

/-- R057-D12-233. Index the reduced fractions by the exponent of w.
Their common denominator stays nonzero throughout the ordinary finite locus. -/
theorem symmetricConverse : Specs.NotesR057.D12.U233.symmetricConverseType := by
  classical
  intro E d B hB hg
  choose P R hcop hr hval using
    fun i : ℕ => reducedCoefficient E d B hB hg (d - i) (Nat.sub_le d i)
  let s := Finset.range (d + 1)
  let D := ∏ i ∈ s, R i
  let A := fun i => if i = d then D else (∏ j ∈ s.erase i, R j) * P i
  let Q : Polynomial (Polynomial ℂ) := ∑ i ∈ s, C (A i) * X ^ i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hr i
  have lead : Q.coeff d = D := by
    simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow]
    simp [s, A]
  have deg : Q.natDegree = d := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_X_pow_le _ _).trans
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    · exact lead ▸ hD
  have hQ : Q ≠ 0 := by
    intro hz
    exact hD (lead.symm.trans (by simp [hz]))
  refine ⟨D, Q, hD, hQ, lead, deg, ?_⟩
  intro a ha
  have hn : D.eval a ≠ 0 := by
    unfold D
    rw [eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => (hval i a ha).1
  have cleared (i : ℕ) (hi : i ∈ s) :
      (A i).eval a = D.eval a * coefficient B (d-i) (sphereFinite a) := by
    by_cases hid : i = d
    · simp [A, hid, coefficient]
    have splitD : D = (∏ j ∈ s.erase i, R j) * R i :=
      (Finset.prod_erase_mul s R hi).symm
    simp only [A, ite_eq_right hid, splitD, eval_mul, mul_assoc, (hval i a ha).2]
  have fiber : Q.map (evalRingHom a) =
      C (D.eval a) * ((B (sphereFinite a)).map (fun v => X - C v)).prod := by
    rw [SymmetricCoefficients.product_expansion, (hB.2 _ ha).1,
      ← Finset.sum_range_reflect _ (d + 1)]
    simp only [Q, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow,
      map_X, coe_evalRingHom, Finset.mul_sum, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [cleared i hi, Nat.sub_sub_self hi', C_mul, mul_assoc]
  refine ⟨hn, fiber, ?_, ?_⟩
  · apply Eq.trans _ deg
    apply natDegree_map_eq_iff.mpr
    left
    rw [leadingCoeff, deg, lead]
    exact hn
  · intro v hv
    rw [fiber, eval_mul, eval_multiset_prod, Multiset.map_map]
    apply mul_eq_zero_of_right
    apply Multiset.prod_eq_zero
    exact Multiset.mem_map.mpr ⟨v, hv, by simp⟩

end NotesR057.D12.U233
