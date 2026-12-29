import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GRemainderCounts
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GEhrhartPolynomial
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

noncomputable section
open Polynomial A056.GLattice
namespace A056.Geometry.HalfOpen

private lemma product_degree (d h : ℕ) :
    let p : Polynomial ℚ := ∏ i ∈ Finset.range d, (X + C ((i : ℚ) + 1 - h))
    p.natDegree = d ∧ p.coeff d = 1 := by
  intro p
  have hd : p.natDegree = d := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_add_C _)]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hm : p.Monic := monic_prod_of_monic _ _ (fun i _ => monic_X_add_C _)
  exact ⟨hd, hd ▸ (show p.coeff p.natDegree = 1 from hm)⟩

theorem ehrhartSum_degree {d : ℕ} (a : Fin (d+1) → ℕ) :
    (ehrhartSum a).natDegree ≤ d ∧
    (ehrhartSum a).coeff d = (∑ h, (a h : ℚ)) / d.factorial := by
  unfold ehrhartSum
  constructor
  · apply natDegree_sum_le_of_forall_le
    intro h _
    exact (natDegree_C_mul_le _ _).trans (product_degree d h.val).1.le
  · rw [finsetSum_coeff, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro h _
    rw [coeff_C_mul, (product_degree d h.val).2, mul_one]

private lemma positive_product (d h k : ℕ) (hh : h ≤ d) :
    (∏ i ∈ Finset.range d, ((k : ℚ) + (i + 1 - h))) =
    (descPochhammer ℚ d).eval (↑(k+d-h : ℕ)) := by
  rw [descPochhammer_eval_eq_prod_range, ← Finset.prod_range_reflect
    (fun i : ℕ => (k : ℚ) + (i + 1 - h)) d]
  apply Finset.prod_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ d-1), Nat.cast_sub (by omega : 1 ≤ d),
    Nat.cast_sub (by omega : h ≤ k+d), Nat.cast_add, Nat.cast_one]
  ring

private lemma negative_product (d h k : ℕ) (hk : 0 < k) :
    (-1 : ℚ)^d * (∏ i ∈ Finset.range d, (-(k : ℚ) + (i + 1 - h))) =
    (descPochhammer ℚ d).eval (↑(k+h-1 : ℕ)) := by
  have e : (-1 : ℚ)^d = ∏ _i ∈ Finset.range d, (-1 : ℚ) := by simp
  rw [descPochhammer_eval_eq_prod_range, e, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Nat.cast_sub (by omega : 1 ≤ k+h), Nat.cast_add, Nat.cast_one]
  ring

theorem ehrhartPolynomial : ehrhartPolynomialType := by
  intro d hd Q hp hn hdim hint
  obtain ⟨D, ht, _, b, u, hb, hu, hgen, _, hpos, hneg, _⟩ :=
    halfOpen hd Q hp hn hdim hint
  have hunit : ∀ S, unitFrame (b S) := by
    intro S i
    obtain ⟨x, hx, he⟩ := (hb S).1 i
    rw [← he]
    refine ⟨?_, rfl⟩
    intro j
    obtain ⟨n, en⟩ := hint x hx j
    exact ⟨n, by simpa using en.symm⟩
  obtain ⟨_, hf, hc, hi⟩ := counts Q hp.2 b u hunit hu hgen hpos hneg
  refine ⟨D, b, u, ht, hunit, hpos, hneg, hf, ?_⟩
  let a := fun h : Fin (d+1) => Nat.card (remainders b u h.val)
  refine ⟨(ehrhartSum_degree a).1, (ehrhartSum_degree a).2, ?_, ?_⟩
  · intro k
    rw [hc k, ehrhartSum, eval_finsetSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X, Nat.cast_mul]
    rw [positive_product d h.val k (by omega), Nat.cast_choose_eq_descPochhammer_div]
    ring
  · intro k hk
    rw [hi k hk, ehrhartSum, eval_finsetSum, Finset.mul_sum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [eval_mul, eval_C, eval_prod, eval_add, eval_X, Nat.cast_mul]
    rw [mul_left_comm, negative_product d h.val k hk, Nat.cast_choose_eq_descPochhammer_div]
    ring

end A056.Geometry.HalfOpen
