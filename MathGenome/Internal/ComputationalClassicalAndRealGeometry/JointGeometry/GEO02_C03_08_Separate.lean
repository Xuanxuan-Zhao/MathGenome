import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_08_Separate
import Mathlib.Algebra.Polynomial.Roots

namespace JointGeometry

open scoped BigOperators Polynomial

private theorem exists_eval_algebraMap_ne_zero {K E : Type*}
    [Field K] [Infinite K] [Field E] [Algebra K E] {p : E[X]} (hp : p ≠ 0) :
    ∃ t : K, p.eval (algebraMap K E t) ≠ 0 := by
  have finiteRoots := Polynomial.finite_setOfPred_isRoot hp
  have finiteBaseRoots := finiteRoots.preimage (algebraMap K E).injective.injOn
  exact finiteBaseRoots.exists_notMem

private theorem exists_separating_powers {K E : Type*}
    [Field K] [Infinite K] [Field E] [Algebra K E] {n D : ℕ}
    (points : Fin D → Fin n → E) (distinct : Function.Injective points) :
    ∃ t : K, Function.Injective
      (fun a : Fin D => ∑ i : Fin n, (algebraMap K E t) ^ i.rev.val * points a i) := by
  let difference (a b : Fin D) : E[X] :=
    ∑ i : Fin n, Polynomial.monomial i.rev.val (points a i - points b i)
  have difference_ne_zero {a b : Fin D} (hab : a ≠ b) : difference a b ≠ 0 := by
    intro heq
    apply hab
    apply distinct
    funext i
    have hi := congrArg (fun p : E[X] => p.coeff i.rev.val) heq
    simp only [difference, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hi
    rw [Fintype.sum_eq_single i] at hi
    · exact sub_eq_zero.mp (by simpa only [Polynomial.coeff_monomial_same] using hi)
    · intro j hji
      apply Polynomial.coeff_monomial_of_ne
      exact fun h => hji (Fin.rev_inj.mp (Fin.ext h.symm))
  -- The product is 1 when there are no distinct pairs.
  let pairs := (Finset.univ : Finset (Fin D × Fin D)).filter (fun ab => ab.1 ≠ ab.2)
  have product_ne_zero : (∏ ab ∈ pairs, difference ab.1 ab.2) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun ab hab =>
      difference_ne_zero (Finset.mem_filter.mp hab).2
  obtain ⟨t, ht⟩ := exists_eval_algebraMap_ne_zero (K := K) product_ne_zero
  rw [Polynomial.eval_prod] at ht
  refine ⟨t, ?_⟩
  intro a b hvalues
  by_contra hab
  have hmem : (a, b) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
  have nonroot := Finset.prod_ne_zero_iff.mp ht (a, b) hmem
  apply nonroot
  simp only [difference, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  simp only [mul_comm (_ - _) _, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr hvalues

private theorem det_updateRow_identity {K : Type*} [Field K] {n : ℕ}
    (last : Fin n) (c : Fin n → K) :
    ((1 : Matrix (Fin n) (Fin n) K).updateRow last c).det = c last := by
  have rows : (∑ j, c j • (1 : Matrix (Fin n) (Fin n) K) j) = c := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply]
    rw [Fintype.sum_eq_single i]
    · simp
    · intro j hji
      simp [hji]
  simpa only [rows, Matrix.det_one, smul_eq_mul, mul_one] using
    Matrix.det_updateRow_sum (1 : Matrix (Fin n) (Fin n) K) last c

/-- Over an infinite field a finite set of distinct geometric points can be
separated by the last coordinate of an invertible linear transformation. -/
theorem separatingLinearCoordinates (K : Type*) [Field K] [Infinite K]
    (n D : ℕ) (hn : 0 < n) (_hD : 0 < D)
    (points : Fin D → Fin n → AlgebraicClosure K) (distinct : Function.Injective points) :
    ∃ c : Fin n → K, c ≠ 0 ∧
      Function.Injective (fun a : Fin D =>
        ∑ i, algebraMap K (AlgebraicClosure K) (c i) * points a i) ∧
      ∃ A : Matrix.GeneralLinearGroup (Fin n) K,
        ∀ i, (A : Matrix (Fin n) (Fin n) K) ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ i = c i := by
  obtain ⟨t, ht⟩ := exists_separating_powers (K := K) points distinct
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let c (i : Fin n) := t ^ i.rev.val
  have hlast : c last = 1 := by
    change t ^ (n - (n - 1 + 1)) = 1
    rw [Nat.sub_add_cancel hn, Nat.sub_self, pow_zero]
  have hc : c ≠ 0 := by
    intro h
    have := congrFun h last
    rw [hlast] at this
    exact one_ne_zero this
  let M := (1 : Matrix (Fin n) (Fin n) K).updateRow last c
  have hdet : M.det ≠ 0 := by
    change ((1 : Matrix (Fin n) (Fin n) K).updateRow last c).det ≠ 0
    rw [det_updateRow_identity, hlast]
    exact one_ne_zero
  refine ⟨c, hc, ?_, Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet, ?_⟩
  · simpa only [c, map_pow] using ht
  · intro i
    change M last i = c i
    simp [M]

end JointGeometry
