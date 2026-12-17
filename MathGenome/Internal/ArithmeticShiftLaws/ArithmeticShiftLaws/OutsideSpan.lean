import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountingFunctions
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ConvolutionRules
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.SubsetTerms
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.OutsideSpan
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.GCD.BigOperators

open scoped BigOperators Polynomial

namespace ArithmeticShiftLaws

open Polynomial

noncomputable section

abbrev InScalarMultiplicativeSpan := OutsideSpanSpec.InScalarMultiplicativeSpan

private def logNat (n : ℕ) : ℂ := Real.log (n : ℝ)

private theorem logNat_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNat (a * b) = logNat a + logNat b := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  simp only [logNat, Nat.cast_mul, Real.log_mul ha' hb', Complex.ofReal_add]

/-- The convolution with the polynomial shift retained as a free variable. -/
private def lambdaPolynomial (k n : ℕ) : ℂ[X] :=
  dirichletConvolution (fun d => C (moebius d))
    (fun b => taylor (logNat b) (X ^ k)) n

private theorem lambdaPolynomial_eval_zero (k n : ℕ) :
    (lambdaPolynomial k n).eval 0 = lambdaK k n := by
  simp [lambdaPolynomial, CountingFunctionsSpec.lambdaK, CoreSpec.dirichletConvolution,
    eval_finsetSum, logNat]

private theorem lambdaPolynomial_one (k : ℕ) : lambdaPolynomial k 1 = X ^ k := by
  simp [lambdaPolynomial, CoreSpec.dirichletConvolution, moebius_isMultiplicative.1,
    logNat]

private theorem lambdaPolynomial_prime_mul (k : ℕ) {p n : ℕ} (hp : p.Prime)
    (hc : p.Coprime n) (hn : n ≠ 0) :
    lambdaPolynomial k (p * n) =
      taylor (logNat p) (lambdaPolynomial k n) - lambdaPolynomial k n := by
  unfold lambdaPolynomial dirichletConvolution CoreSpec.dirichletConvolution
  let f (x : ℕ × ℕ) := C (moebius (x.1 * x.2)) *
    taylor (logNat (p * n / (x.1 * x.2))) ((X : ℂ[X]) ^ k)
  rw [hc.divisors_mul, Finset.sum_map]
  change (∑ x ∈ (p.divisors ×ˢ n.divisors).attach, f x.val) = _
  rw [Finset.sum_attach, Finset.sum_product]
  dsimp only [f, Prod.fst, Prod.snd]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  rw [hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]), Finset.sum_singleton,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  have hdn := (Nat.mem_divisors.mp hd).1
  have hd0 := (Nat.pos_of_mem_divisors hd).ne'
  have hb : n / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn)
    (Nat.pos_of_ne_zero hd0))
  have hmp : moebius p = -1 := by simpa using moebius_prime_coeff p hp 1
  have hcp := hc.coprime_dvd_right hdn
  have hquot : p * n / (p * d) = n / d := Nat.mul_div_mul_left _ _ hp.pos
  have hquot' : p * n / (1 * d) = p * (n / d) := by
    rw [one_mul, Nat.mul_div_assoc _ hdn]
  rw [hquot, hquot', moebius_isMultiplicative.2 p d hp.pos (Nat.pos_of_ne_zero hd0) hcp,
    hmp, one_mul, logNat_mul hp.ne_zero hb, taylor_mul, taylor_C, taylor_taylor]
  simp [sub_eq_add_neg]

/-- When the degree is at most j+1, the coefficient of degree j in a
translation difference only sees the coefficient of degree j+1. -/
private theorem coeff_taylor_sub (a : ℂ) (P : ℂ[X]) (j : ℕ) (h : P.natDegree ≤ j + 1) :
    (taylor a P - P).coeff j = (j + 1 : ℕ) * P.coeff (j + 1) * a := by
  have hh : (hasseDeriv j P).natDegree ≤ 1 :=
    (natDegree_hasseDeriv_le P j).trans (by omega)
  have hzero : (hasseDeriv j P).coeff 0 = P.coeff j := by simp [hasseDeriv_coeff]
  have hone : (hasseDeriv j P).coeff 1 = (j + 1 : ℕ) * P.coeff (j + 1) := by
    simp [hasseDeriv_coeff, Nat.add_comm 1 j, Nat.choose_succ_self_right]
  rw [coeff_sub, taylor_coeff, eq_X_add_C_of_natDegree_le_one hh, eval_add, eval_mul,
    eval_C, eval_X, eval_C, hzero, hone, add_sub_cancel_right]

private theorem primeProd_coprime {Q R : Finset ℕ} (hQ : IsPrimeSet Q)
    (hR : IsPrimeSet R) (hQR : Disjoint Q R) :
    (∏ p ∈ Q, p).Coprime (∏ p ∈ R, p) := by
  refine Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_prod_right_iff.mpr fun q hq => ?_
  exact (Nat.coprime_primes (hQ p hp) (hR q hq)).mpr
    (fun he => Finset.disjoint_left.mp hQR hp (he ▸ hq))

private theorem lambdaPolynomial_coeff (k : ℕ) (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    (j : ℕ) (hj : k ≤ Q.card + j) :
    (lambdaPolynomial k (∏ p ∈ Q, p)).coeff j =
      if k = Q.card + j then (k.descFactorial Q.card : ℂ) * ∏ p ∈ Q, logNat p else 0 := by
  classical
  induction Q using Finset.induction_on generalizing j with
  | empty => simp [lambdaPolynomial_one, coeff_X_pow, eq_comm]
  | @insert p Q hpQ ih =>
    have hp : p.Prime := hQ p (Finset.mem_insert_self p Q)
    have hQ' : IsPrimeSet Q := fun q hq => hQ q (Finset.mem_insert_of_mem hq)
    have hn : (∏ q ∈ Q, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hQ' q hq).ne_zero
    have hc : p.Coprime (∏ q ∈ Q, q) := by
      have hd : Disjoint ({p} : Finset ℕ) Q := by simpa using hpQ
      simpa using primeProd_coprime (Q := {p}) (by simpa [CoreSpec.IsPrimeSet] using hp) hQ' hd
    rw [Finset.card_insert_of_notMem hpQ] at hj ⊢
    rw [Finset.prod_insert hpQ, lambdaPolynomial_prime_mul k hp hc hn,
      coeff_taylor_sub _ _ _ (natDegree_le_iff_coeff_eq_zero.mpr fun m hm => ?_),
      ih hQ' (j + 1) (by omega)]
    · by_cases he : k = Q.card + 1 + j
      · have he' : k = Q.card + (j + 1) := by omega
        simp only [ite_eq_left he, ite_eq_left he', Finset.prod_insert hpQ, Nat.descFactorial_succ,
          show k - Q.card = j + 1 by omega, Nat.cast_mul]
        ring
      · have he' : k ≠ Q.card + (j + 1) := by omega
        simp [he, he']
    · rw [ih hQ' m (by omega), ite_eq_right (by omega)]

private theorem lambdaK_primeProd (k : ℕ) (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    (hk : k ≤ Q.card) :
    lambdaK k (∏ p ∈ Q, p) =
      if k = Q.card then (k.factorial : ℂ) * ∏ p ∈ Q, logNat p else 0 := by
  rw [← lambdaPolynomial_eval_zero, ← coeff_zero_eq_eval_zero,
    lambdaPolynomial_coeff k Q hQ 0 (by simpa using hk), Nat.add_zero]
  split_ifs with h
  · rw [← h, Nat.descFactorial_self]
  · rfl

theorem lambdaK_primeBlocks : OutsideSpanSpec.lambdaK_primeBlocksStatement := by
  intro k s hk Q hQ hcard hd
  constructor
  · intro i
    change lambdaK k (∏ p ∈ Q i, p) ≠ 0
    rw [lambdaK_primeProd k (Q i) (hQ i) (hcard i).ge, ite_eq_left (hcard i).symm]
    refine mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero k)) ?_
    exact Finset.prod_ne_zero_iff.mpr fun p hp => Complex.ofReal_ne_zero.mpr ((hQ i p hp).log_ne_zero)
  · intro S hS
    classical
    have hdisj : (↑S : Set (Fin s)).PairwiseDisjoint Q :=
      fun _ _ _ _ hij => hd _ _ hij
    have hprimes : IsPrimeSet (S.biUnion Q) := by
      intro p hp
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hp
      exact hQ i p hi
    have hsize : (S.biUnion Q).card = S.card * k := by
      rw [Finset.card_biUnion hdisj]
      simp [hcard]
    have hlt : k < (S.biUnion Q).card := by
      rw [hsize]
      simpa using (Nat.mul_lt_mul_of_pos_right (show 1 < S.card by omega) hk)
    change lambdaK k (∏ i ∈ S, ∏ p ∈ Q i, p) = 0
    rw [← Finset.prod_biUnion hdisj, lambdaK_primeProd k _ hprimes hlt.le, ite_eq_right hlt.ne]

private theorem exists_primeBlocks (k s : ℕ) :
    ∃ Q : Fin s → Finset ℕ, (∀ i, IsPrimeSet (Q i)) ∧
      (∀ i, (Q i).card = k) ∧ (∀ i j, i ≠ j → Disjoint (Q i) (Q j)) := by
  let e : Fin s × Fin k ↪ ℕ := (Fintype.equivFin (Fin s × Fin k)).toEmbedding.trans
    (Fin.valEmbedding.trans ((Infinite.natEmbedding Nat.Primes).trans
      ⟨Subtype.val, Subtype.val_injective⟩))
  let Q (i : Fin s) : Finset ℕ :=
    Finset.univ.map ⟨fun j : Fin k => e (i, j), fun _ _ h => congrArg Prod.snd (e.injective h)⟩
  refine ⟨Q, ?_, fun i => by simp [Q], ?_⟩
  · intro i p hp
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
    exact (Infinite.natEmbedding Nat.Primes ((Fintype.equivFin (Fin s × Fin k)) (i, j)).val).prop
  · intro i j hij
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hp
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hq
    exact hij (congrArg Prod.fst (e.injective (ha.trans hb.symm)))

private theorem multiplicative_prod {ι : Type*} (m : ℕ → ℂ) (hm : IsMultiplicative m)
    (b : ι → ℕ) (hpos : ∀ i, 0 < b i) (hc : ∀ i j, i ≠ j → (b i).Coprime (b j))
    (S : Finset ι) : m (∏ i ∈ S, b i) = ∏ i ∈ S, m (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hm.1
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, hm.2 _ _ (hpos i)
      (Finset.prod_pos fun j _ => hpos j)
      (Nat.coprime_prod_right_iff.mpr fun j hj => hc i j (fun h => hi (h ▸ hj))), ih]

theorem lambdaK_not_mem_scalarMultiplicativeSpan :
    OutsideSpanSpec.lambdaK_not_mem_scalarMultiplicativeSpanStatement := by
  intro k hk
  rintro ⟨t, c, m, hm, hsum⟩
  obtain ⟨Q, hQ, hcard, hd⟩ := exists_primeBlocks k (t + 1)
  obtain ⟨hsingle, hlarge⟩ := lambdaK_primeBlocks k (t + 1) hk Q hQ hcard hd
  let b (i : Fin (t + 1)) := ∏ p ∈ Q i, p
  have hb (i) : 0 < b i := Finset.prod_pos fun p hp => (hQ i p hp).pos
  have hc (i j) (hij : i ≠ j) : (b i).Coprime (b j) := primeProd_coprime (hQ i) (hQ j) (hd i j hij)
  have hbound := subsetTerms (t + 1) t (fun S => lambdaK k (∏ i ∈ S, b i)) c
    (fun j i => m j (b i)) (by simpa [b] using hsingle) hlarge (fun S => by
      rw [show lambdaK k (∏ i ∈ S, b i) = _ from hsum _ (Finset.prod_pos fun i _ => hb i)]
      apply Finset.sum_congr rfl
      intro j _
      rw [multiplicative_prod (m j) (hm j) b hb hc S])
  omega

theorem log_not_mem_scalarMultiplicativeSpan :
    OutsideSpanSpec.log_not_mem_scalarMultiplicativeSpanStatement := by
  rintro ⟨t, c, m, hm, hsum⟩
  apply lambdaK_not_mem_scalarMultiplicativeSpan 1 Nat.one_pos
  refine ⟨t, c, fun j => dirichletConvolution moebius (m j),
    fun j => dirichletConvolution_isMultiplicative moebius_isMultiplicative (hm j), ?_⟩
  intro n hn
  change (∑ d ∈ n.divisors, moebius d * logNat (n / d) ^ 1) =
    ∑ j, c j * ∑ d ∈ n.divisors, moebius d * m j (n / d)
  simp only [pow_one, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hdvd := (Nat.mem_divisors.mp hd).1
  have hquot := Nat.div_pos (Nat.le_of_dvd hn hdvd) (Nat.pos_of_mem_divisors hd)
  rw [show logNat (n / d) = _ from hsum _ hquot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

end

end ArithmeticShiftLaws
