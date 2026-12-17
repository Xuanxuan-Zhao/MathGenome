import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.RankOne
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountingFunctions
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DivisibilityMinimum
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace ArithmeticShiftLaws

open scoped Polynomial

abbrev divisibilityIndicator := DivisibilityMinimumSpec.divisibilityIndicator
abbrev squareZeroPolynomialAlgebra := DivisibilityMinimumSpec.squareZeroPolynomialAlgebra
noncomputable abbrev squareZeroPrimeMap := DivisibilityMinimumSpec.squareZeroPrimeMap
noncomputable abbrev squareZeroPrimeForm := DivisibilityMinimumSpec.squareZeroPrimeForm
abbrev productPrimeMap := DivisibilityMinimumSpec.productPrimeMap
abbrev productPrimeForm := DivisibilityMinimumSpec.productPrimeForm

private theorem divisibilityIndicator_nonzero {D : ℕ} (hD : 0 < D) :
    ∃ n : ℕ, 0 < n ∧ divisibilityIndicator D n ≠ 0 :=
  ⟨D, hD, by simp [divisibilityIndicator, DivisibilityMinimumSpec.divisibilityIndicator]⟩

theorem divisibilityIndicator_rank : DivisibilityMinimumSpec.divisibilityIndicator_rankStatement := by
  classical
  intro D hD
  change coprimeRank (divisibilityIndicator D) = 1
  apply le_antisymm
  · unfold coprimeRank CoreSpec.coprimeRank CoreSpec.restrictedCoprimeRank
    refine iSup_le fun m => iSup_le fun n => iSup_le fun a => iSup_le fun b =>
      iSup_le fun hab => ?_
    have hadm : Admissible a b := hab.1
    let onLeft (p : ℕ) : Prop := ∃ i : Fin m, p ∣ (a i : ℕ)
    let leftTest (z : ℕ) : Prop :=
      ∀ p ∈ D.primeFactors, onLeft p → D.factorization p ≤ z.factorization p
    let rightTest (z : ℕ) : Prop :=
      ∀ p ∈ D.primeFactors, ¬ onLeft p → D.factorization p ≤ z.factorization p
    apply ENat.natCast_le_natCast.mpr
    refine (rectangle_rank_isLeast (divisibilityIndicator D) a b).2
      (show 1 ∈ _ from ⟨fun _ z => if leftTest z then 1 else 0,
        fun _ z => if rightTest z then 1 else 0, ?_⟩)
    intro i j
    have ha : (a i : ℕ) ≠ 0 := (a i).property.ne'
    have hb : (b j : ℕ) ≠ 0 := (b j).property.ne'
    have hfactor :
        D ∣ (a i : ℕ) * (b j : ℕ) ↔ leftTest (a i) ∧ rightTest (b j) := by
      rw [← Nat.factorization_le_iff_dvd hD.ne' (mul_ne_zero ha hb),
        Finsupp.le_def, Nat.factorization_mul ha hb]
      simp only [Finsupp.add_apply]
      have side {p : ℕ} (hp : p ∈ D.primeFactors) :
          (onLeft p → (b j : ℕ).factorization p = 0) ∧
          (¬ onLeft p → (a i : ℕ).factorization p = 0) := by
        refine ⟨?_, fun h => Nat.factorization_eq_zero_of_not_dvd (fun hi => h ⟨i, hi⟩)⟩
        rintro ⟨i', hi'⟩
        exact Nat.factorization_eq_zero_of_not_dvd fun hj =>
          (Nat.not_coprime_of_dvd_of_dvd (Nat.prime_of_mem_primeFactors hp).one_lt hi' hj)
            (hadm i' j)
      constructor
      · intro h
        exact ⟨fun p hp hl => by simpa [(side hp).1 hl] using h p,
          fun p hp hl => by simpa [(side hp).2 hl] using h p⟩
      · rintro ⟨hl, hr⟩ p
        by_cases hp : p ∈ D.primeFactors
        · by_cases h : onLeft p
          · simpa [(side hp).1 h] using hl p hp h
          · simpa [(side hp).2 h] using hr p hp h
        · have hzero : D.factorization p = 0 := by
            exact Finsupp.notMem_support_iff.mp hp
          simp [hzero]
    simp only [Fin.sum_univ_one, divisibilityIndicator, DivisibilityMinimumSpec.divisibilityIndicator,
      hfactor]
    by_cases hl : leftTest (a i) <;> by_cases hr : rightTest (b j) <;> simp [hl, hr]
  · exact one_le_restrictedCoprimeRank (divisibilityIndicator_nonzero hD)
      (by simp [IsPrimeSet, CoreSpec.IsPrimeSet])

private theorem forcedPrime_divisibilityIndicator {D p : ℕ} (hD : 0 < D) :
    ForcedPrime (divisibilityIndicator D) p ↔ p ∈ D.primeFactors := by
  rw [Nat.mem_primeFactors_of_ne_zero hD.ne']
  change p.Prime ∧ PrimeSpacesSpec.primeSlice (divisibilityIndicator D) p 0 = 0 ↔ _
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    by_contra hp
    have hz := congrFun h (⟨⟨D, hD⟩, hp⟩ : PrimeSpacesSpec.PrimeSliceIndex p)
    simp [PrimeSpacesSpec.primeSlice, divisibilityIndicator,
      DivisibilityMinimumSpec.divisibilityIndicator] at hz
  · intro hp
    funext n
    have hn : ¬ D ∣ (n.val : ℕ) := fun h => n.property (hp.trans h)
    simp [PrimeSpacesSpec.primeSlice, divisibilityIndicator,
      DivisibilityMinimumSpec.divisibilityIndicator, hn]

theorem divisibilityIndicator_minimumDimension :
    DivisibilityMinimumSpec.divisibilityIndicator_minimumDimensionStatement := by
  intro D hD
  obtain ⟨S, hS, hmin⟩ := minimumDimension_eq_of_coprimeRank_one (divisibilityIndicator D)
    (divisibilityIndicator_nonzero hD) (divisibilityIndicator_rank D hD)
  have heq : S = D.primeFactors :=
    Finset.ext fun p => (hS p).trans (forcedPrime_divisibilityIndicator hD)
  simpa [heq, CountingFunctionsSpec.omega] using hmin

theorem squarefree_divisibility_gap : DivisibilityMinimumSpec.squarefree_divisibility_gapStatement := by
  intro k
  obtain ⟨S, hS, hk⟩ := Nat.infinite_setOfPred_prime.exists_subset_card_eq k
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := hS h
  let D := ∏ p ∈ S, p
  have hD : 0 < D := Finset.prod_pos fun p h => (hp p h).pos
  have hsq : Squarefree D := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hpS q hqS hpq => ?_)
      (fun p hpS => (hp p hpS).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hpS) (hp q hqS)).2 hpq)
  have hω : CountingFunctionsSpec.omega D = k := by
    change D.primeFactors.card = k
    rw [Nat.primeFactors_prod hp, hk]
  exact ⟨D, hD, hsq, hω, divisibilityIndicator_rank D hD,
    (divisibilityIndicator_minimumDimension D hD).trans (by rw [hω])⟩

private theorem prime_switch_multiplicative {A : Type*} [MulOneClass A] {p : ℕ}
    (hp : p.Prime) (x : A) : IsMultiplicative (fun n => if p ∣ n then x else 1) := by
  refine ⟨by simp [hp.not_dvd_one], ?_⟩
  intro m n _ _ hmn
  dsimp only
  simp only [hp.dvd_mul]
  by_cases hm : p ∣ m
  · have hn : ¬ p ∣ n := fun hn => Nat.not_coprime_of_dvd_of_dvd hp.one_lt hm hn hmn
    simp [hm, hn]
  · by_cases hn : p ∣ n <;> simp [hm, hn]

private noncomputable abbrev squarePolynomial := (Polynomial.X : ℂ[X]) ^ 2

private theorem squareZeroPrimeForm_one : squareZeroPrimeForm 1 = 0 := by
  have h : (1 : ℂ[X]) %ₘ squarePolynomial = 1 :=
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X.pow 2)).2 (by simp)
  change (Polynomial.lcoeff ℂ 1)
    (AdjoinRoot.modByMonicHom (Polynomial.monic_X.pow 2) (AdjoinRoot.mk squarePolynomial 1)) = 0
  rw [AdjoinRoot.modByMonicHom_mk, h]
  simp [Polynomial.coeff_one]

private theorem squareZeroPrimeForm_root :
    squareZeroPrimeForm (AdjoinRoot.root squarePolynomial) = 1 := by
  have h : (Polynomial.X : ℂ[X]) %ₘ squarePolynomial = Polynomial.X :=
    (Polynomial.modByMonic_eq_self_iff (Polynomial.monic_X.pow 2)).2 (by simp)
  change (Polynomial.lcoeff ℂ 1)
    (AdjoinRoot.modByMonicHom (Polynomial.monic_X.pow 2)
      (AdjoinRoot.mk squarePolynomial Polynomial.X)) = 1
  rw [AdjoinRoot.modByMonicHom_mk, h]
  simp

theorem prime_divisibility_minimal_representations :
    DivisibilityMinimumSpec.prime_divisibility_minimal_representationsStatement := by
  intro p hp
  refine ⟨⟨prime_switch_multiplicative hp _, ?_⟩, ⟨prime_switch_multiplicative hp _, ?_⟩,
    ?_, ?_, ?_⟩
  · intro n _
    change (if p ∣ n then 1 else 0) =
      squareZeroPrimeForm (if p ∣ n then AdjoinRoot.root squarePolynomial else 1)
    by_cases h : p ∣ n <;> simp [h, squareZeroPrimeForm_one, squareZeroPrimeForm_root]
  · intro n _
    change (if p ∣ n then 1 else 0) =
      productPrimeForm (if p ∣ n then (1, 0) else (1, 1))
    by_cases h : p ∣ n <;> simp [h, productPrimeForm, DivisibilityMinimumSpec.productPrimeForm]
  · change Module.finrank ℂ (ℂ[X] ⧸ Ideal.span {squarePolynomial}) = 2
    rw [finrank_quotient_span_eq_natDegree]
    simp [squarePolynomial]
  · simp [Module.finrank_prod]
  · have hω : CountingFunctionsSpec.omega p = 1 := by
      simpa only [pow_one] using omega_primePow p 1 hp Nat.one_pos
    have hmin := divisibilityIndicator_minimumDimension p hp.pos
    rw [hω] at hmin
    refine hmin.trans ?_
    exact_mod_cast (show (1 : ℕ) + 1 = 2 by decide)

theorem prime_divisibility_algebras_nonisomorphic :
    DivisibilityMinimumSpec.prime_divisibility_algebras_nonisomorphicStatement := by
  let t := AdjoinRoot.root squarePolynomial
  have ht : t ≠ 0 := by
    intro h
    have hone := squareZeroPrimeForm_root
    rw [show AdjoinRoot.root squarePolynomial = 0 from h, map_zero] at hone
    exact zero_ne_one hone
  have hsq : t ^ 2 = 0 := by
    change (AdjoinRoot.mk squarePolynomial Polynomial.X) ^ 2 = 0
    rw [← map_pow, AdjoinRoot.mk_self]
  have hprod (x : ℂ × ℂ) (hx : IsNilpotent x) : x = 0 :=
    isNilpotent_iff_eq_zero.mp hx
  refine ⟨⟨t, ht, hsq⟩, hprod, ?_⟩
  rintro ⟨e⟩
  apply ht
  apply e.injective
  rw [map_zero]
  exact hprod (e t) ⟨2, by rw [← map_pow, hsq, map_zero]⟩

end ArithmeticShiftLaws
