import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskInterpolation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskExtremal
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.FiniteCoset
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MaskOrder
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
open Polynomial

namespace ComplexShiftLimits

abbrev maskPrimeExponent := MaskOrderSpec.maskPrimeExponent

private theorem factorial_eq_period_sum (p : Nat.Primes) (k : ℕ) :
    k.factorial.factorization p.val =
      ∑ j ∈ Finset.range (k + 1), k / p.val ^ (j + 1) := by
  rw [Nat.factorization_factorial p.prop
    (show Nat.log p.val k < k + 2 from (Nat.log_le_self _ _).trans_lt (by omega))]
  rw [← Finset.sum_Ico_add' _ 0 (k + 1) 1, Nat.Ico_zero_eq_range]

private theorem prime_period_le_power (p : Nat.Primes) (j : ℕ) :
    p.val ^ j * (p.val - 1) ≤ p.val ^ (j + 1) := by
  rw [pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem maskPrimeExponent_eq (p : Nat.Primes) (k : ℕ) :
    maskPrimeExponent p k = maskPrimeWeight p k - k.factorial.factorization p.val := by
  rw [factorial_eq_period_sum]
  change (∑ j ∈ Finset.range (k + 1), (_ - _)) = _
  exact Finset.sum_tsub_distrib _ fun j _ =>
    Nat.div_le_div_left (prime_period_le_power p j)
      (Nat.mul_pos (pow_pos p.prop.pos _) (by have := p.prop.two_le; omega))

theorem maskPrimeExponentVanishing : MaskOrderSpec.maskPrimeExponentVanishingStatement := by
  intro p k hp
  unfold MaskOrderSpec.maskPrimeExponent
  apply Finset.sum_eq_zero
  intro j _
  have hj : 0 < p.val ^ j := pow_pos p.prop.pos _
  have hk : k < p.val ^ j * (p.val - 1) :=
    (show k < p.val - 1 by omega).trans_le (Nat.le_mul_of_pos_left _ hj)
  rw [Nat.div_eq_of_lt hk, Nat.zero_sub]

private theorem maskWeight_eq_factorial_add (L : ℕ+) (p : Nat.Primes) (k : ℕ) :
    maskWeight L k p.val =
      k.factorial.factorization p.val + (if p.val ∣ (L : ℕ) then maskPrimeExponent p k else 0) := by
  by_cases h : p.val ∣ (L : ℕ)
  · simp only [maskWeight, MaskInterpolationSpec.maskWeight, MaskInterpolationSpec.maskPeriod,
      ite_eq_left h, maskPrimeExponent_eq]
    change maskPrimeWeight p k = _
    exact (Nat.add_sub_of_le (factorialFactorization_le_maskPrimeWeight p k)).symm
  · rw [ite_eq_right h, add_zero, factorial_eq_period_sum]
    simp [maskWeight, MaskInterpolationSpec.maskWeight, MaskInterpolationSpec.maskPeriod, h]

private theorem prime_pow_product_ne_zero (P : Finset Nat.Primes) (e : Nat.Primes → ℕ) :
    (∏ q ∈ P, q.val ^ e q) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q _ => pow_ne_zero _ q.prop.ne_zero

private theorem prime_pow_product_factorization (P : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (p : Nat.Primes) :
    (∏ q ∈ P, q.val ^ e q).factorization p.val = if p ∈ P then e p else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun q _ => pow_ne_zero _ q.prop.ne_zero)]
  have offDiagonal (q : Nat.Primes) (hq : q ≠ p) : (q.val ^ e q).factorization p.val = 0 := by
    rw [q.prop.factorization_pow, Finsupp.single_eq_of_ne]
    exact fun h => hq (Subtype.ext h.symm)
  by_cases hp : p ∈ P
  · rw [ite_eq_left hp, Finset.sum_eq_single_of_mem p hp fun q _ hq => offDiagonal q hq]
    exact Nat.factorization_pow_self p.prop
  · rw [ite_eq_right hp]
    exact Finset.sum_eq_zero fun q hq => offDiagonal q (ne_of_mem_of_not_mem hq hp)

private theorem circle_exp_pow_of_den_dvd (r : ℚ) (m N : ℕ) (h : r.den ∣ m * N) :
    Circle.exp (2 * Real.pi * ((m : ℝ) * (r : ℝ))) ^ N = 1 := by
  obtain ⟨b, hb⟩ := h
  have hb' : (m : ℝ) * (N : ℝ) = (r.den : ℝ) * (b : ℝ) := by exact_mod_cast hb
  rw [← Circle.exp_natCast_mul, show
    (N : ℝ) * (2 * Real.pi * ((m : ℝ) * (r : ℝ))) =
      2 * Real.pi * ((m : ℝ) * (N : ℝ) * (r : ℝ)) by ring,
    hb', Rat.cast_def]
  convert Circle.exp_two_pi_mul_int ((b : ℤ) * r.num) using 2
  push_cast
  have hd : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_nz
  field_simp

open private pureMaskRatio from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MaskInterpolation in
private theorem mask_extremal_mem_comparison (B : Set Nat.Primes) (k : ℕ)
    (χ : ResidueSpec.ModelCharacter) (w : ShiftSpec.Phase)
    (h : ∀ p ∈ B, ¬ p.val ∣ (χ.level : ℕ)) (p : Nat.Primes)
    (hp : p.val ∣ (comparisonModulus B k χ χ : ℕ)) :
    leadingDifference k (maskExtremalPhase p k) ∈ comparisonPhases B k χ χ w w := by
  refine ⟨⟨0, maskExtremalPhase p k⟩, ⟨?_, (maskExtremalOrder p k).2.1, ?_⟩, rfl⟩
  · intro q hq
    exact (ZMod.castHom hq _).map_zero
  · intro n hn
    change maskExtremalPhase p k n = comparisonRatio B k χ χ w w 0 n
    rw [pureMaskRatio B k χ w h]
    exact maskExtremalLive B k (χ.level.lcm χ.level) p hp n hn

theorem maskOrder : MaskOrderSpec.maskOrderStatement := by
  classical
  intro B k χ w h
  let L := comparisonModulus B k χ χ
  let P := (ResidueSpec.primesThrough (k + 1)).filter (· ∈ B)
  let N := ∏ p ∈ P, p.val ^ maskPrimeExponent p k
  change (CosetTestSpec.comparisonPhases B k χ χ w w).ncard = N
  have hN : N ≠ 0 := prime_pow_product_ne_zero P _
  have hNfac (p : Nat.Primes) :
      N.factorization p.val = if p ∈ P then maskPrimeExponent p k else 0 :=
    prime_pow_product_factorization P _ p
  have hP (p : Nat.Primes) : p ∈ P ↔ p ∈ B ∧ p.val ≤ k + 1 := by
    dsimp only [P, ResidueSpec.primesThrough]
    unfold Nat.Primes at B p ⊢
    simp only [Finset.mem_filter, Finset.mem_subtype, Finset.mem_range, Nat.lt_succ_iff, and_comm]
  have hL (p : Nat.Primes) : p.val ∣ (L : ℕ) ↔ p ∈ B ∧ p.val ≤ k + 2 := by
    change p.val ∣ (liveModulus B k (χ.level.lcm χ.level) : ℕ) ↔ _
    rw [primeDvdLiveModulus, memLiveModulusPrimes, PNat.lcm_coe, Nat.lcm_self]
    exact and_congr_right fun hp => or_iff_right (h p hp)
  have hfac (p : Nat.Primes) :
      maskWeight L k p.val ≤ (k.factorial * N).factorization p.val := by
    rw [maskWeight_eq_factorial_add, Nat.factorization_mul (Nat.factorial_ne_zero k) hN,
      Finsupp.add_apply, hNfac]
    by_cases hp : p ∈ P
    · have hh := (hP p).1 hp
      rw [ite_eq_left hp, ite_eq_left ((hL p).2 ⟨hh.1, hh.2.trans (Nat.le_succ _)⟩)]
    · rw [ite_eq_right hp]
      by_cases hd : p.val ∣ (L : ℕ)
      · have hl := ((hL p).1 hd).1
        have hgt : k + 1 < p.val := lt_of_not_ge fun hle => hp ((hP p).2 ⟨hl, hle⟩)
        have hz : maskPrimeExponent p k = 0 := maskPrimeExponentVanishing p k hgt
        rw [ite_eq_left hd, hz]
      · rw [ite_eq_right hd]
  have hpow (t : Circle) (ht : t ∈ CosetTestSpec.comparisonPhases B k χ χ w w) : t ^ N = 1 := by
    rw [pureMaskPhases B k χ w h] at ht
    obtain ⟨R, hR, hi, rfl⟩ := ht
    obtain ⟨S, hS, rfl⟩ := maskPolynomialRational L k R hR hi
    rw [coeff_map]
    apply circle_exp_pow_of_den_dvd
    apply (Nat.factorization_prime_le_iff_dvd (S.coeff k).den_nz
      (mul_ne_zero (Nat.factorial_ne_zero k) hN)).1
    intro p hp
    exact (maskCoefficientDenominator L k p S hp hS hi).trans (hfac ⟨p, hp⟩)
  obtain ⟨H, hH, hfinite⟩ := comparisonSelfSubgroup B k χ w
  rw [← hH, ← Nat.card_coe_set_eq]
  let _ : NeZero N := ⟨hN⟩
  refine le_antisymm ?_ ?_
  · let f (t : H) : rootsOfUnity N ℂ :=
      ⟨Circle.toUnits t, (mem_rootsOfUnity _ _).2 (by
        rw [← map_pow, hpow t (hH ▸ t.property), map_one])⟩
    have hf : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : rootsOfUnity N ℂ => ((z : ℂˣ) : ℂ)) hxy
    exact (Nat.card_le_card_of_injective f hf).trans (card_rootsOfUnity ℂ N)
  · haveI : Finite H := hfinite
    have hcard : Nat.card H ≠ 0 := Nat.card_pos.ne'
    apply Nat.le_of_dvd Nat.card_pos
    apply (Nat.factorization_prime_le_iff_dvd hN hcard).1
    intro p hp
    let q : Nat.Primes := ⟨p, hp⟩
    change N.factorization q.val ≤ (Nat.card H).factorization q.val
    rw [hNfac]
    by_cases hq : q ∈ P
    · rw [ite_eq_left hq, maskPrimeExponent_eq]
      apply (q.prop.pow_dvd_iff_le_factorization hcard).1
      have hqL : q.val ∣ (L : ℕ) := (hL q).2
        ⟨((hP q).1 hq).1, ((hP q).1 hq).2.trans (Nat.le_succ _)⟩
      have ht := mask_extremal_mem_comparison B k χ w h q hqL
      change _ ∈ CosetTestSpec.comparisonPhases B k χ χ w w at ht
      rw [← hH] at ht
      rw [← (maskExtremalOrder q k).2.2]
      exact H.orderOf_dvd_natCard ht
    · rw [ite_eq_right hq]
      exact Nat.zero_le _

end ComplexShiftLimits
