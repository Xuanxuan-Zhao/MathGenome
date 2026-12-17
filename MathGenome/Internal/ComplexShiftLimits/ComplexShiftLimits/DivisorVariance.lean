import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DivisorVariance
import MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
import Batteries.Tactic.OpenPrivate

open Finset
open ShiftLimits.ValuationCostSpec (average excess)
open ShiftLimits.RotationTailData (divides)

open private integral_uniformPrefix_eq_sum
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits
open private average_mono average_congr average_add average_sum average_mul average_const
  divides_bounds centered_off_diagonal centered_diagonal large_divisors_card
  from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail

namespace ComplexShiftLimits.DivisorVariance

open DivisorVarianceSpec

theorem average_eq_integral : average_eq_integralStatement := by
  intro N f
  rw [integral_uniformPrefix_eq_sum]
  unfold average
  have h := sum_Ico_add' f 0 (N : ℕ) (c := 1)
  rw [Ico_add_one_add_one_eq_Ioc] at h
  rw [range_eq_Ico, h]
  congr 1

private theorem square_sum_as_pairs {ι : Type*} (S : Finset ι) (f : ι → ℝ) :
    (∑ p ∈ S, f p) ^ 2 = ∑ p ∈ S, ∑ q ∈ S, f p * f q := by
  rw [pow_two, sum_mul]
  exact sum_congr rfl fun p _ => mul_sum S f (f p)

theorem centeredSecondMoment : centeredSecondMomentStatement := by
  intro N S a hN hprime
  let x (p n : ℕ) := divides p n - 1 / (p : ℝ)
  let d (p : ℕ) := a p ^ 2 / (p : ℝ)
  let e (p q : ℕ) := (3 / (N : ℝ)) * (|a p| * |a q|)
  have he (p q : ℕ) : 0 ≤ e p q := by dsimp [e]; positivity
  calc
    _ = ∑ p ∈ S, ∑ q ∈ S, (a p * a q) * average N (fun n => x p n * x q n) := by
      calc
        _ = average N (fun n => ∑ p ∈ S, ∑ q ∈ S,
            (a p * a q) * (x p n * x q n)) := by
          apply average_congr
          intro n _
          change (∑ p ∈ S, a p * x p n) ^ 2 = _
          rw [square_sum_as_pairs]
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring
        _ = _ := by simp_rw [average_sum, average_mul]
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((if p = q then d p else 0) + e p q) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases hpq : p = q
      · subst q
        rw [ite_eq_left rfl]
        apply le_trans _ (le_add_of_nonneg_right (he p p))
        have h := mul_le_mul_of_nonneg_left (centered_diagonal hN (hprime p hp))
          (sq_nonneg (a p))
        dsimp [d]
        rw [div_eq_mul_one_div]
        simpa only [x, pow_two] using h
      · rw [ite_eq_right hpq, zero_add]
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul, mul_comm (|a p| * |a q|)]
        exact mul_le_mul_of_nonneg_right
          (centered_off_diagonal hN (hprime p hp) (hprime q hq) hpq) (by positivity)
    _ = _ := by
      simp only [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro p hp
        simp [hp, d]
      · calc
          (∑ p ∈ S, ∑ q ∈ S, e p q) =
              (3 / (N : ℝ)) * ∑ p ∈ S, ∑ q ∈ S, |a p| * |a q| := by
            simp only [e, mul_sum]
          _ = _ := by rw [← square_sum_as_pairs]; ring

private theorem valuation_sub_divides {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    (n.factorization p : ℝ) - divides p n = (excess p n : ℝ) := by
  by_cases hd : p ∣ n
  · have h := (hp.pow_dvd_iff_le_factorization hn (k := 1)).1 (by simpa using hd)
    simp [excess, divides, hd, Nat.cast_sub h]
  · simp [excess, divides, hd]

private theorem center_difference {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
  have hp' : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  field_simp [ne_of_gt (sub_pos.mpr hp'), ne_of_gt (show (0 : ℝ) < p by linarith)]
  ring

theorem repeatedPrimeError : repeatedPrimeErrorStatement := by
  intro N S a hN hprime
  calc
    _ ≤ average N (fun n => ∑ p ∈ S, |a p| * (excess p n : ℝ)) := by
      apply average_mono
      intro n hn
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro p hp
      rw [valuation_sub_divides (hprime p hp) (by have := (mem_Icc.mp hn).1; omega),
        abs_mul, abs_of_nonneg (show 0 ≤ (excess p n : ℝ) from Nat.cast_nonneg _)]
    _ ≤ _ := by
      rw [average_sum]
      apply sum_le_sum
      intro p hp
      rw [average_mul, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (ShiftLimits.ValuationCost.excessMean N p hN
        (hprime p hp)) (abs_nonneg _)

theorem centeredPrimeError : centeredPrimeErrorStatement := by
  intro N S a hN hprime
  let b (p : ℕ) := 1 / ((p : ℝ) * ((p : ℝ) - 1))
  let C := ∑ p ∈ S, |a p| * b p
  have hb (p : ℕ) (hp : p ∈ S) : 0 ≤ b p := by
    have h : (1 : ℝ) < p := by exact_mod_cast (hprime p hp).one_lt
    exact one_div_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
  have hC : C = ∑ p ∈ S, |a p| / ((p : ℝ) * ((p : ℝ) - 1)) := by
    exact sum_congr rfl fun p _ => (div_eq_mul_one_div _ _).symm
  calc
    _ ≤ average N (fun n =>
        |∑ p ∈ S, a p * ((n.factorization p : ℝ) - divides p n)| + C) := by
      apply average_mono
      intro n _
      have hsplit :
          (∑ p ∈ S, a p * ((n.factorization p : ℝ) - 1 / ((p : ℝ) - 1))) -
          (∑ p ∈ S, a p * (divides p n - 1 / (p : ℝ))) =
          (∑ p ∈ S, a p * ((n.factorization p : ℝ) - divides p n)) -
          (∑ p ∈ S, a p * b p) := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        apply sum_congr rfl
        intro p hp
        dsimp [b]
        rw [← center_difference (hprime p hp)]
        ring
      rw [hsplit]
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact sum_le_sum fun p hp => by rw [abs_mul, abs_of_nonneg (hb p hp)]
    _ ≤ _ := by
      rw [average_add, average_const hN, hC, two_mul]
      exact add_le_add_left (repeatedPrimeError N S a hN hprime) _

theorem largePrimeSecondMoment : largePrimeSecondMomentStatement := by
  intro N S a hN hprime
  calc
    _ ≤ average N (fun n => 4 * ∑ p ∈ S, a p ^ 2 * divides p n) := by
      apply average_mono
      intro n hn
      let T := S.filter (fun p => p ∣ n)
      have hsub : T ⊆ (ShiftLimits.RotationTailData.largePrimes 0 N).filter (fun p => p ∣ n) := by
        intro p hp
        obtain ⟨hpS, hpd⟩ := mem_filter.mp hp
        obtain ⟨hpr, hlarge⟩ := hprime p hpS
        have hpN := (Nat.le_of_dvd (mem_Icc.mp hn).1 hpd).trans (mem_Icc.mp hn).2
        simp [ShiftLimits.RotationTailData.largePrimes, ShiftLimits.RotationTailData.tailPrimes,
          ShiftLimits.ValuationCostSpec.primesUpTo, hpd, hpr, hlarge, hpN, hpr.one_lt.le, hpr.pos]
      have hcard : T.card ≤ 4 :=
        (card_le_card hsub).trans (large_divisors_card (B := 0) hn)
      have filter_sum (f : ℕ → ℝ) : (∑ p ∈ S, f p * divides p n) = ∑ p ∈ T, f p := by
        rw [sum_filter]
        exact sum_congr rfl fun p _ => by by_cases h : p ∣ n <;> simp [divides, h]
      rw [filter_sum a, filter_sum (fun p => a p ^ 2)]
      exact (sq_sum_le_card_mul_sum_sq (s := T) (f := a)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
          (sum_nonneg fun _ _ => sq_nonneg _))
    _ ≤ _ := by
      rw [average_mul, average_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro p hp
      rw [average_mul, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (divides_bounds N p hN (hprime p hp).1.pos).2
        (sq_nonneg _)

end ComplexShiftLimits.DivisorVariance
