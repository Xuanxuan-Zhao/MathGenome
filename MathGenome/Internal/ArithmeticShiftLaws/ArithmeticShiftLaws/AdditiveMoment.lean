import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ValuationLaw
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AdditiveMoment
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Real.Sqrt

open Finset
open ShiftLimits.ValuationCostSpec (average)
open ShiftLimits.RotationTailData (divides)
open private average_mono average_congr average_add average_sum average_mul average_const
  divides_bounds from MathGenome.Internal.ShiftLimits.ShiftLimits.Arithmetic.RotationTail
open private center_difference
  from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.DivisorVariance

namespace ArithmeticShiftLaws.AdditiveMoment

open AdditiveMomentSpec
open scoped BigOperators

-- Compare each reciprocal square root with a telescoping square-root difference.
private theorem sum_inv_sqrt_le (N : ℕ) :
    (∑ i ∈ range N, (√((i : ℝ) + 1))⁻¹) ≤ 2 * √(N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have ha : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hb : √(N : ℝ) ≤ √((N : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hc : (√((N : ℝ) + 1))⁻¹ ≤
        2 * (√((N : ℝ) + 1) - √(N : ℝ)) := by
      apply (inv_le_iff_one_le_mul₀ ha).2
      have hm := mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb)
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity),
        Real.sq_sqrt (show (0 : ℝ) ≤ (N : ℝ) + 1 by positivity)]
    linarith

theorem logSecondMoment : logSecondMomentStatement := by
  refine ⟨32, by norm_num, ?_⟩
  intro N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  change average N (fun n => Real.log ((n : ℝ) / N) ^ 2) ≤ _
  calc
    _ ≤ average N (fun n => (16 * √(N : ℝ)) * (√(n : ℝ))⁻¹) := by
      apply average_mono
      intro n hn
      have hnr : (0 : ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast (mem_Icc.mp hn).2
      have hnon := Real.log_nonpos (div_nonneg hnr.le hNr.le) ((div_le_one hNr).2 hnN)
      have hp : 0 < (N : ℝ) / n := div_pos hNr hnr
      have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (Real.sqrt_pos.2 hp))
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hp.le,
        Real.log_div hNr.ne' hnr.ne'] at hl
      rw [Real.log_div hnr.ne' hNr.ne'] at hnon ⊢
      have hbound : -(Real.log (n : ℝ) - Real.log (N : ℝ)) ≤ 4 * √(√((N : ℝ) / n)) := by
        linarith
      have hs := mul_self_le_mul_self (neg_nonneg.mpr hnon) hbound
      nlinarith [Real.sq_sqrt (Real.sqrt_nonneg ((N : ℝ) / n)),
        show √((N : ℝ) / n) = √(N : ℝ) * (√(n : ℝ))⁻¹ by rw [Real.sqrt_div hNr.le, div_eq_mul_inv]]
    _ ≤ 32 := by
      rw [average_mul]
      unfold average
      have hsum := sum_inv_sqrt_le N
      have he := sum_Ico_add' (fun n : ℕ => (√(n : ℝ))⁻¹) 0 N (c := 1)
      rw [Ico_add_one_add_one_eq_Ioc, ← range_eq_Ico] at he
      have hI : Icc 1 N = Ioc 0 N := by ext n; simp; omega
      rw [hI, ← he]
      simp only [Nat.cast_add, Nat.cast_one]
      calc
        _ ≤ (16 * √(N : ℝ)) * (2 * √(N : ℝ) / N) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum hNr.le) (by positivity)
        _ = 32 := by
          field_simp
          nlinarith [Real.sq_sqrt hNr.le]

private def repeats (p n : ℕ) : ℕ := primeExponent p n - 1

-- The i-th summand is present exactly when the valuation is at least i + 2.
private theorem excess_as_sum {N p n : ℕ} (hp : p.Prime) (hn : n ∈ Icc 1 N)
    (f : ℕ → ℝ) :
    (∑ i ∈ range N, f i * divides (p ^ (i + 2)) n) =
      ∑ i ∈ range (repeats p n), f i := by
  have hnpos : 0 < n := (mem_Icc.mp hn).1
  have hex : repeats p n ≤ N := by
    have hh := Nat.mul_factorization_le (n := n) (p := p)
    have hh' : n.factorization p ≤ p * n.factorization p := by
      simpa using Nat.mul_le_mul_right (n.factorization p) hp.one_lt.le
    exact (Nat.sub_le _ _).trans (hh'.trans (hh.trans (mem_Icc.mp hn).2))
  have hpow (i : ℕ) : p ^ (i + 2) ∣ n ↔ i < repeats p n := by
    rw [hp.pow_dvd_iff_le_factorization hnpos.ne']
    change i + 2 ≤ n.factorization p ↔ i < n.factorization p - 1
    omega
  simp only [divides, hpow, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

private theorem excess_single {N p n : ℕ} (hp : p.Prime) (hn : n ∈ Icc 1 N) :
    (repeats p n : ℝ) = ∑ i ∈ range N, divides (p ^ (i + 2)) n := by
  simpa using (excess_as_sum hp hn (fun _ => 1)).symm

private theorem excess_square {N p n : ℕ} (hp : p.Prime) (hn : n ∈ Icc 1 N) :
    (repeats p n : ℝ) ^ 2 =
      ∑ i ∈ range N, (2 * (i : ℝ) + 1) * divides (p ^ (i + 2)) n := by
  rw [excess_as_sum hp hn]
  generalize repeats p n = m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih, Nat.cast_succ]
    ring

private theorem inv_prime_pow_le {p : ℕ} (hp : p.Prime) (i : ℕ) :
    1 / (p : ℝ) ^ (i + 2) ≤ (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i := by
  have hpt : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpt
  calc
    _ = (1 / (p : ℝ) ^ 2) * (1 / (p : ℝ)) ^ i := by
      rw [pow_add, one_div_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (by positivity)

private theorem weightedGeom_le (N : ℕ) :
    (∑ i ∈ range N, (2 * (i : ℝ) + 1) * (1 / 2 : ℝ) ^ i) ≤ 6 := by
  let F (i : ℕ) : ℝ := (4 * (i : ℝ) + 6) * (1 / 2 : ℝ) ^ i
  calc
    _ = ∑ i ∈ range N, (F i - F (i + 1)) := by
      apply sum_congr rfl
      intro i _
      simp only [F, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    _ = F 0 - F N := sum_range_sub' F N
    _ ≤ 6 := by
      have hF : 0 ≤ F N := by unfold F; positivity
      norm_num [F] at *
      linarith

private theorem geom_le (N : ℕ) : (∑ i ∈ range N, (1 / 2 : ℝ) ^ i) ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h : 0 ≤ (1 / 2 : ℝ) ^ N := by positivity
  have hd : (1 / 2 : ℝ) - 1 = -(1 / 2) := by norm_num
  rw [hd, div_neg, div_eq_mul_inv]
  have hi : ((1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  rw [hi]
  linarith

theorem repeatedPrimeSecondMoment : repeatedPrimeSecondMomentStatement := by
  refine ⟨6, by norm_num, ?_⟩
  intro N hN p hp
  change average N (fun n => (repeats p n : ℝ) ^ 2) ≤ _
  calc
    _ = average N (fun n => ∑ i ∈ range N, (2 * (i : ℝ) + 1) * divides (p ^ (i + 2)) n) :=
      average_congr (fun _ hn => excess_square hp hn)
    _ ≤ ∑ i ∈ range N, (2 * (i : ℝ) + 1) * ((1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i) := by
      rw [average_sum]
      apply sum_le_sum
      intro i _
      rw [average_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := (divides_bounds N (p ^ (i + 2)) hN (pow_pos hp.pos _)).2
      exact (by simpa only [Nat.cast_pow] using h : _ ≤ 1 / (p : ℝ) ^ (i + 2)).trans
        (inv_prime_pow_le hp i)
    _ ≤ _ := by
      simp_rw [show ∀ i : ℕ, (2 * (i : ℝ) + 1) * ((1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i) =
        (1 / (p : ℝ) ^ 2) * ((2 * (i : ℝ) + 1) * (1 / 2 : ℝ) ^ i) by intro; ring, ← mul_sum]
      simpa [div_eq_mul_inv, mul_comm] using
        mul_le_mul_of_nonneg_left (weightedGeom_le N) (show 0 ≤ 1 / (p : ℝ) ^ 2 by positivity)

private theorem divides_mul_of_coprime {a b n : ℕ} (h : a.Coprime b) :
    divides a n * divides b n = divides (a * b) n := by
  have hd : a * b ∣ n ↔ a ∣ n ∧ b ∣ n :=
    ⟨fun h => ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩,
      fun hh => h.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
  simp only [divides, hd]
  split_ifs <;> simp_all

theorem distinctRepeatedPrimeMoment : distinctRepeatedPrimeMomentStatement := by
  refine ⟨4, by norm_num, ?_⟩
  intro N hN p q hp hq hpq
  change average N (fun n => (repeats p n : ℝ) * (repeats q n : ℝ)) ≤ _
  let A (i : ℕ) : ℝ := (1 / (p : ℝ) ^ 2) * (1 / 2 : ℝ) ^ i
  let B (j : ℕ) : ℝ := (1 / (q : ℝ) ^ 2) * (1 / 2 : ℝ) ^ j
  calc
    _ = average N (fun n => ∑ i ∈ range N, ∑ j ∈ range N,
        divides (p ^ (i + 2) * q ^ (j + 2)) n) := by
      apply average_congr
      intro n hn
      rw [excess_single hp hn, excess_single hq hn, sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      exact sum_congr rfl fun j _ => divides_mul_of_coprime
        (Nat.coprime_pow_primes _ _ hp hq hpq)
    _ ≤ ∑ i ∈ range N, ∑ j ∈ range N, A i * B j := by
      simp_rw [average_sum]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      have h := (divides_bounds N _ hN
        (Nat.mul_pos (pow_pos hp.pos (i + 2)) (pow_pos hq.pos (j + 2)))).2
      simp only [Nat.cast_mul, Nat.cast_pow, ← one_div_mul_one_div] at h
      exact h.trans (mul_le_mul (inv_prime_pow_le hp i) (inv_prime_pow_le hq j)
        (by positivity) (by dsimp [A]; positivity))
    _ ≤ _ := by
      simp only [← mul_sum, ← sum_mul]
      have hA : (∑ i ∈ range N, A i) ≤ (1 / (p : ℝ) ^ 2) * 2 := by
        simp only [A, ← mul_sum]
        gcongr
        exact geom_le N
      have hB : (∑ j ∈ range N, B j) ≤ (1 / (q : ℝ) ^ 2) * 2 := by
        simp only [B, ← mul_sum]
        gcongr
        exact geom_le N
      calc
        _ ≤ ((1 / (p : ℝ) ^ 2) * 2) * ((1 / (q : ℝ) ^ 2) * 2) :=
          mul_le_mul hA hB (sum_nonneg fun j _ => by dsimp [B]; positivity) (by positivity)
        _ = _ := by ring


private theorem weighted_cauchy (S : Finset ℕ) (e w : ℕ → ℝ)
    (hS : ∀ p ∈ S, 0 < p) :
    (∑ p ∈ S, |e p| * w p) ^ 2 ≤
      (∑ p ∈ S, e p ^ 2 / (p : ℝ)) * (∑ p ∈ S, (p : ℝ) * w p ^ 2) := by
  have hs (p : ℕ) (hp : p ∈ S) : 0 < √(p : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hS p hp)
  have hsq (p : ℕ) : (√(p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt (by positivity)
  have h := sum_mul_sq_le_sq_mul_sq S (fun p => |e p| / √(p : ℝ))
    (fun p => √(p : ℝ) * w p)
  have h₁ : (∑ p ∈ S, (|e p| / √(p : ℝ)) * (√(p : ℝ) * w p)) =
      ∑ p ∈ S, |e p| * w p := by
    apply sum_congr rfl
    intro p hp
    rw [← div_mul_cancel₀ |e p| (hs p hp).ne', mul_assoc, div_mul_cancel₀ _ (hs p hp).ne']
  simpa only [h₁, div_pow, sq_abs, mul_pow, hsq] using h

private theorem reciprocalSquareSum_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    (∑ p ∈ S, 1 / (p : ℝ) ^ 2) ≤ 1 := by
  let f (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)
  let M := S.sup id
  have hs : S ⊆ Ico 2 (M + 2) := by
    intro p hp
    have h : p ≤ M := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hS p hp, by omega⟩
  calc
    _ ≤ ∑ p ∈ Ico 2 (M + 2), 1 / (p : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ = ∑ i ∈ range M, 1 / ((i : ℝ) + 2) ^ 2 := by
      have h := sum_Ico_add' (fun p : ℕ => 1 / (p : ℝ) ^ 2) 0 M (c := 2)
      rw [← range_eq_Ico] at h
      change (∑ i ∈ range M, 1 / ((↑(i + 2) : ℝ) ^ 2)) =
        ∑ p ∈ Ico 2 (M + 2), 1 / (p : ℝ) ^ 2 at h
      simpa only [Nat.cast_add, Nat.cast_ofNat] using h.symm
    _ ≤ ∑ i ∈ range M, (f i - f (i + 1)) := by
      apply sum_le_sum
      intro i _
      have ha : 0 < (i : ℝ) + 1 := by positivity
      have hb : 0 < (i : ℝ) + 2 := by positivity
      have he : f i - f (i + 1) = 1 / (((i : ℝ) + 1) * ((i : ℝ) + 2)) := by
        simp only [f, Nat.cast_succ]
        field_simp
        ring
      rw [he]
      exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
    _ = f 0 - f M := sum_range_sub' f M
    _ ≤ 1 := by
      have h : 0 ≤ f M := by dsimp [f]; positivity
      simpa [f] using sub_le_self (1 : ℝ) h

private theorem weightedReciprocalSquare_le (S : Finset ℕ) (e : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (he : (∑ p ∈ S, e p ^ 2 / (p : ℝ)) ≤ 1) :
    (∑ p ∈ S, |e p| / (p : ℝ) ^ 2) ^ 2 ≤ 1 := by
  have hterm (p : ℕ) (hp : p ∈ S) :
      (p : ℝ) * (1 / (p : ℝ) ^ 2) ^ 2 ≤ 1 / (p : ℝ) ^ 2 := by
    have hpr : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
    have hpp : (0 : ℝ) < p := by linarith
    have hr := sq_nonneg (p : ℝ)
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hpr) hr]
  have hsum := (sum_le_sum hterm).trans (reciprocalSquareSum_le S fun p hp => (hS p hp).two_le)
  have hc := weighted_cauchy S e (fun p => 1 / (p : ℝ) ^ 2) (fun p hp => (hS p hp).pos)
  simp only [mul_one_div] at hc
  exact hc.trans (by
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul he hsum (by positivity) (by norm_num)
      _ = _ := by norm_num)

private theorem average_sq_add (N : ℕ) (f g : ℕ → ℝ) :
    average N (fun n => (f n + g n) ^ 2) ≤
      2 * (average N (fun n => f n ^ 2) + average N (fun n => g n ^ 2)) := by
  rw [← average_add, ← average_mul]
  apply average_mono
  intro n _
  nlinarith [sq_nonneg (f n - g n)]

private theorem smallFirstPowers (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (e : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ^ 4 ≤ N)
    (he : (∑ p ∈ S, e p ^ 2 / (p : ℝ)) ≤ 1) :
    average N (fun n => (∑ p ∈ S, e p * (divides p n - 1 / (p : ℝ))) ^ 2) ≤ 4 := by
  let M := S.sup id
  have hM (p : ℕ) (hp : p ∈ S) : p ≤ M := le_sup (f := id) hp
  have hsum : (∑ p ∈ S, (p : ℝ)) ≤ N := by
    by_cases h : S.Nonempty
    · have hm : M ∈ S := by simpa [M] using (sup_mem_of_nonempty (f := id) h)
      have hMN : M ^ 2 ≤ N :=
        (Nat.pow_le_pow_right (hS M hm).1.pos (by decide : 2 ≤ 4)).trans (hS M hm).2
      have hcard : S.card ≤ M := by
        simpa using card_le_card (show S ⊆ Icc 1 M from
          fun p hp => mem_Icc.mpr ⟨(hS p hp).1.pos, hM p hp⟩)
      calc
        _ ≤ ∑ _ ∈ S, (M : ℝ) := sum_le_sum fun p hp => by exact_mod_cast hM p hp
        _ ≤ N := by
          simp only [sum_const, nsmul_eq_mul]
          have hcard' : (S.card : ℝ) ≤ M := by exact_mod_cast hcard
          have hMN' : (M : ℝ) ^ 2 ≤ N := by exact_mod_cast hMN
          nlinarith [mul_nonneg (sub_nonneg.2 hcard') (show 0 ≤ (M : ℝ) by positivity)]
    · simp [not_nonempty_iff_eq_empty.mp h]
  have hc := weighted_cauchy S e (fun _ => 1) (fun p hp => (hS p hp).1.pos)
  simp only [mul_one, one_pow] at hc
  have hsquare := hc.trans (mul_le_mul he hsum (by positivity) (by norm_num))
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  exact (ComplexShiftLimits.DivisorVariance.centeredSecondMoment N S e hN
    (fun p hp => (hS p hp).1)).trans (by
      have h := (div_le_iff₀ hN').2 (show 3 * (∑ p ∈ S, |e p|) ^ 2 ≤ 3 * (N : ℝ) by linarith)
      linarith)

private theorem primesUpTo_nat (N : ℕ) : LocalUniformity.primesUpTo (N : ℝ) = N.primesLE := by
  ext p
  simp only [LocalUniformity.primesUpTo, mem_filter, mem_Icc, Nat.floor_natCast, Nat.mem_primesLE]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

-- On the large-prime range, log N is at most four times each log p.
private theorem largeReciprocalMass :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ, ∀ S : Finset ℕ, S ⊆ N.primesLE →
      (∀ p ∈ S, N < p ^ 4) → (∑ p ∈ S, 1 / (p : ℝ)) ≤ K := by
  obtain ⟨C, hC, hM⟩ := PrimeEstimates.weightedMertens
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨4 * (1 + C / Real.log 3) + 1, by positivity, ?_⟩
  intro N S hsub hlarge
  have hmem (p : ℕ) (hp : p ∈ S) := Nat.mem_primesLE.mp (hsub hp)
  by_cases hN : 3 ≤ N
  · have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
    have hlogN := Real.log_pos (show (1 : ℝ) < N by linarith)
    have htotal := le_of_abs_le (hM (N : ℝ) hN')
    rw [primesUpTo_nat] at htotal
    have hratio : C / Real.log (N : ℝ) ≤ C / Real.log 3 :=
      div_le_div_of_nonneg_left hC hlog3 (Real.log_le_log (by norm_num) hN')
    have ht (p : ℕ) (hp : p ∈ S) :
        Real.log (N : ℝ) * (1 / (p : ℝ)) ≤ 4 * (Real.log (p : ℝ) / (p : ℝ)) := by
      have hh : (N : ℝ) < (p : ℝ) ^ 4 := by exact_mod_cast hlarge p hp
      have hl := Real.log_lt_log (show (0 : ℝ) < N by linarith) hh
      rw [Real.log_pow] at hl
      push_cast at hl
      rw [mul_one_div, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hl.le (by positivity)
    have hsum := sum_le_sum ht
    simp only [← mul_sum] at hsum
    have hsum' := sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)) (fun p hp _ =>
        div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le))
          (by positivity))
    have hb : (∑ p ∈ S, 1 / (p : ℝ)) ≤ 4 * (1 + C / Real.log (N : ℝ)) := by
      have h := hsum.trans (mul_le_mul_of_nonneg_left hsum' (by norm_num))
      have h' : (∑ p ∈ S, 1 / (p : ℝ)) * Real.log (N : ℝ) ≤
          4 * (Real.log (N : ℝ) + C) := by
        rw [mul_comm]
        exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
      apply (le_div_iff₀ hlogN).2 at h'
      convert h' using 1
      field_simp
    linarith
  · have hs : S ⊆ ({2} : Finset ℕ) := by
      intro p hp
      have := (hmem p hp).2.two_le
      have := (hmem p hp).1
      simpa using (show p = 2 by omega)
    have hh := sum_le_sum_of_subset_of_nonneg hs (f := fun p : ℕ => 1 / (p : ℝ))
      (fun _ _ _ => by positivity)
    have hh' : (∑ p ∈ S, 1 / (p : ℝ)) ≤ (1 / 2 : ℝ) := by simpa only
      [sum_singleton, Nat.cast_ofNat] using hh
    linarith [show 0 ≤ C / Real.log 3 by positivity]

private theorem squaredSum_le {S : Finset ℕ} {f g : ℕ → ℝ}
    (h : ∀ p ∈ S, |f p| ≤ g p) :
    (∑ p ∈ S, f p) ^ 2 ≤ (∑ p ∈ S, g p) ^ 2 := by
  rw [← sq_abs (∑ p ∈ S, f p)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum h)) 2

private theorem largeFirstPowers (N : ℕ) (hN : 0 < N) (S : Finset ℕ) (e : ℕ → ℝ)
    (hsub : S ⊆ N.primesLE) (hlarge : ∀ p ∈ S, N < p ^ 4)
    (he : (∑ p ∈ S, e p ^ 2 / (p : ℝ)) ≤ 1)
    (K : ℝ) (hK : (∑ p ∈ S, 1 / (p : ℝ)) ≤ K) :
    average N (fun n => (∑ p ∈ S, e p * (divides p n - 1 / (p : ℝ))) ^ 2) ≤
      2 * (4 + K) := by
  have hp (p : ℕ) (hp : p ∈ S) := (Nat.mem_primesLE.mp (hsub hp)).2
  let f (n : ℕ) := ∑ p ∈ S, e p * divides p n
  let b := ∑ p ∈ S, e p / (p : ℝ)
  have hf : average N (fun n => f n ^ 2) ≤ 4 :=
    (ComplexShiftLimits.DivisorVariance.largePrimeSecondMoment N S e hN
      (fun p hm => ⟨hp p hm, hlarge p hm⟩)).trans (by linarith)
  have hb : b ^ 2 ≤ K := by
    apply (squaredSum_le (g := fun p => |e p| * (1 / (p : ℝ))) ?_).trans
    · have hc := weighted_cauchy S e (fun p => 1 / (p : ℝ)) (fun p hm => (hp p hm).pos)
      have hterm (p : ℕ) (hm : p ∈ S) : (p : ℝ) * (1 / (p : ℝ)) ^ 2 = 1 / (p : ℝ) := by
        have hpr : (0 : ℝ) < p := by exact_mod_cast (hp p hm).pos
        field_simp
      rw [sum_congr rfl hterm] at hc
      exact hc.trans (by simpa using mul_le_mul he hK (by positivity) (by norm_num : (0 : ℝ) ≤ 1))
    · intro p _
      rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p), mul_one_div]
  calc
    _ = average N (fun n => (f n + -b) ^ 2) := by
      apply average_congr
      intro n _
      simp only [f, b, ← sub_eq_add_neg, mul_sub, sum_sub_distrib, mul_one_div]
    _ ≤ 2 * (4 + K) := (average_sq_add N f (fun _ => -b)).trans (by
      rw [average_const hN, neg_sq]
      linarith)

private theorem repeatedSum (N : ℕ) (S : Finset ℕ) (e : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (he : (∑ p ∈ S, e p ^ 2 / (p : ℝ)) ≤ 1)
    (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hdiag : ∀ p ∈ S, average N (fun n => (repeats p n : ℝ) ^ 2) ≤ C / (p : ℝ) ^ 2)
    (hoff : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      average N (fun n => (repeats p n : ℝ) * (repeats q n : ℝ)) ≤
        D / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) :
    average N (fun n => (∑ p ∈ S, e p * (repeats p n : ℝ)) ^ 2) ≤ C + D := by
  let a (p : ℕ) : ℝ := |e p| / (p : ℝ) ^ 2
  let d (p : ℕ) : ℝ := C * (e p ^ 2 / (p : ℝ))
  calc
    _ ≤ average N (fun n => (∑ p ∈ S, |e p| * (repeats p n : ℝ)) ^ 2) := by
      apply average_mono
      intro n _
      apply squaredSum_le
      intro p _
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (repeats p n : ℝ) by positivity)]
    _ = ∑ p ∈ S, ∑ q ∈ S, (|e p| * |e q|) *
        average N (fun n => (repeats p n : ℝ) * (repeats q n : ℝ)) := by
      calc
        _ = average N (fun n => ∑ p ∈ S, ∑ q ∈ S,
            (|e p| * |e q|) * ((repeats p n : ℝ) * (repeats q n : ℝ))) := by
          apply average_congr
          intro n _
          rw [pow_two, sum_mul]
          apply sum_congr rfl
          intro p _
          rw [mul_sum]
          exact sum_congr rfl (fun q _ => by ring)
        _ = _ := by simp_rw [average_sum, average_mul]
    _ ≤ ∑ p ∈ S, ∑ q ∈ S, ((if p = q then d p else 0) + D * (a p * a q)) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases hpq : p = q
      · subst q
        rw [ite_eq_left rfl]
        have hpr : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
        have hh : C / (p : ℝ) ^ 2 ≤ C / (p : ℝ) :=
          div_le_div_of_nonneg_left hC (by linarith) (by nlinarith)
        apply le_trans _ (le_add_of_nonneg_right (show 0 ≤ D * (a p * a p) by dsimp [a]; positivity))
        rw [← pow_two, sq_abs]
        have h := mul_le_mul_of_nonneg_left ((hdiag p hp).trans hh) (sq_nonneg (e p))
        rw [show (fun n => (repeats p n : ℝ) * (repeats p n : ℝ)) =
            (fun n => (repeats p n : ℝ) ^ 2) by simp only [pow_two]]
        exact h.trans_eq (by dsimp [d]; ring)
      · rw [ite_eq_right hpq, zero_add]
        apply (mul_le_mul_of_nonneg_left (hoff p hp q hq hpq) (by positivity)).trans_eq
        dsimp [a]
        ring
    _ = (∑ p ∈ S, d p) + D * (∑ p ∈ S, a p) ^ 2 := by
      simp only [sum_add_distrib]
      congr 1
      · exact sum_congr rfl (fun p hp => by simp [hp])
      · simp only [mul_sum, sum_mul, pow_two]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [mul_comm (a p) (a q)]
    _ ≤ C + D := by
      rw [show (∑ p ∈ S, d p) = C * ∑ p ∈ S, e p ^ 2 / (p : ℝ) by simp [d, mul_sum]]
      have h := weightedReciprocalSquare_le S e hS he
      have h₁ := mul_le_mul_of_nonneg_left he hC
      change (∑ p ∈ S, a p) ^ 2 ≤ 1 at h
      have h₂ := mul_le_mul_of_nonneg_left h hD
      linarith

private theorem centerShift (S : Finset ℕ) (e : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime) (he : (∑ p ∈ S, e p ^ 2 / (p : ℝ)) ≤ 1) :
    (∑ p ∈ S, e p * (1 / (p : ℝ) - 1 / ((p : ℝ) - 1))) ^ 2 ≤ 4 := by
  have h := weightedReciprocalSquare_le S e hS he
  calc
    _ ≤ (∑ p ∈ S, 2 * (|e p| / (p : ℝ) ^ 2)) ^ 2 := by
      apply squaredSum_le
      intro p hp
      have hpr : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
      have hd : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
      rw [abs_mul, abs_sub_comm, center_difference (hS p hp), abs_of_nonneg (one_div_nonneg.mpr hd.le)]
      have hp0 : 0 < (p : ℝ) ^ 2 := by positivity
      calc
        _ ≤ |e p| * (2 / (p : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [div_le_div_iff₀ hd hp0]
          nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) by positivity) (sub_nonneg.mpr hpr)]
        _ = _ := by ring
    _ ≤ 4 := by
      rw [← mul_sum, mul_pow]
      linarith

/-- The two first-power bands, repeated powers, and the change of centre have
uniform second-moment bounds. -/
theorem centeredValuationSecondMoment : centeredValuationSecondMomentStatement := by
  obtain ⟨C, hC, hdiag⟩ := repeatedPrimeSecondMoment
  obtain ⟨D, hD, hoff⟩ := distinctRepeatedPrimeMoment
  obtain ⟨K, hK, hmass⟩ := largeReciprocalMass
  refine ⟨2 * (2 * (4 + 2 * (4 + K)) + 2 * (C + D + 4)), by positivity, ?_⟩
  intro N hN e he
  let P := N.primesLE
  let S := P.filter (fun p => p ^ 4 ≤ N)
  let L := P.filter (fun p => ¬ p ^ 4 ≤ N)
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hsub (T : Finset ℕ) (hT : T ⊆ P) :
      (∑ p ∈ T, e p ^ 2 / (p : ℝ)) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg hT (fun _ _ _ => by positivity)).trans he
  let f (n : ℕ) := ∑ p ∈ S, e p * (divides p n - 1 / (p : ℝ))
  let g (n : ℕ) := ∑ p ∈ L, e p * (divides p n - 1 / (p : ℝ))
  let r (n : ℕ) := ∑ p ∈ P, e p * (repeats p n : ℝ)
  let b := ∑ p ∈ P, e p * (1 / (p : ℝ) - 1 / ((p : ℝ) - 1))
  have hsmall : average N (fun n => f n ^ 2) ≤ 4 :=
    smallFirstPowers N hN S e
      (fun p hp => ⟨hP p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
      (hsub S (filter_subset _ _))
  have hlarge (p : ℕ) (hp : p ∈ L) : N < p ^ 4 := lt_of_not_ge (mem_filter.mp hp).2
  have hbig : average N (fun n => g n ^ 2) ≤ 2 * (4 + K) :=
    largeFirstPowers N hN L e (filter_subset _ _) hlarge (hsub L (filter_subset _ _))
      K (hmass N L (filter_subset _ _) hlarge)
  have hr : average N (fun n => r n ^ 2) ≤ C + D :=
    repeatedSum N P e hP he C D hC.le hD.le
      (fun p hp => hdiag N hN p (hP p hp)) (fun p hp q hq => hoff N hN p q (hP p hp) (hP q hq))
  have hb : b ^ 2 ≤ 4 := centerShift P e hP he
  have hsplit (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
      (primeExponent p n : ℝ) - divides p n = (repeats p n : ℝ) := by
    change (n.factorization p : ℝ) - divides p n = ((n.factorization p - 1 : ℕ) : ℝ)
    by_cases hd : p ∣ n
    · have hv := (hp.dvd_iff_one_le_factorization hn).1 hd
      simp [divides, hd, Nat.cast_sub hv]
    · have hz : n.factorization p = 0 := by
        have h := hp.dvd_iff_one_le_factorization hn
        omega
      simp [divides, hd, hz]
  change average N (fun n =>
    (∑ p ∈ P, e p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1))) ^ 2) ≤ _
  calc
    _ = average N (fun n => ((f n + g n) + (r n + b)) ^ 2) := by
      apply average_congr
      intro n hn
      congr 1
      have hfg : f n + g n = ∑ p ∈ P, e p * (divides p n - 1 / (p : ℝ)) :=
        sum_filter_add_sum_filter_not P (fun p => p ^ 4 ≤ N) _
      rw [hfg]
      simp only [r, b, ← sum_add_distrib]
      apply sum_congr rfl
      intro p hp
      have hs := hsplit p n (hP p hp) (Nat.ne_of_gt (mem_Icc.mp hn).1)
      linear_combination e p * hs
    _ ≤ _ := by
      have h₁ := average_sq_add N f g
      have h₂ := average_sq_add N r (fun _ => b)
      rw [average_const hN] at h₂
      exact (average_sq_add N (fun n => f n + g n) (fun n => r n + b)).trans (by linarith)

end ArithmeticShiftLaws.AdditiveMoment
