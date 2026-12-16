import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Arithmetic.RotationTail
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits.RotationTail

noncomputable section

open RotationTailData ValuationCostSpec

private theorem tail_mem {p B N : ℕ} (hp : p ∈ tailPrimes B N) :
    p.Prime ∧ B < p := ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2⟩

private theorem angle_sq_le (w : Phase) (p : ℕ) :
    angle w p ^ 2 ≤ (Real.pi ^ 2 / 4) * ‖1 - (w p : ℂ)‖ ^ 2 := by
  let z : Circle := w p
  change (Complex.arg (z : ℂ)) ^ 2 ≤ _ * ‖1 - (z : ℂ)‖ ^ 2
  have hc := Real.cos_le_one_sub_mul_cos_sq (Complex.abs_arg_le_pi (z : ℂ))
  have hre : Real.cos (Complex.arg (z : ℂ)) = (z : ℂ).re := by
    simpa only [Circle.norm_coe, one_mul] using Complex.norm_mul_cos_arg (z : ℂ)
  rw [hre] at hc
  rw [norm_sub_rev, Complex.norm_sub_one_sq_eq_of_norm_eq_one (Circle.norm_coe z)]
  have hπ : 0 < Real.pi ^ 2 := by positivity
  have hl : 2 * (Complex.arg (z : ℂ)) ^ 2 ≤ Real.pi ^ 2 * (1 - (z : ℂ).re) := by
    have := (div_le_iff₀ hπ).mp (show
        2 * (Complex.arg (z : ℂ)) ^ 2 / Real.pi ^ 2 ≤ 1 - (z : ℂ).re by
      rw [mul_div_right_comm]
      linarith)
    linarith
  linarith

private theorem angleWeight_nonneg (w : Phase) (p : ℕ) : 0 ≤ angleWeight w p := by
  unfold angleWeight
  split_ifs
  · exact div_nonneg (sq_nonneg _) (Nat.cast_nonneg p)
  · exact le_rfl

private theorem angleWeight_le (w : Phase) (p : ℕ) :
    angleWeight w p ≤ (Real.pi ^ 2 / 4) * chordWeight w p := by
  by_cases hp : p.Prime
  · simp only [angleWeight, chordWeight, ite_eq_left hp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (angle_sq_le w p) (Nat.cast_nonneg p)
  · simp [angleWeight, chordWeight, hp]

theorem phaseAngles : RotationTailSpec.phaseAngles := by
  intro w
  constructor
  · intro p
    exact ⟨Circle.exp_arg (w p), Complex.abs_arg_le_pi (w p : ℂ)⟩
  · intro hs
    have hm : Summable (fun p ↦ (Real.pi ^ 2 / 4) * chordWeight w p) := hs.mul_left _
    exact Summable.of_nonneg_of_le (angleWeight_nonneg w) (angleWeight_le w) hm

private theorem average_mono {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 N, f n ≤ g n) : average N f ≤ average N g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg N)

private theorem average_congr {N : ℕ} {f g : ℕ → ℝ}
    (h : ∀ n ∈ Icc 1 N, f n = g n) : average N f = average N g := by
  unfold average
  rw [sum_congr rfl h]

private theorem average_add (N : ℕ) (f g : ℕ → ℝ) :
    average N (fun n ↦ f n + g n) = average N f + average N g := by
  simp [average, sum_add_distrib, add_div]

private theorem average_sum {ι : Type*} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℝ) :
    average N (fun n ↦ ∑ i ∈ s, f i n) = ∑ i ∈ s, average N (f i) := by
  unfold average
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

private theorem average_mul (N : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    average N (fun n ↦ a * f n) = a * average N f := by
  unfold average
  rw [← mul_div_assoc, mul_sum]

private theorem average_const {N : ℕ} (hN : 0 < N) (a : ℝ) :
    average N (fun _ ↦ a) = a := by
  have hcard : #(Icc 1 N) = N := by simp
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp [average, hcard, nsmul_eq_mul, hn]

private theorem average_divides (N d : ℕ) :
    average N (divides d) = (↑(N / d : ℕ) : ℝ) / N := by
  have he : Icc 1 N = Ioc 0 N := by ext n; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  simp [average, divides, he, Nat.Ioc_filter_dvd_card_eq_div]

private theorem divides_bounds (N d : ℕ) (hN : 0 < N) (hd : 0 < d) :
    1 / (d : ℝ) - 1 / (N : ℝ) ≤ average N (divides d) ∧
      average N (divides d) ≤ 1 / (d : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hNat : N < (N / d : ℕ) * d + d := by
    have hm := Nat.mod_lt N hd
    have he := Nat.mod_add_div N d
    rw [mul_comm d] at he
    omega
  have hl : (N : ℝ) < (↑(N / d : ℕ) : ℝ) * d + d := by exact_mod_cast hNat
  have hu : (↑(N / d : ℕ) : ℝ) * d ≤ (N : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self N d
  rw [average_divides]
  constructor
  · apply (le_div_iff₀ hN').2
    apply (le_of_lt ?_)
    calc
      (1 / (d : ℝ) - 1 / (N : ℝ)) * N = (N : ℝ) / d - 1 := by
        field_simp
      _ < _ := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hd']
        linarith
  · apply (div_le_iff₀ hN').2
    rwa [one_div_mul_eq_div, le_div_iff₀ hd']

private theorem chord_le_two (z : Circle) : ‖1 - (z : ℂ)‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans (by simp; norm_num)

theorem primePowerError : RotationTailSpec.primePowerError := by
  intro w B N hN
  refine (ValuationCost.indicatorMeanError N _ w hN (fun p hp ↦ (tail_mem hp).1)).trans ?_
  rw [indicatorCost, mul_sum]
  apply sum_le_sum
  intro p hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (tail_mem hp).1.two_le
  have hpos : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos (by linarith) (by linarith)
  calc
    _ ≤ 2 / ((p : ℝ) * ((p : ℝ) - 1)) :=
      div_le_div_of_nonneg_right (chord_le_two _) hpos.le
    _ ≤ _ := by
      have hp0 : (0 : ℝ) < p := by linarith
      rw [mul_one_div, div_le_div_iff₀ hpos (sq_pos_of_ne_zero hp0.ne')]
      nlinarith

private theorem extend_apply (w : Phase) (n : ℤ) :
    w.zeroExtend n = if 0 < n then (w n.toNat : ℂ) else 0 := rfl

private theorem error_le_two (w : Phase) (B N : ℕ) (n : ℤ) : error w B N n ≤ 2 := by
  unfold error
  rw [extend_apply, extend_apply]
  split_ifs
  · exact (norm_sub_le _ _).trans (by simp; norm_num)
  · simp

theorem endpointError : RotationTailSpec.endpointError := by
  intro w B N h hN
  simpa only [shiftedError, add_zero] using
    ValuationCost.endpointMeanError N h (error w B N) 2 hN
      (fun n ↦ norm_nonneg _) (error_le_two w B N)

private theorem average_centered_product {N p q : ℕ} (hN : 0 < N) :
    average N (fun n ↦ (divides p n - 1 / (p : ℝ)) *
      (divides q n - 1 / (q : ℝ))) =
      average N (fun n ↦ divides p n * divides q n) -
        (1 / (q : ℝ)) * average N (divides p) -
        (1 / (p : ℝ)) * average N (divides q) +
        (1 / (p : ℝ)) * (1 / (q : ℝ)) := by
  calc
    _ = average N (fun n ↦ divides p n * divides q n +
        (-(1 / (q : ℝ))) * divides p n +
        (-(1 / (p : ℝ))) * divides q n +
        (1 / (p : ℝ)) * (1 / (q : ℝ))) := by
      apply average_congr
      intros
      ring
    _ = _ := by rw [average_add, average_add, average_add, average_mul, average_mul,
      average_const hN]; ring

private theorem divides_mul_of_distinct {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) : divides p n * divides q n = divides (p * q) n := by
  have he : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
    ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right p q) h, dvd_trans (dvd_mul_left q p) h⟩,
      fun h ↦ ((Nat.coprime_primes hp hq).2 hpq).mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  simp [divides, he]
  split_ifs <;> simp_all

private theorem centered_off_diagonal {N p q : ℕ} (hN : 0 < N)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    |average N (fun n ↦ (divides p n - 1 / (p : ℝ)) *
      (divides q n - 1 / (q : ℝ)))| ≤ 3 / (N : ℝ) := by
  have hp' : 0 ≤ 1 / (p : ℝ) := by positivity
  have hq' : 0 ≤ 1 / (q : ℝ) := by positivity
  have hpp : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have hqp : (1 : ℝ) ≤ q := by exact_mod_cast hq.one_lt.le
  have hp1 : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hpp (by positivity)
  have hq1 : 1 / (q : ℝ) ≤ 1 := div_le_one_of_le₀ hqp (by positivity)
  have hP := divides_bounds N p hN hp.pos
  have hQ := divides_bounds N q hN hq.pos
  have hPQ := divides_bounds N (p * q) hN (Nat.mul_pos hp.pos hq.pos)
  rw [Nat.cast_mul, ← one_div_mul_one_div] at hPQ
  rw [average_centered_product hN, average_congr (fun _ _ ↦ divides_mul_of_distinct hp hq hpq)]
  have h1 := mul_le_mul_of_nonneg_left hP.1 hq'
  have h2 := mul_le_mul_of_nonneg_left hP.2 hq'
  have h3 := mul_le_mul_of_nonneg_left hQ.1 hp'
  have h4 := mul_le_mul_of_nonneg_left hQ.2 hp'
  have h5 := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ 1 / (N : ℝ) by positivity)
  have h6 := mul_le_mul_of_nonneg_right hq1 (show 0 ≤ 1 / (N : ℝ) by positivity)
  change |average N (divides (p * q)) - (1 / (q : ℝ)) * average N (divides p) -
    (1 / (p : ℝ)) * average N (divides q) + (1 / (p : ℝ)) * (1 / (q : ℝ))| ≤ _
  have h0 : 0 ≤ 1 / (N : ℝ) := by positivity
  apply abs_le.mpr
  constructor
  · linear_combination hPQ.1 + h2 + h4 + 2 * h0
  · linear_combination hPQ.2 + h1 + h3 + h5 + h6 + h0

private theorem centered_diagonal {N p : ℕ} (hN : 0 < N) (hp : p.Prime) :
    average N (fun n ↦ (divides p n - 1 / (p : ℝ)) ^ 2) ≤ 1 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ha : 0 ≤ 1 / (p : ℝ) := by positivity
  have ha2 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  calc
    _ = average N (fun n ↦ (1 - 2 * (1 / (p : ℝ))) * divides p n + (1 / (p : ℝ)) ^ 2) := by
      apply average_congr
      intro n _
      unfold divides
      split_ifs <;> ring
    _ ≤ (1 - 2 * (1 / (p : ℝ))) * (1 / (p : ℝ)) + (1 / (p : ℝ)) ^ 2 := by
      rw [average_add, average_mul, average_const hN]
      exact add_le_add (mul_le_mul_of_nonneg_left (divides_bounds N p hN hp.pos).2
        (show 0 ≤ 1 - 2 * (1 / (p : ℝ)) by linarith)) le_rfl
    _ ≤ _ := by nlinarith [sq_nonneg (1 / (p : ℝ))]

private theorem small_card_pow (B N : ℕ) : (smallPrimes B N).card ^ 4 ≤ N := by
  let s := smallPrimes B N
  change s.card ^ 4 ≤ N
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · have hm := max'_mem s hs
    have hmax : s.max' hs ^ 4 ≤ N := (mem_filter.mp hm).2
    have hcard : s.card ≤ s.max' hs := by
      have hsub : s ⊆ Icc 1 (s.max' hs) := fun p hp ↦ mem_Icc.2
        ⟨(tail_mem (mem_filter.mp hp).1).1.one_lt.le, le_max' s p hp⟩
      simpa using card_le_card hsub
    exact (Nat.pow_le_pow_left hcard _).trans hmax

private theorem smallSecondMomentExplicit (w : Phase) (B N : ℕ) (hN : 0 < N) :
    average N (fun n ↦ (∑ p ∈ smallPrimes B N,
      angle w p * (divides p n - 1 / (p : ℝ))) ^ 2) ≤
        ∑ p ∈ smallPrimes B N, angleWeight w p + 3 * Real.pi ^ 2 / Real.sqrt (N : ℝ) := by
  let s := smallPrimes B N
  let x (p n : ℕ) := divides p n - 1 / (p : ℝ)
  have hprime {p : ℕ} (hp : p ∈ s) := (tail_mem (mem_filter.mp hp).1).1
  have hpi (p : ℕ) : |angle w p| ≤ Real.pi := (phaseAngles w).1 p |>.2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (s.card : ℝ) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    apply (Real.le_sqrt (by positivity) hN'.le).2
    rw [← pow_mul]
    exact_mod_cast small_card_pow B N
  have hsqrt := Real.sq_sqrt hN'.le
  have hsqrt_pos := Real.sqrt_pos.2 hN'
  calc
    _ = ∑ p ∈ s, ∑ q ∈ s, (angle w p * angle w q) *
        average N (fun n ↦ x p n * x q n) := by
      change average N (fun n ↦ (∑ p ∈ s, angle w p * x p n) ^ 2) = _
      calc
        _ = average N (fun n ↦ ∑ p ∈ s, ∑ q ∈ s,
            (angle w p * angle w q) * (x p n * x q n)) := by
          apply average_congr
          intro n _
          rw [pow_two, sum_mul]
          apply sum_congr rfl
          intro p _
          rw [mul_sum]
          apply sum_congr rfl
          intro q _
          ring
        _ = _ := by
          rw [average_sum]
          apply sum_congr rfl
          intro p _
          rw [average_sum]
          apply sum_congr rfl
          intro q _
          exact average_mul N _ _
    _ ≤ ∑ p ∈ s, ∑ q ∈ s, ((if p = q then angleWeight w p else 0) +
        3 * Real.pi ^ 2 / (N : ℝ)) := by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      by_cases he : p = q
      · subst q
        simp only [ite_true, angleWeight, ite_eq_left (hprime hp)]
        have hd := centered_diagonal hN (hprime hp)
        have hm := mul_le_mul_of_nonneg_left hd (sq_nonneg (angle w p))
        change angle w p * angle w p * average N (fun n ↦ x p n * x p n) ≤ _
        rw [← pow_two]
        have hm' : angle w p ^ 2 * average N (fun n ↦ x p n * x p n) ≤
            angleWeight w p := by
          rw [angleWeight, ite_eq_left (hprime hp), div_eq_mul_one_div]
          simpa only [x, pow_two] using hm
        rw [angleWeight, ite_eq_left (hprime hp)] at hm'
        exact hm'.trans (le_add_of_nonneg_right (by positivity))
      · rw [ite_eq_right he, zero_add]
        have hm := centered_off_diagonal hN (hprime hp) (hprime hq) he
        calc
          _ ≤ |(angle w p * angle w q) * average N (fun n ↦ x p n * x q n)| := le_abs_self _
          _ ≤ (Real.pi * Real.pi) * (3 / (N : ℝ)) := by
            simp only [abs_mul]
            exact mul_le_mul (mul_le_mul (hpi p) (hpi q) (abs_nonneg _) Real.pi_pos.le)
              hm (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = (∑ p ∈ s, angleWeight w p) + (s.card : ℝ) ^ 2 * (3 * Real.pi ^ 2 / (N : ℝ)) := by
      simp [sum_add_distrib, nsmul_eq_mul, pow_two, mul_assoc]
    _ ≤ _ := by
      apply add_le_add le_rfl
      calc
        _ ≤ Real.sqrt (N : ℝ) * (3 * Real.pi ^ 2 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
        _ = _ := by
          field_simp [hN'.ne', hsqrt_pos.ne']
          exact hsqrt


theorem smallSecondMoment : RotationTailSpec.smallSecondMoment :=
  ⟨3 * Real.pi ^ 2, by positivity, smallSecondMomentExplicit⟩

private theorem large_divisors_card {B N n : ℕ} (hn : n ∈ Icc 1 N) :
    ((largePrimes B N).filter (fun p ↦ p ∣ n)).card ≤ 4 := by
  let t := (largePrimes B N).filter (fun p ↦ p ∣ n)
  change t.card ≤ 4
  by_contra! ht
  have hne : t.Nonempty := card_pos.mp (by omega)
  obtain ⟨hn1, hnN⟩ := mem_Icc.mp hn
  have hsub : t ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hlarge, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨(tail_mem (mem_filter.mp hlarge).1).1, hd, by omega⟩
  have hd : (∏ p ∈ t, p) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ hsub) (Nat.prod_primeFactors_dvd n)
  have hprod := (Nat.le_of_dvd hn1 hd).trans hnN
  have hlt : N ^ t.card < (∏ p ∈ t, p) ^ 4 := by
    rw [← prod_pow, ← prod_const]
    exact prod_lt_prod_of_nonempty₀ (fun _ _ ↦ hn1.trans hnN)
      (fun p hp ↦ (mem_filter.mp (mem_filter.mp hp).1).2) hne
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hprod 4).trans
    (Nat.pow_le_pow_right (hn1.trans hnN) (by omega)))) hlt

theorem largeSecondMoment : RotationTailSpec.largeSecondMoment := by
  intro w B N hN
  let s := largePrimes B N
  calc
    _ ≤ average N (fun n ↦ 4 * ∑ p ∈ s, angle w p ^ 2 * divides p n) := by
      apply average_mono
      intro n hn
      let t := s.filter (fun p ↦ p ∣ n)
      have hs : (∑ p ∈ s, angle w p * divides p n) = ∑ p ∈ t, angle w p := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        unfold divides
        split_ifs <;> simp
      have hs' : (∑ p ∈ s, angle w p ^ 2 * divides p n) = ∑ p ∈ t, angle w p ^ 2 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro p _
        unfold divides
        split_ifs <;> simp
      rw [hs, hs']
      exact (sq_sum_le_card_mul_sum_sq (s := t) (f := angle w)).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast large_divisors_card (B := B) hn)
          (sum_nonneg fun _ _ ↦ sq_nonneg _))
    _ ≤ _ := by
      rw [average_mul, average_sum]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro p hp
      have hprime := (tail_mem (mem_filter.mp hp).1).1
      rw [average_mul, angleWeight, ite_eq_left hprime, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (divides_bounds N p hN hprime.pos).2 (sq_nonneg _)


open private phase_as_product from MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.ValuationCost

private theorem truncate_as_product (w : Phase) (B N n : ℕ) (hn : n ∈ Icc 1 N) :
    (truncate w B n : ℂ) =
      ∏ p ∈ (primesUpTo N).filter (fun p ↦ p ≤ B), (w p : ℂ) ^ n.factorization p := by
  rw [phase_as_product (truncate w B) N n hn, prod_filter]
  apply prod_congr rfl
  intro p hp
  have hprime := (mem_filter.mp hp).2
  rw [truncate, Phase.ofPrimeValues_apply_prime _ _ hprime]
  split_ifs <;> simp

private theorem phase_eq_truncate_mul_tail (w : Phase) (B N n : ℕ) (hn : n ∈ Icc 1 N) :
    (w n : ℂ) = (truncate w B n : ℂ) *
      ∏ p ∈ tailPrimes B N, (w p : ℂ) ^ n.factorization p := by
  rw [truncate_as_product w B N n hn, phase_as_product w N n hn]
  simpa only [tailPrimes, not_le] using
    (prod_filter_mul_prod_filter_not (primesUpTo N) (fun p ↦ p ≤ B)
      (fun p ↦ (w p : ℂ) ^ n.factorization p)).symm

private theorem circle_exp_sum (s : Finset ℕ) (f : ℕ → ℝ) :
    Circle.exp (∑ p ∈ s, f p) = ∏ p ∈ s, Circle.exp (f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => rw [sum_insert hp, prod_insert hp, Circle.exp_add, ih]

private theorem indicator_as_exp (w : Phase) (s : Finset ℕ) (n : ℕ) :
    (∏ p ∈ s, if p ∣ n then (w p : ℂ) else 1) =
      (Circle.exp (∑ p ∈ s, angle w p * divides p n) : ℂ) := by
  rw [circle_exp_sum]
  change _ = Circle.coeHom (∏ p ∈ s, Circle.exp (angle w p * divides p n))
  rw [map_prod]
  apply prod_congr rfl
  intro p _
  unfold divides
  split_ifs <;> simp [angle, Circle.coeHom]; rfl

private theorem circle_exp_lipschitz (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - (Circle.exp b : ℂ)‖ ≤ |a - b| := by
  have he : Circle.exp a = Circle.exp (a - b) * Circle.exp b := by
    rw [← Circle.exp_add, sub_add_cancel]
  rw [he, Circle.coe_mul, ← sub_one_mul, norm_mul, Circle.norm_coe, mul_one,
    Circle.coe_exp, mul_comm _ Complex.I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem shiftedError_zero_le (w : Phase) (B N : ℕ) (hN : 0 < N) :
    shiftedError w B N 0 ≤ 4 * (∑ p ∈ tailPrimes B N, 1 / (p : ℝ) ^ 2) +
      Real.sqrt ((∑ p ∈ smallPrimes B N, angleWeight w p) + 3 * Real.pi ^ 2 / Real.sqrt (N : ℝ)) +
      Real.sqrt (4 * ∑ p ∈ largePrimes B N, angleWeight w p) := by
  -- The finite-prefix Cauchy--Schwarz bound converts each second moment to a mean.
  have habs (f : ℕ → ℝ) : average N (fun n ↦ |f n|) ≤ Real.sqrt (average N (fun n ↦ f n ^ 2)) := by
    have hf : 0 ≤ average N (fun n ↦ |f n|) := by
      exact div_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg N)
    have hg : 0 ≤ average N (fun n ↦ f n ^ 2) := by
      exact div_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
    apply (Real.le_sqrt hf hg).2
    have hcs := sq_sum_le_card_mul_sum_sq (s := Icc 1 N) (f := fun n ↦ |f n|)
    have hcard : #(Icc 1 N) = N := by simp
    rw [hcard] at hcs
    simp only [sq_abs] at hcs
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    unfold average
    rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hN'.ne')]
    convert hcs using 1
    field_simp
  let S (n : ℕ) := ∑ p ∈ smallPrimes B N, angle w p * (divides p n - 1 / (p : ℝ))
  let L (n : ℕ) := ∑ p ∈ largePrimes B N, angle w p * divides p n
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      error w B N n ≤ indicatorError (tailPrimes B N) w n + |S n| + |L n| := by
    have hn' : (0 : ℤ) < (n : ℤ) := by
      exact_mod_cast (mem_Icc.mp hn).1
    simp only [error, extend_apply, ite_eq_left hn', Int.toNat_natCast]
    rw [phase_eq_truncate_mul_tail w B N n hn, mul_comm (rotation w B N : ℂ),
      ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
    let d : ℂ := ∏ p ∈ tailPrimes B N, if p ∣ n then (w p : ℂ) else 1
    have ht : ‖(∏ p ∈ tailPrimes B N, (w p : ℂ) ^ n.factorization p) -
        (rotation w B N : ℂ)‖ ≤ indicatorError (tailPrimes B N) w n +
          ‖d - (rotation w B N : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ d _
    refine ht.trans ?_
    have hd : ‖d - (rotation w B N : ℂ)‖ ≤ |S n| + |L n| := by
      unfold d rotation
      rw [indicator_as_exp]
      refine (circle_exp_lipschitz _ _).trans ?_
      have hsum : (∑ p ∈ tailPrimes B N, angle w p * divides p n) =
          (∑ p ∈ smallPrimes B N, angle w p * divides p n) + L n := by
        simpa only [smallPrimes, L, largePrimes, not_le] using
          (sum_filter_add_sum_filter_not (tailPrimes B N) (fun p ↦ p ^ 4 ≤ N)
            (fun p ↦ angle w p * divides p n)).symm
      rw [hsum, show (∑ p ∈ smallPrimes B N, angle w p * divides p n) + L n -
          (∑ p ∈ smallPrimes B N, angle w p / (p : ℝ)) = S n + L n by
        simp only [S, mul_sub, sum_sub_distrib, div_eq_mul_inv, one_mul]; ring]
      exact abs_add_le _ _
    linarith
  have hsmall := smallSecondMomentExplicit w B N hN
  have hlarge := largeSecondMoment w B N hN
  calc
    _ ≤ average N (fun n ↦ indicatorError (tailPrimes B N) w n + |S n| + |L n|) := by
      simpa only [shiftedError, add_zero] using average_mono hpoint
    _ ≤ _ := by
      rw [average_add, average_add]
      exact add_le_add
        (add_le_add (primePowerError w B N hN) ((habs S).trans (Real.sqrt_le_sqrt hsmall)))
        ((habs L).trans (Real.sqrt_le_sqrt hlarge))


private theorem eventual_tail_sums {f : ℕ → ℝ} (hs : Summable f) (hf : ∀ n, 0 ≤ f n)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ B in atTop, ∀ s : Finset ℕ, (∀ p ∈ s, B < p) → ∑ p ∈ s, f p ≤ δ := by
  have ht : Tendsto (fun B : ℕ ↦ (∑' p, f p) - ∑ p ∈ range B, f p) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' p, f p)).sub hs.tendsto_sum_tsum_nat
  filter_upwards [(tendsto_order.1 ht).2 δ hδ] with B hB
  intro s hlarge
  have hd : Disjoint (range B) s := Finset.disjoint_left.mpr fun p hp hp' ↦
    (Nat.not_lt_of_ge ((hlarge p hp').le)) (mem_range.mp hp)
  have hu := hs.sum_le_tsum (range B ∪ s) (fun p _ ↦ hf p)
  rw [sum_union hd] at hu
  linarith

theorem approximation : RotationTailSpec.approximation := by
  intro w hw h ε hε
  have ha := (phaseAngles w).2 hw
  have hp : Summable (fun p : ℕ ↦ 1 / (p : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by decide)
  have haB := eventual_tail_sums ha (angleWeight_nonneg w)
    (show 0 < (ε / 8) ^ 2 by positivity)
  have hpB := eventual_tail_sums hp (fun _ ↦ by positivity) (show 0 < ε / 16 by positivity)
  have htN : Tendsto (fun N : ℕ ↦ 3 * Real.pi ^ 2 / Real.sqrt (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        |>.const_mul (3 * Real.pi ^ 2))
  have hhN : Tendsto (fun N : ℕ ↦ 2 * (h.natAbs : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * (h.natAbs : ℝ))
  filter_upwards [haB, hpB] with B hB hPB
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    (tendsto_order.1 htN).2 ((ε / 8) ^ 2) (by positivity),
    (tendsto_order.1 hhN).2 (ε / 4) (by positivity)] with N hN hsmall hshift
  have htail := hPB (tailPrimes B N) (fun _ hp ↦ (tail_mem hp).2)
  have hs := hB (smallPrimes B N) (fun _ hp ↦ (tail_mem (mem_filter.mp hp).1).2)
  have hl := hB (largePrimes B N) (fun _ hp ↦ (tail_mem (mem_filter.mp hp).1).2)
  have hsmall' :
      Real.sqrt ((∑ p ∈ smallPrimes B N, angleWeight w p) +
        3 * Real.pi ^ 2 / Real.sqrt (N : ℝ)) ≤ ε / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have hlarge' : Real.sqrt (4 * ∑ p ∈ largePrimes B N, angleWeight w p) ≤ ε / 4 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have hu := shiftedError_zero_le w B N hN
  have he := (le_abs_self _).trans (endpointError w B N h hN)
  linarith

end
end ShiftLimits.RotationTail
