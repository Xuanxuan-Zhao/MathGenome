import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.ValuationCost

open scoped BigOperators
open Finset

namespace ShiftLimits.ValuationCost

open ValuationCostSpec

noncomputable section

private theorem pos_cast {N : ℕ} (hN : 0 < N) : (0 : ℝ) < N := by
  exact_mod_cast hN

private theorem prime_cast {p : ℕ} (hp : p.Prime) : (1 : ℝ) < p := by
  exact_mod_cast hp.one_lt

private theorem sum_reciprocal_powers (x : ℝ) (hx : 1 < x) (L N : ℕ) :
    (∑ k ∈ range N, 1 / x ^ (k + L + 1)) ≤ (1 / x ^ L) / (x - 1) := by
  have hx0 : x ≠ 0 := by linarith
  have hid : ∀ N : ℕ,
      (∑ k ∈ range N, 1 / x ^ (k + L + 1)) * (x - 1) =
        1 / x ^ L - 1 / x ^ (N + L) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, add_mul, ih, Nat.succ_add, pow_succ]
      field_simp
      ring
  apply (le_div_iff₀ (sub_pos.mpr hx)).2
  rw [hid]
  exact sub_le_self _ (by positivity)

private theorem sum_truncated_valuation (N p L : ℕ) (hp : p.Prime) :
    (∑ n ∈ Icc 1 N, ((n.factorization p - L : ℕ) : ℝ)) ≤
      (N : ℝ) * ((1 / (p : ℝ) ^ L) / ((p : ℝ) - 1)) := by
  classical
  have hpoint (n : ℕ) (hn : n ∈ Icc 1 N) :
      ((n.factorization p - L : ℕ) : ℝ) =
        ∑ k ∈ range N, if p ^ (k + L + 1) ∣ n then (1 : ℝ) else 0 := by
    have hv := Nat.factorization_lt p (by have := (mem_Icc.mp hn).1; omega : n ≠ 0)
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    have hs : (range N).filter (fun k ↦ p ^ (k + L + 1) ∣ n) =
        range (n.factorization p - L) := by
      ext k
      rw [mem_filter, mem_range, mem_range, hp.pow_dvd_iff_le_factorization]
      · have := (mem_Icc.mp hn).2
        omega
      · have := (mem_Icc.mp hn).1
        omega
    rw [hs, card_range]
  calc
    _ = ∑ n ∈ Icc 1 N, ∑ k ∈ range N, if p ^ (k + L + 1) ∣ n then (1 : ℝ) else 0 :=
      sum_congr rfl hpoint
    _ = ∑ k ∈ range N, ((N / p ^ (k + L + 1) : ℕ) : ℝ) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      have he : Icc 1 N = Ioc 0 N := by ext n; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
      rw [he, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
        mul_one, Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ k ∈ range N, (N : ℝ) * (1 / (p : ℝ) ^ (k + L + 1)) := by
      apply sum_le_sum
      intro k _
      rw [mul_one_div, ← Nat.cast_pow]
      apply le_div_iff₀
        (pos_cast (Nat.pow_pos hp.pos))
        |>.2
      exact_mod_cast Nat.div_mul_le_self N (p ^ (k + L + 1))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_reciprocal_powers _ (prime_cast hp) L N)
        (Nat.cast_nonneg N)

theorem valuationMean : ValuationCostSpec.valuationMean := by
  intro N p hN hp
  unfold average
  apply (div_le_iff₀ (pos_cast hN)).2
  simpa [mul_comm] using sum_truncated_valuation N p 0 hp

private theorem excess_eq (p n : ℕ) :
    excess p n = n.factorization p - 1 := by
  by_cases hd : p ∣ n
  · simp [excess, hd]
  · have hv : n.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hd
    simp [excess, hd, hv]

theorem excessMean : ValuationCostSpec.excessMean := by
  intro N p hN hp
  unfold average
  apply (div_le_iff₀ (pos_cast hN)).2
  calc
    _ = ∑ n ∈ Icc 1 N, ((n.factorization p - 1 : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro n _
      change (↑(excess p n) : ℝ) = _
      rw [excess_eq]
    _ ≤ _ := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using sum_truncated_valuation N p 1 hp

private theorem shifted_average_le (N : ℕ) (h : ℤ) (f : ℕ → ℝ)
    (hN : 0 < N) (hf : ∀ n, 0 ≤ f n) :
    average N (fun n ↦ if 0 < (n : ℤ) + h then f ((n : ℤ) + h).toNat else 0) ≤
      ((N + h.toNat : ℕ) : ℝ) / (N : ℝ) * average (N + h.toNat) f := by
  classical
  let s := (Icc 1 N).filter (fun n : ℕ ↦ 0 < (n : ℤ) + h)
  let g : ℕ → ℕ := fun n ↦ ((n : ℤ) + h).toNat
  have hg : ∀ n ∈ s, (g n : ℤ) = (n : ℤ) + h := by
    intro n hn
    exact Int.toNat_of_nonneg (le_of_lt (mem_filter.mp hn).2)
  have hsub : s.image g ⊆ Icc 1 (N + h.toNat) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
    have hpos := (mem_filter.mp hn).2
    have hle := (mem_Icc.mp (mem_filter.mp hn).1).2
    have he := hg n hn
    have hh : h ≤ (h.toNat : ℤ) := by omega
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum : ∑ n ∈ s, f (g n) ≤ ∑ n ∈ Icc 1 (N + h.toNat), f n := by
    rw [← sum_image (show Set.InjOn g (↑s : Set ℕ) from by
      intro i hi j hj he
      have hgi := hg i hi
      have hgj := hg j hj
      omega)]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ hf n)
  have hM : (0 : ℝ) < ((N + h.toNat : ℕ) : ℝ) := pos_cast (by omega)
  unfold average
  rw [show ((N + h.toNat : ℕ) : ℝ) / (N : ℝ) *
      ((∑ n ∈ Icc 1 (N + h.toNat), f n) / ((N + h.toNat : ℕ) : ℝ)) =
      (∑ n ∈ Icc 1 (N + h.toNat), f n) / (N : ℝ) by field_simp]
  apply div_le_div_of_nonneg_right _ (le_of_lt (pos_cast hN))
  rw [← sum_filter]
  exact hsum

set_option maxHeartbeats 600000 in
theorem shiftedValuationMean : ValuationCostSpec.shiftedValuationMean := by
  intro N p h hN hp
  calc
    _ = average N (fun n ↦ if 0 < (n : ℤ) + h then
        (((n : ℤ) + h).toNat.factorization p : ℝ) else 0) := by
      congr 1
      funext n
      split_ifs with hh
      · rfl
      · have hz : ((n : ℤ) + h).toNat = 0 := by omega
        simp [hz]
    _ ≤ _ := (shifted_average_le N h _ hN (fun _ ↦ Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (valuationMean _ p (by omega) hp) (by positivity))

theorem shiftedValuationMeanWithinCutoff :
    ValuationCostSpec.shiftedValuationMeanWithinCutoff := by
  intro N p h hN hp hh
  have hbound : ((N + h.toNat : ℕ) : ℝ) / (N : ℝ) ≤ 2 := by
    apply (div_le_iff₀ (pos_cast hN)).2
    have ht : h.toNat ≤ N := by omega
    push_cast
    have : (h.toNat : ℝ) ≤ N := by exact_mod_cast ht
    linarith
  calc
    _ ≤ _ := shiftedValuationMean N p h hN hp
    _ ≤ 2 * (1 / ((p : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_right hbound (by have := prime_cast hp; positivity)
    _ = _ := by ring

private theorem norm_mul_sub_mul (x y z w : ℂ) (hx : ‖x‖ = 1) (hw : ‖w‖ = 1) :
    ‖x * z - y * w‖ ≤ ‖x - y‖ + ‖z - w‖ := by
  rw [show x * z - y * w = (x - y) * w + x * (z - w) by ring]
  simpa [norm_mul, hx, hw] using norm_add_le ((x - y) * w) (x * (z - w))

private theorem norm_pow_sub_pow (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (k : ℕ) :
    ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * ‖x - y‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ' x, pow_succ' y, Nat.cast_succ]
    calc
      _ ≤ ‖x - y‖ + ‖x ^ k - y ^ k‖ :=
        norm_mul_sub_mul _ _ _ _ hx (by simp [norm_pow, hy])
      _ ≤ _ := by linarith

private theorem norm_prod_sub_prod (S : Finset ℕ) (a b : ℕ → Circle) :
    ‖(∏ p ∈ S, (a p : ℂ)) - (∏ p ∈ S, (b p : ℂ))‖ ≤
      ∑ p ∈ S, ‖(a p : ℂ) - (b p : ℂ)‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, sum_insert hp]
    exact (norm_mul_sub_mul _ _ _ _ (Circle.norm_coe _) (by simp [norm_prod])).trans
      (add_le_add_right ih _)

private theorem phase_as_product (a : Phase) (N n : ℕ) (hn : n ∈ Icc 1 N) :
    (a n : ℂ) = ∏ p ∈ primesUpTo N, (a p : ℂ) ^ n.factorization p := by
  have ha : a = Phase.ofPrimeValues a := Phase.ext_on_primes fun p hp ↦
    (Phase.ofPrimeValues_apply_prime a p hp).symm
  conv_lhs => rw [ha]
  change ((n.factorization.prod (fun p k ↦ a p ^ k) : Circle) : ℂ) = _
  change Circle.coeHom (∏ p ∈ n.factorization.support, a p ^ n.factorization p) = _
  rw [map_prod]
  change (∏ p ∈ n.factorization.support, ((a p ^ n.factorization p : Circle) : ℂ)) = _
  simp only [Circle.coe_pow]
  apply prod_subset
  · intro p hp
    have hd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_lt.le,
      (Nat.le_of_dvd (mem_Icc.mp hn).1 hd).trans (mem_Icc.mp hn).2⟩, hprime⟩
  · intro p _ hp
    have hv := Finsupp.notMem_support_iff.mp hp
    rw [hv, pow_zero]

private theorem average_weighted_sum_le (N : ℕ) (hN : 0 < N) (S : Finset ℕ)
    (f : ℕ → ℝ) (w : ℕ → ℝ) (v : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (hw : ∀ p ∈ S, 0 ≤ w p)
    (hf : ∀ n ∈ Icc 1 N, f n ≤ ∑ p ∈ S, w p * v p n)
    (hv : ∀ p ∈ S, average N (v p) ≤ b p) :
    average N f ≤ ∑ p ∈ S, w p * b p := by
  calc
    _ ≤ average N (fun n ↦ ∑ p ∈ S, w p * v p n) :=
      div_le_div_of_nonneg_right (sum_le_sum hf) (le_of_lt (pos_cast hN))
    _ = ∑ p ∈ S, w p * average N (v p) := by
      unfold average
      simp only [div_eq_mul_inv]
      rw [sum_comm, sum_mul]
      simp_rw [← mul_sum, mul_assoc]
    _ ≤ _ := sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hv p hp) (hw p hp)

theorem phaseMeanError : ValuationCostSpec.phaseMeanError := by
  intro N a b hN
  unfold primeCost
  simp_rw [div_eq_mul_inv]
  apply average_weighted_sum_le N hN (primesUpTo N) _
    (fun p ↦ ‖(a p : ℂ) - (b p : ℂ)‖) (fun p n ↦ (n.factorization p : ℝ))
  · intro p _
    positivity
  · intro n hn
    rw [phase_as_product a N n hn, phase_as_product b N n hn]
    refine (norm_prod_sub_prod _ (fun p ↦ a p ^ n.factorization p)
      (fun p ↦ b p ^ n.factorization p)).trans ?_
    exact sum_le_sum fun p _ ↦ by
      simpa only [Circle.coe_pow, mul_comm] using
        norm_pow_sub_pow (a p) (b p) (Circle.norm_coe _) (Circle.norm_coe _) (n.factorization p)
  · intro p hp
    simpa [one_div] using valuationMean N p hN (mem_filter.mp hp).2

private theorem indicator_factor_error (a : Circle) (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ‖(a : ℂ) ^ n.factorization p - (if p ∣ n then (a : ℂ) else 1)‖ ≤
      ‖1 - (a : ℂ)‖ * (excess p n : ℝ) := by
  by_cases hd : p ∣ n
  · have hv := (hp.pow_dvd_iff_le_factorization hn (k := 1)).1 (by simpa using hd)
    have he : n.factorization p = (n.factorization p - 1) + 1 := by omega
    rw [ite_eq_left hd, excess_eq]
    conv_lhs => rw [he, pow_succ, ← sub_one_mul]
    rw [norm_mul, Circle.norm_coe, mul_one, mul_comm, norm_sub_rev (1 : ℂ)]
    simpa using norm_pow_sub_pow (a : ℂ) 1 (Circle.norm_coe _) (by simp)
      (n.factorization p - 1)
  · simp [hd, Nat.factorization_eq_zero_of_not_dvd hd, excess]

theorem indicatorMeanError : ValuationCostSpec.indicatorMeanError := by
  intro N S a hN hS
  unfold indicatorCost
  simp_rw [div_eq_mul_inv]
  apply average_weighted_sum_le N hN S _
    (fun p ↦ ‖1 - (a p : ℂ)‖) (fun p n ↦ (excess p n : ℝ))
  · intro p _
    positivity
  · intro n hn
    classical
    have he : (∏ p ∈ S, if p ∣ n then (a p : ℂ) else 1) =
        ∏ p ∈ S, (↑(if p ∣ n then a p else (1 : Circle)) : ℂ) := by
      apply prod_congr rfl
      intro p _
      split_ifs <;> rfl
    unfold indicatorError
    rw [he]
    refine (norm_prod_sub_prod S (fun p ↦ a p ^ n.factorization p)
      (fun p ↦ if p ∣ n then a p else 1)).trans ?_
    apply sum_le_sum
    intro p hp
    have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
    simpa only [Circle.coe_pow, apply_ite (fun z : Circle ↦ (z : ℂ)), Circle.coe_one] using
      indicator_factor_error (a p) p n (hS p hp) hn0
  · intro p hp
    simpa [one_div] using excessMean N p hN (hS p hp)

theorem shiftedPhaseMeanError : ValuationCostSpec.shiftedPhaseMeanError := by
  intro N h a b hN
  calc
    _ = average N (fun n ↦ if 0 < (n : ℤ) + h then
        ‖(a ((n : ℤ) + h).toNat : ℂ) - (b ((n : ℤ) + h).toNat : ℂ)‖ else 0) := by
      congr 1
      funext n
      change ‖(if 0 < (n : ℤ) + h then (a _ : ℂ) else 0) -
          (if 0 < (n : ℤ) + h then (b _ : ℂ) else 0)‖ = _
      split_ifs <;> simp
    _ ≤ _ := (shifted_average_le N h _ hN (fun _ ↦ norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (phaseMeanError _ a b (by omega)) (by positivity))

theorem shiftedIndicatorMeanError : ValuationCostSpec.shiftedIndicatorMeanError := by
  intro N h S a hN hS
  exact (shifted_average_le N h _ hN (fun _ ↦ norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (indicatorMeanError _ S a (by omega) hS) (by positivity))

private theorem sum_positive_prefix (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, f n = ∑ i ∈ range N, f (i + 1) := by
  have hs : Icc 1 N = (range N).image (fun i ↦ i + 1) := by
    ext n
    rw [mem_Icc, mem_image]
    constructor
    · intro hn
      exact ⟨n - 1, mem_range.mpr (by omega), by omega⟩
    · rintro ⟨i, hi, rfl⟩
      have := mem_range.mp hi
      omega
  rw [hs, sum_image (by intro i _ j _ hij; change i + 1 = j + 1 at hij; omega)]

theorem endpointMeanError : ValuationCostSpec.endpointMeanError := by
  intro N h f B hN hf0 hfB
  let T (z : ℤ) : ℝ := ∑ i ∈ range N, f ((i : ℤ) + 1 + z)
  have hstep (z : ℤ) : |T (z + 1) - T z| ≤ B := by
    let g (i : ℕ) : ℝ := f ((i : ℤ) + 1 + z)
    have he : T (z + 1) + g 0 = T z + g N := by
      calc
        _ = ∑ i ∈ range (N + 1), g i := by
          rw [sum_range_succ']
          unfold T
          congr 1
          apply sum_congr rfl
          intro i _
          congr 1
          push_cast
          ring
        _ = _ := sum_range_succ _ _
    rw [show T (z + 1) - T z = g N - g 0 by linarith]
    have hlo (i : ℕ) : 0 ≤ g i := hf0 _
    have hhi (i : ℕ) : g i ≤ B := hfB _
    exact abs_le.mpr ⟨by linarith [hlo N, hhi 0], by linarith [hhi N, hlo 0]⟩
  have hdist : |T h - T 0| ≤ B * (h.natAbs : ℝ) := by
    have hd (x y : ℤ) (C : ℝ) (hx : |T x - T y| ≤ B) (hy : |T y - T 0| ≤ C) :
        |T x - T 0| ≤ B + C := by
      rw [show T x - T 0 = (T x - T y) + (T y - T 0) by ring]
      exact (abs_add_le _ _).trans (add_le_add hx hy)
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg h
    · simp only [Int.natAbs_natCast]
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Nat.cast_succ, mul_add, mul_one]
        simpa only [add_comm] using hd _ _ _ (hstep n) ih
    · simp only [Int.natAbs_neg, Int.natAbs_natCast]
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [Nat.cast_succ, mul_add, mul_one]
        have hs : |T (-(↑n + 1)) - T (-(n : ℤ))| ≤ B := by
          rw [abs_sub_comm, show -(n : ℤ) = -(↑n + 1) + 1 by ring]
          exact hstep _
        simpa only [add_comm] using hd _ _ _ hs ih
  unfold average
  rw [sum_positive_prefix, sum_positive_prefix, ← sub_div, abs_div, abs_of_pos (pos_cast hN)]
  apply div_le_div_of_nonneg_right _ (le_of_lt (pos_cast hN))
  simpa only [T, Nat.cast_add, Nat.cast_one, add_zero] using hdist

end
end ShiftLimits.ValuationCost
