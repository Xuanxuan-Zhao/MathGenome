import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZBinomial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Finset Real
open scoped BigOperators

namespace LocalUniformity.ZBinomial

private theorem primesUpTo_eq_primesLE (Y : ℝ) :
    primesUpTo Y = Nat.primesLE ⌊Y⌋₊ := by
  rw [Nat.primesLE_eq_filter_Icc_one]
  rfl

private theorem theta_eq (Y : ℝ) : ZBinomialSpec.theta Y = Chebyshev.theta Y := by
  rw [ZBinomialSpec.theta, Chebyshev.theta_eq_sum_primesLE, primesUpTo_eq_primesLE]

/-- Mathlib's Chebyshev bounds come from binomial coefficients. The lower bound
has an error of order `√Y * log Y`, which is sublinear. -/
theorem theta_bounds_conditional : ZBinomialSpec.thetaBoundsStatement := by
  have hlog2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hsmall := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).bound
    (c := log 2 / 16) (by positivity)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hsmall
  refine ⟨log 2 / 2, log 4, max 4 T, by positivity, log_pos (by norm_num),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro Y hY
  have h4 : 4 ≤ Y := (le_max_left _ _).trans hY
  have hY₀ : 0 ≤ Y := by linarith
  have hY₁ : 1 ≤ Y := by linarith
  have hsqrt : 1 ≤ √Y := by simpa using Real.sqrt_le_sqrt hY₁
  have hlogY : 0 ≤ log Y := log_nonneg hY₁
  have hlog : log Y ≤ (log 2 / 16) * √Y := by
    rw [Real.sqrt_eq_rpow]
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogY,
      abs_of_nonneg (Real.rpow_nonneg hY₀ (1 / 2))] using hT Y ((le_max_right _ _).trans hY)
  have hmul := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg Y)
  rw [← mul_assoc, mul_comm (√Y) (log 2 / 16), mul_assoc, Real.mul_self_sqrt hY₀] at hmul
  have hlogAdd : log (Y + 2) ≤ 2 * log Y := by
    rw [← show log (Y ^ (2 : ℕ)) = 2 * log Y by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ Y - 2 by linarith) (show 0 ≤ Y + 1 by linarith)]
  have hlog2Y := mul_le_mul_of_nonneg_right h4 hlog2.le
  have hlogYSqrt := mul_le_mul_of_nonneg_right hsqrt hlogY
  rw [theta_eq]
  refine ⟨?_, Chebyshev.theta_le_log4_mul_x hY₀⟩
  nlinarith only [Chebyshev.theta_ge' hY₁, hmul, hlogAdd, hlog2Y, hlogYSqrt]

/-- Subtracting a smaller initial segment leaves enough logarithmic mass in the
proportional interval. Each prime in it contributes at most `log Y`. -/
theorem primes_in_proportional_interval_conditional :
    ZBinomialSpec.primesInProportionalIntervalStatement := by
  obtain ⟨a, b, T, ha, _, hT, htheta⟩ := theta_bounds_conditional
  have hlog4 : 0 < log (4 : ℝ) := log_pos (by norm_num)
  let c₁ : ℝ := min (1 / 2) (a / (2 * log 4))
  have hc₁ : 0 < c₁ := lt_min (by norm_num) (by positivity)
  have hc₁lt : c₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hconst : log 4 * c₁ ≤ a / 2 := by
    have h := min_le_right (1 / 2 : ℝ) (a / (2 * log 4))
    change c₁ ≤ a / (2 * log 4) at h
    have hm := (le_div_iff₀ (by positivity : 0 < 2 * log (4 : ℝ))).mp h
    linarith only [hm]
  refine ⟨c₁, a / 2, T, hc₁, hc₁lt, by positivity, hT, ?_⟩
  intro Y hY
  have hY₁ : 1 < Y := hT.trans_le hY
  have hY₀ : 0 ≤ Y := by linarith
  let s := (primesUpTo Y).filter fun (p : ℕ) => c₁ * Y ≤ (p : ℝ)
  let t := (primesUpTo Y).filter fun (p : ℕ) => ¬c₁ * Y ≤ (p : ℝ)
  have hsplit : (∑ p ∈ s, log (p : ℝ)) + (∑ p ∈ t, log (p : ℝ)) =
      ZBinomialSpec.theta Y := by
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hsub : t ⊆ primesUpTo (c₁ * Y) := by
    intro p hp
    have ⟨hpY, hpLower⟩ := Finset.mem_filter.mp hp
    rw [primesUpTo_eq_primesLE, Nat.mem_primesLE] at hpY ⊢
    exact ⟨(Nat.le_floor_iff (mul_nonneg hc₁.le hY₀)).2 (lt_of_not_ge hpLower).le, hpY.2⟩
  have ht : (∑ p ∈ t, log (p : ℝ)) ≤ (a / 2) * Y := calc
    _ ≤ ZBinomialSpec.theta (c₁ * Y) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hp _
      rw [primesUpTo_eq_primesLE, Nat.mem_primesLE] at hp
      exact log_nonneg (by exact_mod_cast hp.2.one_lt.le)
    _ ≤ log 4 * (c₁ * Y) := by
      rw [theta_eq]
      exact Chebyshev.theta_le_log4_mul_x (mul_nonneg hc₁.le hY₀)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hconst hY₀
  have hs : (∑ p ∈ s, log (p : ℝ)) ≤ (s.card : ℝ) * log Y := calc
    _ ≤ ∑ _ ∈ s, log Y := by
      apply Finset.sum_le_sum
      intro p hp
      have hpY := (Finset.mem_filter.mp hp).1
      rw [primesUpTo_eq_primesLE, Nat.mem_primesLE] at hpY
      exact log_le_log (by exact_mod_cast hpY.2.pos)
        ((Nat.le_floor_iff hY₀).1 hpY.1)
    _ = _ := by simp
  apply (div_le_iff₀ (log_pos hY₁)).2
  linarith only [(htheta Y hY).1, hsplit, ht, hs]

end LocalUniformity.ZBinomial

theorem _root_.«LocalUniformity».«ZBinomial».«primes_in_proportional_interval» : _root_.«LocalUniformity».«ZBinomialSpec».«primesInProportionalIntervalStatement» :=
  @_root_.«LocalUniformity».«ZBinomial».«primes_in_proportional_interval_conditional»
theorem _root_.«LocalUniformity».«ZBinomial».«theta_bounds» : _root_.«LocalUniformity».«ZBinomialSpec».«thetaBoundsStatement» :=
  @_root_.«LocalUniformity».«ZBinomial».«theta_bounds_conditional»
