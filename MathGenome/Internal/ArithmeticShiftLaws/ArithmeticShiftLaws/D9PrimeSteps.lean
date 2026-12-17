import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D9PrimeSteps
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.PrimeStepBound
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeSieve
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeSieveMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ArithmeticShiftLaws.D9PrimeSteps

open D9PrimeStepsSpec
open ComplexShiftLimits.Companion
open CubeSieveSpec (primeCubeCountValue)
open CubeSieveDensitySpec (truncatedValue)
open Filter

theorem primeSteps : primeStepsStatement :=
  PrimeStepBound.primeSteps

theorem uniformPrimeWeight : uniformPrimeWeightStatement :=
  PrimeStepBound.uniformPrimeWeight

/-- Combine the upper-bound sieve with the lower bound on its truncated mass. -/
theorem primeCubeSaving : primeCubeSavingStatement := by
  intro s hs
  obtain ⟨B, hB, hsieve⟩ := CubeSieve.prime_cube_bound s hs
  obtain ⟨c, hc, P₁, hmass⟩ := CubeSieveMass.truncated_mass s hs
  let r : ℕ := 2 ^ s
  let a : ℝ := c * (1 / 10 : ℝ) ^ r
  have ha : 0 < a := by dsimp [a]; positivity
  have hlogGrowth : ∀ᶠ x : ℝ in atTop, Real.log x ^ r ≤ x ^ (2 / 5 : ℝ) := by
    have h := (isLittleO_log_rpow_rpow_atTop (s := 2 / 5) (r : ℝ) (by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (Real.log_nonneg hx1) r),
      Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx1) _), one_mul] using hx
  refine ⟨(3 : ℝ) ^ s / a + B, add_pos_of_pos_of_nonneg (by positivity) hB, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop P₁, eventually_ge_atTop (2 : ℕ),
    tendsto_natCast_atTop_atTop.eventually hlogGrowth] with P hP₁ hP₂ hgrowth
  let x : ℝ := P
  let Q : ℝ := Real.log x ^ r
  have hx : 1 < x := by
    change (1 : ℝ) < (P : ℝ)
    exact_mod_cast (show 1 < P by omega)
  have hx0 := zero_lt_one.trans hx
  have hQ : 0 < Q := pow_pos (Real.log_pos hx) _
  have hmass' : a * Q ≤ truncatedValue s P := by
    have h := hmass P hP₁
    change c * Real.log (x ^ (1 / 10 : ℝ)) ^ r ≤ _ at h
    rwa [Real.log_rpow hx0, mul_pow, ← mul_assoc] at h
  have hbox : x * (2 * x + 1) ^ s ≤ (3 : ℝ) ^ s * x ^ (s + 1) := by
    calc
      _ ≤ x * (3 * x) ^ s := by
        gcongr
        linarith
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have hmain : x * (2 * x + 1) ^ s / truncatedValue s P ≤
      ((3 : ℝ) ^ s / a) * (x ^ (s + 1) / Q) := by
    calc
      _ ≤ x * (2 * x + 1) ^ s / (a * Q) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos ha hQ) hmass'
      _ ≤ ((3 : ℝ) ^ s * x ^ (s + 1)) / (a * Q) :=
        div_le_div_of_nonneg_right hbox (mul_nonneg ha.le hQ.le)
      _ = _ := by rw [mul_div_mul_comm]
  have hscale : (x ^ (1 / 10 : ℝ)) ^ (6 : ℕ) * Q ≤ x := by
    calc
      _ ≤ (x ^ (1 / 10 : ℝ)) ^ (6 : ℕ) * x ^ (2 / 5 : ℝ) :=
        mul_le_mul_of_nonneg_left hgrowth (by positivity)
      _ = x := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
        norm_num
  have herr : B * x ^ s * (x ^ (1 / 10 : ℝ)) ^ (6 : ℕ) ≤ B * (x ^ (s + 1) / Q) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hQ).mpr
    calc
      _ = B * x ^ s * ((x ^ (1 / 10 : ℝ)) ^ (6 : ℕ) * Q) := by ring
      _ ≤ B * x ^ s * x := mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = _ := by rw [pow_succ, mul_assoc]
  calc
    _ ≤ _ := hsieve P (by omega)
    _ ≤ _ := add_le_add hmain herr
    _ = _ := (add_mul _ _ _).symm

end ArithmeticShiftLaws.D9PrimeSteps
