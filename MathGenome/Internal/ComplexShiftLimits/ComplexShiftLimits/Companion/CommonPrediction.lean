import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonPrediction
import MathGenome.Internal.ShiftLimits.ShiftLimits.Coding.Common
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter OrdinaryV89
open scoped Topology

namespace ComplexShiftLimits.Companion.CommonPrediction

open CodingTableSpec (scale)
open CodingMessageSpec (alphabet)

universe u

private theorem logPow_div_rpow_tendsto_zero :
    Tendsto (fun x : ℝ => Real.log x ^ (5 : ℕ) / x ^ (24 : ℝ)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop (s := 24) (↑(5 : ℕ)) (by norm_num)).tendsto_div_nhds_zero

theorem common : CommonPredictionSpec.commonStatement.{u} := by
  intro κ hκ hκ₁ B hB E hE Ω mΩ M length O L hcode
  obtain ⟨n₀, a, g, c, C, K, hc, hC, hK, hbounds, herr⟩ :=
    ShiftLimits.Coding.Common.common κ hκ hκ₁ B hB E hE O L hcode
  refine ⟨n₀, a, g, c, C, K, hc, hC, hK, ?_, herr, ?_⟩
  · intro n hn
    obtain ⟨hdyadic, hlower, hupper, hcard, hcardStrong⟩ := hbounds n hn
    exact ⟨hdyadic, hlower, hupper, hcardStrong, hcard⟩
  · let N (n : ℕ) : ℝ := ((length n : ℕ) : ℝ)
    have hN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.comp hcode.2.2.1.1
    have hlim : Tendsto (fun n => K * C * (Real.log (N n) ^ (5 : ℕ) /
        (N n) ^ (24 : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_apply] using (logPow_div_rpow_tendsto_zero.comp hN).const_mul (K * C)
    apply squeeze_zero' _ _ hlim
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      simp only [dite_eq_left hn]
      exact div_nonneg (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
        (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop n₀] with n hn
      simp only [dite_eq_left hn]
      obtain ⟨_, _, hlog, _, hcard⟩ := hbounds n hn
      let p : ℝ := scale (a n hn)
      have hp : 0 < p := by dsimp [p, scale]; positivity
      have hp' : 0 ≤ Real.log p := Real.log_natCast_nonneg _
      change Real.log ((alphabet O (a n hn) hκ).card : ℝ) * Real.log p / p ≤ _
      calc
        _ ≤ (K * p * (N n) ^ (-24 : ℝ)) * Real.log p / p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hp') hp.le
        _ = K * (N n) ^ (-24 : ℝ) * Real.log p := by
          field_simp [hp.ne']
        _ ≤ K * (N n) ^ (-24 : ℝ) * (C * Real.log (N n) ^ (5 : ℕ)) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = K * C * (Real.log (N n) ^ (5 : ℕ) / (N n) ^ (24 : ℝ)) := by
          rw [Real.rpow_neg (by dsimp [N]; positivity)]
          simp only [div_eq_mul_inv]
          ring

end ComplexShiftLimits.Companion.CommonPrediction
