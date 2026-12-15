import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.RoughStability
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongStability
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelDefs
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rough
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace OrdinaryV89.RoughStability

open Filter
open LocalUniformity (modelLog modelLogLog modelHeight modelUpper modelUpperLog)

/-- Apply rough stability with the long stability estimate for the ordinary prime kernel. -/
theorem rough_stability : RoughStabilitySpec.roughStabilityStatement := by
  obtain ⟨C, X₀, hC, hX₀, hstable⟩ :=
    LocalUniformity.Rough.rough_stability_conditional LongStability.stability
  refine ⟨C, X₀, hC, hX₀, ?_⟩
  intro X hX b hb hcases q inst ψ hψ hq
  have hmul : LocalUniformity.CompletelyMultiplicative b := by
    rcases hcases with hm | hz
    · exact hm.2
    · intro m n hm hn
      rw [hz _ (Nat.mul_pos hm hn), hz _ hm, hz _ hn, zero_mul]
  rw [Real.sqrt_eq_rpow] at hq
  exact hstable X hX b hb hmul (hcases.imp And.left id) ψ hψ hq

private theorem upperLog_le_half_height :
    ∀ᶠ X : ℝ in atTop, modelUpperLog X ≤ modelHeight X / 2 := by
  have hsmall := Real.tendsto_log_atTop.eventually
    ((Real.isLittleO_pow_log_id_atTop (n := 5)).bound (show (0 : ℝ) < 1 by norm_num))
  have hloglog : Tendsto modelLogLog atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hsmall, hloglog.eventually_ge_atTop 2, eventually_ge_atTop (4 : ℝ)]
    with X hsmall hl hX
  have hXpos : 0 < X := by linarith
  have hlog : 0 ≤ modelLog X := Real.log_nonneg (by linarith)
  have hpow : modelLogLog X ^ 5 ≤ modelLog X := by
    change ‖modelLogLog X ^ 5‖ ≤ 1 * ‖modelLog X‖ at hsmall
    simpa only [Real.norm_of_nonneg (pow_nonneg (show 0 ≤ modelLogLog X by linarith) _),
      Real.norm_of_nonneg hlog, one_mul] using hsmall
  have hUpper : modelUpperLog X = modelLog X + modelLogLog X ^ 5 := by
    unfold modelUpperLog modelUpper
    rw [Real.log_mul hXpos.ne' (Real.exp_ne_zero _), Real.log_exp]
    rfl
  have hHeight : X ^ 2 ≤ modelHeight X := by
    change X ^ 2 ≤ X ^ (modelLogLog X)
    simpa only [Real.rpow_two] using
      (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ X by linarith) hl)
  have hLogX : modelLog X ≤ X :=
    (Real.log_le_sub_one_of_pos hXpos).trans (by linarith)
  have hSquare : 4 * X ≤ X ^ 2 := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hX hXpos.le
  linarith

theorem centered_maximizer : RoughStabilitySpec.centeredMaximizerStatement := by
  filter_upwards [upperLog_le_half_height] with X hheight
  exact ⟨hheight, fun f a ha ht => ModelDefs.centered_maximizer f X a ha ht hheight⟩

end OrdinaryV89.RoughStability
