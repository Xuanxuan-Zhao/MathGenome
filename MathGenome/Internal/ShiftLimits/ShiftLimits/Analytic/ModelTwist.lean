import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.ModelTwist
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ModelLongTwist
import Batteries.Tactic.OpenPrivate

namespace ShiftLimits.Analytic.ModelTwist

open Filter ModelTwistSpec
open LocalUniformity (characterSequence modelCutoff)
open LocalUniformity.LongProductSpec (twistedModel eulerFactor)
open private model_values weightedSeries weighted_norm weighted_close weighted_first_order
  log_approximation level_le from MathGenome.Internal.LocalUniformity.LocalUniformity2026.LongProduct

noncomputable section

theorem divisor_coefficients : divisorCoefficientsStatement :=
  OrdinaryV89.ModelLongTwist.divisor_coefficients

theorem eventual_divisor_coefficients : eventualDivisorCoefficientsStatement := by
  intro B
  filter_upwards [LocalUniformity.ModelData.cutoff_eventually_gt 1,
    Real.tendsto_log_atTop.eventually_ge_atTop ((2 * B : ℕ) : ℝ)] with X hcutoff hlog
  intro f hf hm q Q _ _ ξ _ τ h hq hQ
  have hlevel : LocalUniformity.LongProductSpec.admissibleLevel f q Q :=
    hQ.imp id (fun ⟨heq, hcomplete⟩ => ⟨heq, hcomplete.2⟩)
  have hQR : (Q : ℝ) ≤ modelCutoff X :=
    (Nat.cast_le.mpr (level_le hq hlevel)).trans
      (hlog.trans (by simpa [LocalUniformity.modelLog] using hcutoff.le))
  exact divisor_coefficients (modelCutoff X) f hf hm ξ τ h hQR

theorem model_mean : modelMeanStatement :=
  OrdinaryV89.ModelLongTwist.model_mean

theorem odd_factor : oddFactorStatement := by
  refine ⟨20, by norm_num, ?_⟩
  intro R f hf _ q Q _ _ ξ τ h p hp _ hp₃
  let a := twistedModel R f ξ τ h
  let x : ℝ := (p : ℝ)⁻¹
  let z (r : ℕ) : ℂ := a (p ^ r)
  have hp₃' : (3 : ℝ) ≤ p := by exact_mod_cast hp₃
  have hx : 0 ≤ x := by positivity
  have hx₃ : x ≤ 1 / 3 := by
    simpa [x, one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 3) hp₃'
  have hx₁ : x < 1 := by linarith
  obtain ⟨ha₁, _, ha⟩ := model_values R f ξ τ h hf
  have hz₀ : z 0 = 1 := by simpa [z] using ha₁
  have hz (r : ℕ) : ‖z r‖ ≤ 1 := ha _ (pow_pos hp.pos r)
  have hclose : ‖weightedSeries (x : ℂ) z - 1‖ ≤ 2 * x := by
    simpa only [hz₀] using weighted_close hx hx₁ hz
  have hlog := log_approximation hx hx₃ (weighted_norm hx hx₁ hz)
    hclose (weighted_first_order hx hx₁ hz hz₀)
  have hE : eulerFactor a p = weightedSeries (x : ℂ) z := by
    simp [eulerFactor, weightedSeries, x, z]
  have hnorm : ‖1 - (x : ℂ)‖ = 1 - x := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith : 0 ≤ 1 - x)]
  have hseries :
      (1 - x) * ‖∑' r : ℕ, a (p ^ r) * ((p : ℂ)⁻¹) ^ r‖ = ‖eulerFactor a p‖ := by
    rw [hE, weightedSeries, norm_mul, hnorm]
    simp [x, z]
  have hreverse := norm_sub_le (weightedSeries (x : ℂ) z) (weightedSeries (x : ℂ) z - 1)
  rw [sub_sub_cancel, norm_one, ← hE, ← hseries] at hreverse
  rw [← hE] at hclose
  refine ⟨?_, ?_⟩
  · have hidentity : (1 - x) * (1 - 1 / ((p : ℝ) - 1)) = 1 - 2 * x := by
      have hp₀ : (p : ℝ) ≠ 0 := by positivity
      have hp₁ : (p : ℝ) - 1 ≠ 0 := by linarith
      dsimp [x]
      field_simp
      ring
    have hbound : 1 - 2 * x ≤
        (1 - x) * ‖∑' r : ℕ, a (p ^ r) * ((p : ℂ)⁻¹) ^ r‖ := by
      linarith [hclose, hreverse]
    rwa [← hidentity, mul_le_mul_iff_right₀ (show 0 < 1 - x by linarith)] at hbound
  · simpa only [← hE, z, pow_one, x, ← div_eq_mul_inv, inv_pow] using hlog

theorem level_factor : levelFactorStatement :=
  OrdinaryV89.ModelLongTwist.level_factor

theorem vanishing_at_two : vanishingAtTwoStatement := by
  intro R f q Q _ _ ξ τ h hzero
  have hp : Nat.Prime 2 := Nat.prime_two
  have hd : 2 ∣ Q := by
    by_contra hnd
    have hcop : IsCoprime (2 : ℤ) (Q : ℤ) := by
      rw [Int.isCoprime_iff_nat_coprime]
      exact hp.coprime_iff_not_dvd.mpr hnd
    have hne := (DirichletCharacter.apply_ne_zero_iff
      (DirichletCharacter.changeLevel h ξ) (2 : ℤ)).mpr hcop
    apply hne
    simpa [characterSequence] using hzero
  rw [level_factor R f ξ τ h 2 hp hd]
  norm_num

theorem two_factor : twoFactorStatement :=
  OrdinaryV89.ModelLongTwist.two_factor

theorem model_lower_bound : modelLowerBoundStatement :=
  OrdinaryV89.ModelLongTwist.model_lower_bound

end
end ShiftLimits.Analytic.ModelTwist
