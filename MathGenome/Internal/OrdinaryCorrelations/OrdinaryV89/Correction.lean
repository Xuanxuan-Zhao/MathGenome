import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.Correction
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers

namespace OrdinaryV89.Correction

noncomputable section

abbrev completeExtension := CorrectionSpec.completeExtension
abbrev primePowerCorrection := CorrectionSpec.primePowerCorrection
abbrev dirichletConvolution := CorrectionSpec.dirichletConvolution
abbrev correctionBound := CorrectionSpec.correctionBound

theorem completeExtension_properties : CorrectionSpec.completeExtensionStatement := by
  intro f
  exact ⟨⟨LocalUniformity.ModelData.completeExtension_one f,
      LocalUniformity.ModelData.completeExtension_multiplicative f⟩,
    LocalUniformity.ModelData.completeExtension_prime f,
    LocalUniformity.ModelData.completeExtension_one_bounded f⟩

theorem primePowerCorrection_properties : CorrectionSpec.primePowerCorrectionStatement := by
  intro f
  obtain ⟨hone, hmul, hpow⟩ := LocalUniformity.PrimePowers.correction f
  exact ⟨⟨hone, hmul⟩, hpow⟩

theorem correction_at_prime : CorrectionSpec.correctionAtPrimeStatement := by
  intro f hf p hp
  have hone := hf.1
  simpa [hone] using (primePowerCorrection_properties f).2 p 1 hp Nat.one_pos

theorem correction_at_prime_power_bound : CorrectionSpec.correctionAtPrimePowerBoundStatement := by
  intro f hf p a hp ha
  change ‖CorrectionSpec.primePowerCorrection f (p ^ a)‖ ≤ 2
  rw [(primePowerCorrection_properties f).2 p a hp ha]
  calc
    ‖f (p ^ a) - f p * f (p ^ (a - 1))‖ ≤ ‖f (p ^ a)‖ + ‖f p * f (p ^ (a - 1))‖ :=
      norm_sub_le _ _
    _ ≤ 1 + 1 := by
      rw [norm_mul]
      apply add_le_add (hf _ (pow_pos hp.pos _))
      calc
        ‖f p‖ * ‖f (p ^ (a - 1))‖ ≤ 1 * ‖f (p ^ (a - 1))‖ :=
          mul_le_mul_of_nonneg_right (hf _ hp.pos) (norm_nonneg _)
        _ ≤ 1 := by simpa only [one_mul] using hf _ (pow_pos hp.pos (a - 1))
    _ = 2 := by norm_num

theorem convolution_extension : CorrectionSpec.convolutionExtensionStatement := by
  intro f hf
  have hnonzero : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 :=
    ⟨1, Nat.one_pos, by simp [hf.1]⟩
  exact LocalUniformity.PrimePowers.convolutionExtension f hf.2 hnonzero

theorem euler_product_multipliable : CorrectionSpec.eulerProductStatement :=
  LocalUniformity.PrimePowers.correctionBound.1

theorem weighted_correction_bound : CorrectionSpec.weightedCorrectionBoundStatement := by
  intro f hf hb
  exact LocalUniformity.PrimePowers.correctionBound.2 f hf.1 hb

theorem correction_over_index_bound : CorrectionSpec.correctionOverIndexBoundStatement := by
  intro f hf hb
  let weight (d : ℕ) := ‖primePowerCorrection f d‖ / (d : ℝ)
  let majorant (d : ℕ) := ‖primePowerCorrection f d‖ / (d : ℝ) ^ (3 / 4 : ℝ)
  obtain ⟨hs, hbound⟩ := weighted_correction_bound f hf hb
  have hle (d : ℕ) : weight d ≤ majorant d := by
    by_cases hd : d = 0
    · subst d
      simp [weight, majorant, primePowerCorrection, CorrectionSpec.primePowerCorrection,
        LocalUniformity.PrimePowersSpec.primePowerCorrection]
    · have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
      have hpos : 0 < (d : ℝ) := zero_lt_one.trans_le hd'
      have hpow : (d : ℝ) ^ (3 / 4 : ℝ) ≤ (d : ℝ) := by
        calc
          (d : ℝ) ^ (3 / 4 : ℝ) ≤ (d : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hd' (by norm_num)
          _ = (d : ℝ) := Real.rpow_one _
      exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos hpos _) hpow
  have hw : Summable weight :=
    Summable.of_nonneg_of_le (fun d => div_nonneg (norm_nonneg _) (Nat.cast_nonneg d)) hle hs
  exact ⟨hw, (hw.tsum_le_tsum hle hs).trans hbound⟩

theorem dominated_tail_bound : CorrectionSpec.dominatedTailBoundStatement := by
  intro f hf hb w hw D hD
  exact LocalUniformity.PrimePowers.correctionTail f w hf.1 hb hw D hD

theorem correction_tail_bound : CorrectionSpec.correctionTailBoundStatement := by
  intro f hf hb
  exact dominated_tail_bound f hf hb (primePowerCorrection f) (fun _ _ => le_rfl)

end
end OrdinaryV89.Correction
