import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.Restore
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.LongRemainder
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Fixed

namespace ShiftLimits.Analytic.Restore

open Filter LocalUniformity PrimePowersSpec
open scoped Topology

theorem completeExtensionProperties : RestoreSpec.completeExtensionStatement :=
  OrdinaryV89.Correction.completeExtension_properties

theorem correction : RestoreSpec.correctionStatement :=
  OrdinaryV89.Correction.primePowerCorrection_properties

theorem correctionAtPrime : RestoreSpec.correctionAtPrimeStatement :=
  OrdinaryV89.Correction.correction_at_prime

theorem correctionAtPrimePowerBound : RestoreSpec.correctionAtPrimePowerBoundStatement :=
  OrdinaryV89.Correction.correction_at_prime_power_bound

theorem weightedCorrectionBound : RestoreSpec.weightedCorrectionBoundStatement :=
  OrdinaryV89.Correction.weighted_correction_bound

theorem reciprocalCorrectionBound : RestoreSpec.reciprocalCorrectionBoundStatement :=
  OrdinaryV89.Correction.correction_over_index_bound

theorem eulerProduct : RestoreSpec.eulerProductStatement := by
  refine ⟨OrdinaryV89.Correction.euler_product_multipliable, ?_⟩
  have hmul : OrdinaryV89.Multiplicative (fun _ => 1) :=
    ⟨rfl, by intro m n hm hn hcop; exact (mul_one (1 : ℂ)).symm⟩
  have hb : OneBounded (fun _ => 1) := by
    intro n hn
    exact le_of_eq (norm_one : ‖(1 : ℂ)‖ = 1)
  obtain ⟨hs, hbound⟩ := weightedCorrectionBound (fun _ => 1) hmul hb
  have hone := (PrimePowers.correction (fun _ => 1)).1
  have h := hs.le_tsum 1 (fun d _ => div_nonneg (norm_nonneg _) (by positivity))
  rw [hone] at h
  exact (by simpa using h : 1 ≤ ∑' d : ℕ,
    ‖primePowerCorrection (fun _ => 1) d‖ / (d : ℝ) ^ (3 / 4 : ℝ)).trans hbound

theorem correctionTail : RestoreSpec.correctionTailStatement :=
  OrdinaryV89.Correction.dominated_tail_bound

theorem convolutionExtension : RestoreSpec.convolutionExtensionStatement :=
  OrdinaryV89.Correction.convolution_extension

theorem modelConvolutions : RestoreSpec.modelConvolutionsStatement := by
  unfold RestoreSpec.modelConvolutionsStatement
  dsimp only
  intro f X a hf n hn
  have hnonzero : ¬ ModelSpec.ZeroOnPositive f := by
    intro hz
    exact one_ne_zero (hf.1.symm.trans (hz 1 Nat.one_pos))
  exact ⟨OrdinaryV89.LongRemainder.convolutionModel f X a hf.2 hnonzero n hn,
    OrdinaryV89.LongRemainder.convolutionResidual f X a hf.2 hnonzero n hn⟩

theorem correctionDifferenceSupport : RestoreSpec.correctionDifferenceSupportStatement := by
  intro f R d hd hdR
  have hs : d ∈ smoothNumbers R :=
    ⟨hd, fun p hp => (Nat.cast_le.mpr (Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors hp))).trans hdR⟩
  simp [smoothCorrection, Set.indicator_of_mem hs]

theorem integratedTail : RestoreSpec.integratedTailStatement.{u,v} := by
  intro N k dim M B F hF f hf hb w a ha hw X H D₀ hH hHX hD
  have hfinite := PrimePowers.integratedTail B F hF w a ha X H D₀ hH hHX
  obtain ⟨hs, hsum⟩ := correctionTail f hf hb w hw D₀ hD
  have hle :
      (∑ d ∈ (initialSegment ⌊3 * X⌋₊).filter (fun d : ℕ => D₀ < (d : ℝ)),
        ‖w d‖ / (d : ℝ)) ≤ correctionBound * D₀ ^ (-(1 / 4 : ℝ)) := by
    classical
    rw [Finset.sum_filter]
    exact (hs.sum_le_tsum _ (fun d _ => by split_ifs <;> positivity)).trans hsum
  have hX : 0 < X := hH.trans_le hHX
  calc
    _ ≤ 3 * X * H * (correctionBound * D₀ ^ (-(1 / 4 : ℝ))) :=
      hfinite.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    _ = _ := by ring

theorem normalizedDilation : RestoreSpec.normalizedDilationStatement.{u,v} :=
  PrimePowers.normalizedDilation

theorem truncationCutoff : RestoreSpec.truncationCutoffStatement := by
  intro η hη
  have hlim : Tendsto (fun D₀ : ℝ => 3 * correctionBound * D₀ ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).const_mul (3 * correctionBound)
  have hhalf : 0 < η / 2 := by positivity
  obtain ⟨D₀, hD, htail⟩ :=
    ((eventually_ge_atTop (1 : ℝ)).and (hlim.eventually_lt_const hhalf)).exists
  exact ⟨D₀, hD, htail.le⟩

theorem extensionBias : RestoreSpec.extensionBiasStatement.{u,v} := by
  intro N k dim M B F hF η D₀ hη hD htail X H f hH hHX hb hf hbias
  exact Fixed.extensionBias B F hF η D₀ hη hD htail X H f ⟨hH, hHX⟩ hb hf.2 hbias

end ShiftLimits.Analytic.Restore
