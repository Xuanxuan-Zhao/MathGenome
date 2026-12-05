import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSquareCharacterization
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.ConicalSquareDefinition
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.ConicalSynthesis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.AtomicSynthesis
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Hardy.ConicalSquareForward
/-! The conical square characterization of the real Hardy spaces. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace FourierAN06.Hardy.ConicalSquareCharacterization

open RealHardyDefinitions ConicalSquareDefinition
open FourierAN06.Testing.Reproducing
  (IsReproducingPair dilate dilate_apply scale kernelConvolution laplacianPower exists_laplacian_pair)
open Specs.FourierAN06.Hardy.ConicalSquareForward
  (convolveDistribution squareENorm HardyLowFrequencyLimit HardySquareBound)
open Specs.FourierAN06.Hardy.ConicalSynthesis (LowFrequencyVanishes)
open Specs.FourierAN06.Hardy.ConicalSquareCharacterization (HardyConicalSquareEquivalence)
open ExpandedFA.PartIV.HardyFixedMaximalSpec (kernelTest)

private theorem lowFrequencyVanishes_of_tendsto {d : ℕ} {ψ Φ : Schwartz d}
    (hpair : IsReproducingPair ψ Φ) (f : Tempered d)
    (h : Tendsto (fun t => convolveDistribution Φ f t)
      (comap (Subtype.val : Scale → ℝ) atTop) (𝓝 0)) :
    LowFrequencyVanishes Φ f := by
  intro v
  have heval := (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mp h) v
  have htest (t : Scale) : kernelTest Φ t (0 : Euclidean d) = dilate Φ t.property.ne' := by
    ext x
    rw [kernelTest_apply, zero_sub, dilate_apply, scale, smul_neg, hpair.even]
  have hpairing (t : Scale) :
      (∫ x, v x * Q Φ f t x ∂volume) = convolveDistribution Φ f t v := by
    rw [(ConicalSynthesis.transpose_convolve Φ v hpair.real hpair.even f t).2]
    change f (kernelConvolution (dilate Φ t.property.ne') v) =
      f (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (kernelTest Φ t 0) v)
    rw [htest]
    rfl
  simpa only [hpairing, zero_apply] using heval

private theorem kernel_moments_iff {d m : ℕ} (ψ : Schwartz d) :
    HasVanishingMoments m ψ ↔ FourierAN06.Testing.Reproducing.HasVanishingMoments ψ m := by
  simp only [Specs.FourierAN06.Hardy.RealHardyDefinitions.HasVanishingMoments,
    FourierAN06.Testing.Reproducing.HasVanishingMoments,
    Specs.FourierAN06.Hardy.RealHardyDefinitions.monomial, mul_comm (ψ _)]

private theorem hardyBound_of_squareFunction {d N : ℕ} {p : ℝ}
    (had : Admissible d p N) {ψ Φ : Schwartz d} (hpair : IsReproducingPair ψ Φ)
    (hm : HasVanishingMoments (cancellationOrder d p) ψ) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      ∀ f : Tempered d, squareENorm p ψ f < ⊤ → LowFrequencyVanishes Φ f →
        IsHardy p N f ∧ hardyENorm p N f ≤ C * squareENorm p ψ f := by
  have ⟨hd, hp, hp₁, _⟩ := had
  obtain ⟨A, _, hAfinite, hexpand⟩ :=
    ConicalSynthesis.atomic_expansion_from_square_function hd hp hp₁ hpair
      ((kernel_moments_iff ψ).mp hm)
  obtain ⟨B, hB⟩ := AtomicSynthesis.atomicSeriesHardyBound had
  let C₀ : ℝ≥0∞ := (B : ℝ≥0∞) * A ^ p⁻¹
  let C : ℝ≥0∞ := C₀ + 1
  have hC : C < ⊤ :=
    ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (inv_nonneg.mpr hp.le) hAfinite.ne), ENNReal.one_lt_top⟩
  refine ⟨C, (zero_lt_one : (0 : ℝ≥0∞) < 1).trans_le le_add_self, hC, ?_⟩
  intro f hf hlow
  have hmass : (∫⁻ x, squareFunction ψ f x ^ p ∂volume) < ⊤ := by
    simpa only [ENNReal.top_rpow_of_pos hp] using (ENNReal.rpow_inv_lt_iff hp).mp hf
  obtain ⟨c, a, ha, hcoeff⟩ := hexpand f hmass hlow
  have hnorm : hardyENorm p N f ≤ C * squareENorm p ψ f := by
    calc
      hardyENorm p N f ≤ (B : ℝ≥0∞) * coefficientPSum p c ^ p⁻¹ := hB ha
      _ ≤ (B : ℝ≥0∞) * (A * (∫⁻ x, squareFunction ψ f x ^ p ∂volume)) ^ p⁻¹ :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hcoeff (inv_nonneg.mpr hp.le)) _
      _ = C₀ * squareENorm p ψ f := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp.le), mul_assoc]
        rfl
      _ ≤ C * squareENorm p ψ f := mul_le_mul_left le_self_add _
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top hC hf), hnorm⟩

theorem conicalSquareCharacterization_conditional
    (hlow : HardyLowFrequencyLimit) (hbound : HardySquareBound) :
    HardyConicalSquareEquivalence := by
  intro d N p had k hk b hb
  have hkpos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hk
  obtain ⟨c, Φ, hc, hnormalize, hpair, hmoment⟩ :=
    exists_laplacian_pair d had.1 k hkpos b hb
  let ψ : Schwartz d := c • laplacianPower k b
  have hm : HasVanishingMoments (cancellationOrder d p) ψ :=
    (kernel_moments_iff ψ).mpr (hmoment (cancellationOrder d p) hk)
  have hmeas (f : Tempered d) : Measurable (squareFunction ψ f) :=
    measurable_conicalSquare (fun z => Q ψ f z.2 z.1)
      (f.continuous.comp
        (ConicalSynthesis.continuous_kernelTest_of_unit_support ψ hpair.normalized.support)).measurable
  obtain ⟨C, hC, hsquare⟩ := hbound had hpair hm
  obtain ⟨C', hC', hC'finite, hhardy⟩ := hardyBound_of_squareFunction had hpair hm
  exact ⟨c, Φ, hc, hnormalize, hpair, hm, hmeas, C, C', ENNReal.coe_pos.mpr hC,
    ENNReal.coe_lt_top, hC', hC'finite, fun f hf =>
      ⟨lowFrequencyVanishes_of_tendsto hpair f (hlow had hpair hm f hf), hsquare f hf⟩,
    hhardy⟩

end FourierAN06.Hardy.ConicalSquareCharacterization

theorem _root_.«FourierAN06».«Hardy».«ConicalSquareCharacterization».«conicalSquareCharacterization» : _root_.«Specs».«FourierAN06».«Hardy».«ConicalSquareCharacterization».«HardyConicalSquareEquivalence» :=
  @_root_.«FourierAN06».«Hardy».«ConicalSquareCharacterization».«conicalSquareCharacterization_conditional» (@_root_.«FourierAN06».«Hardy».«ConicalSquareForward».«hardyLowFrequencyLimit») (@_root_.«FourierAN06».«Hardy».«ConicalSquareForward».«hardySquareBound»)
