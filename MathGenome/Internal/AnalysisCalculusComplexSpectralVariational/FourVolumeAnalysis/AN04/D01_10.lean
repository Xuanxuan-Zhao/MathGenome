import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_10
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyInverse
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyNorm
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.H2Limits

import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.HardyFourier
open MeasureTheory ExpandedFA.PartIV.PositiveHarmonic
open scoped ENNReal
namespace FourVolumeAnalysis.AN04.D01_10
open HardySpec HardyInverseSpec CircleMeasure D01_10Spec

private theorem poisson_congr {h g : HardySpec.Circle → ℂ} (he : h =ᵐ[dm] g) :
    poisson h = poisson g := by
  funext z
  apply integral_congr_ae
  filter_upwards [he] with t ht
  simp only [ht]

private theorem assemble {S : Set (Disk → ℂ)} {N : (Disk → ℂ) → ℝ} {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hz : 0 ∈ S) (hf : HardyFourierSpec.forward S N q)
    (mem : ∀ f : Disk → ℂ, holomorphic f → ∀ C : ℝ,
      (q ≠ ∞ → ∀ r ∈ Set.Ioo (0 : ℝ) 1, Mp q.toReal f r ≤ C) →
      (q = ∞ → ∀ z, ‖f z‖ ≤ C) → f ∈ S) :
    description S N q := by
  refine ⟨hz, hf, ?_, fun _ _ he => poisson_congr he, ?_⟩
  · intro f h₁ g h₂ he
    exact (funext (hf.2 f h₁).2.2.2).trans
      ((poisson_congr he).trans (funext (hf.2 g h₂).2.2.2).symm)
  intro h hh hv
  let g : _root_.Circle → ℂ := h ∘ circleEquiv.symm
  have hg : MemLp g q circleHaar := by
    rw [← preserving.map_eq, circleEquiv.measurableEmbedding.memLp_map_measure_iff]
    simpa only [Hardy.dm, Function.comp_def, g, Homeomorph.symm_apply_apply] using hh
  have hc : ∀ k : ℤ, k < 0 → coeff g k = 0 := by
    intro k hk
    rw [coeff, ← CircleMeasure.integral_comp, ← hv k hk]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun t => ?_
    change (circleEquiv t : ℂ) ^ (-k) * g (circleEquiv t) = fourier (-k) t • h t
    rw [coe_circleEquiv, Hardy.η, HardySpec.η, fourier_one, fourier_apply,
      AddCircle.toCircle_zsmul, Circle.coe_zpow]
    simp only [g, Function.comp_apply, Homeomorph.symm_apply_apply, smul_eq_mul]
  have he : poisson h = fun z : Disk => extension g z := by
    funext z
    rw [extension, ← CircleMeasure.integral_comp]
    simp only [g, Function.comp_apply, Homeomorph.symm_apply_apply]
    rfl
  obtain ⟨ha, _, hm, hi, ht⟩ := HardyInverse.inverse hq hg hc
  rw [he]
  refine ⟨mem _ ha _ hm hi, ?_⟩
  filter_upwards [preserving.quasiMeasurePreserving.tendsto_ae.eventually ht] with t hnt
  simpa only [g, Function.comp_apply, Homeomorph.symm_apply_apply] using
    H2Limits.star_eq_of_nt hnt

theorem boundaryIsometry_conditional (hf : HardyFourierSpec.boundaryEmbedding) :
    boundaryIsometry := by
  constructor
  · intro p hp
    have hp' : 0 < p := zero_lt_one.trans_le hp
    have hq : 1 ≤ ENNReal.ofReal p := by
      exact ENNReal.one_le_ofReal.mpr hp
    refine assemble hq (Hardy.finiteNormLaws p hp').1 (hf.1 p hp) ?_
    intro f ha C hm _
    refine ⟨hp', ha, C, ?_⟩
    simpa only [ENNReal.toReal_ofReal hp'.le] using hm ENNReal.ofReal_ne_top
  · refine assemble le_top Hardy.infinityNormLaws.1 hf.2 ?_
    intro f ha C _ hi
    exact ⟨ha, C, hi rfl⟩

end FourVolumeAnalysis.AN04.D01_10

theorem _root_.«FourVolumeAnalysis».«AN04».«D01_10».«boundaryIsometry» : _root_.«FourVolumeAnalysis».«AN04».«D01_10Spec».«boundaryIsometry» :=
  @_root_.«FourVolumeAnalysis».«AN04».«D01_10».«boundaryIsometry_conditional» (@_root_.«FourVolumeAnalysis».«AN04».«HardyFourier».«boundaryEmbedding»)
