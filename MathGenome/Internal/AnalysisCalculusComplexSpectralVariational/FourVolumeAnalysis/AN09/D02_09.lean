import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D02_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FourierPairing
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.FourierNorm
import Mathlib.Analysis.InnerProductSpace.Dual

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace Real
namespace FourVolumeAnalysis.AN09
open WaveSpec
universe u

theorem boundedDensity_dense : SpectralPairingSpec.boundedDensity_dense.{u} := by
  intro H _ _ _ A ha
  obtain ⟨hc, hac⟩ := acSpace_characterization A ha
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ hc
    rintro x ⟨w, _, _, _, he⟩
    apply (hac x).mpr
    rw [he]
    exact withDensity_absolutelyContinuous _ _
  intro x hx
  obtain ⟨w, hw, hp, _, _, _, ht, hb⟩ := densityApproximation A ha x hx
  apply mem_closure_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have hs : MeasurableSet {r | w r ≤ (n : ℝ)} := measurableSet_le hw measurable_const
  exact ⟨_, hw.indicator hs, fun r => Set.indicator_nonneg (fun y _ => hp y) r,
    (hb n).2⟩

theorem spectralPairing_bound : SpectralPairingSpec.spectralPairing_bound.{u} := by
  intro H _ _ _ A ha x v w hw hp hm he
  obtain ⟨h, _, hi, _, horbit, hsq⟩ := orbitPairing A ha x v w hw hp he
  obtain ⟨hg, hle⟩ := hsq hm
  obtain ⟨hint, heq⟩ := spectral_plancherel _ hi hg
  simp only [horbit, Complex.ofReal_neg, mul_neg, neg_mul] at *
  refine ⟨hint, heq.trans_le ?_⟩
  rw [mul_assoc (2 * π)]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

theorem waveEvolution_weak_decay : SpectralPairingSpec.waveEvolution_weak_decay.{u} := by
  intro H _ _ _ A ha x hx L
  obtain ⟨w, hw, hp, he, _⟩ := densityApproximation A ha x hx
  let v := (InnerProductSpace.toDual ℂ H).symm L
  obtain ⟨h, _, hi, _, horbit, _⟩ := orbitPairing A ha x v w hw hp he
  have hL (y : H) : L y = ⟪v, y⟫_ℂ := (InnerProductSpace.toDual_symm_apply).symm
  have hd := spectral_decay _ hi
  simp only [hL, horbit, Complex.ofReal_neg, mul_neg, neg_mul] at hd ⊢
  exact hd

end FourVolumeAnalysis.AN09
