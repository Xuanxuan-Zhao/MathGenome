import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StandardBounds
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Cotlar
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.TruncationRealization
import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.StrongTruncation
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.StandardKernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.WeakTruncation

import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.WeakTruncation
open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace AN06.SingularIntegrals

open Specs.AN06.SingularIntegrals (maximalTruncationWeakOneType standardKernelTheoremType)

private theorem ae_lt_top_of_weak_one {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {g : X → ℝ≥0∞} {B : ℝ≥0∞} (hB : B ≠ ∞)
    (hweak : ∀ t : ℝ, 0 < t → μ {x | ENNReal.ofReal t < g x} ≤ B / ENNReal.ofReal t) :
    ∀ᵐ x ∂μ, g x < ∞ := by
  rw [ae_iff]
  have hlim : Tendsto (fun t : ℝ => B / ENNReal.ofReal t) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_div (a := B) ENNReal.tendsto_ofReal_atTop (.inr hB)
  refine le_antisymm (ge_of_tendsto hlim ?_) bot_le
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  refine (measure_mono ?_).trans (hweak t ht)
  intro x hx
  have hxTop : g x = ∞ := top_le_iff.mp (le_of_not_gt hx)
  show ENNReal.ofReal t < g x
  rw [hxTop]
  exact ENNReal.ofReal_lt_top

/-- Assembly of AN06-C05-04 from the compatible operator extensions, the
pointwise Cotlar estimate, and the endpoint and open-range truncation bounds. -/
theorem standard_kernel_theorem_conditional
    (weak_truncation : maximalTruncationWeakOneType) : standardKernelTheoremType := by
  obtain ⟨C₁, C, hbounds⟩ := standard_bounds
  refine ⟨C₁, C, fun d hd T K α A hK => ?_⟩
  refine ⟨hbounds d hd T K α A hK, cotlar_inequality d hd T K α A hK, ?_, ?_, ?_, ?_⟩
  · intro p hp hpt f hf
    refine ⟨maximalTruncation_measurable hd hK.measurable hK.size hp hpt hf, fun ε hε => ?_⟩
    exact ⟨radialTruncation_measurable hK.measurable hf.aestronglyMeasurable hε,
      radialTruncation_integrable hd hK.measurable hK.size hp hpt hf hε⟩
  · intro f g hfg
    exact ⟨maximalTruncation_congr_ae K hfg, radialTruncation_congr_ae K hfg⟩
  · obtain ⟨Cw, hw⟩ := weak_truncation d hd T K α A hK
    refine ⟨Cw, fun f hf => ?_⟩
    have hweak := (hw f hf).2.2
    have hB : (Cw : ℝ≥0∞) * eLpNorm f 1 volume ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_lt_top.ne
    exact ⟨ae_lt_top_of_weak_one hB hweak, hweak⟩
  · intro p
    obtain ⟨Cp, hp⟩ := strong_truncation d hd T K α A hK p
    exact ⟨Cp, fun f hf => (hp f hf).2⟩

end AN06.SingularIntegrals

theorem _root_.«AN06».«SingularIntegrals».«standard_kernel_theorem» : _root_.«Specs».«AN06».«SingularIntegrals».«standardKernelTheoremType» :=
  @_root_.«AN06».«SingularIntegrals».«standard_kernel_theorem_conditional» (@_root_.«AN06».«SingularIntegrals».«maximalTruncation_weak_one»)
