import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D04_SOBOLEV
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.SobolevRepresentation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.KernelSharpness

open MeasureTheory Set
open scoped ENNReal

namespace JointExpansions.AN13.Sobolev

theorem sharpSobolev : sharpSobolevSpec := by
  intro m μ hμ q a b hI n hex p p' hconj
  have hp := ENNReal.HolderConjugate.one_le p p'
  obtain ⟨hK, ⟨B, hB⟩, _⟩ := errorKernel_properties hI (Nat.succ_pos n)
  have hbounded : MemLp (errorKernel μ q (n + 1)) ∞ (volume.restrict (Icc a b)) := by
    apply MemLp.of_bound hK.aestronglyMeasurable B
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (Real.norm_eq_abs _).trans_le (hB t ht)
  have hsharp := kernelSharpness a b hI.1 _ p p' hconj hbounded
  refine ⟨fun _ _ hg hf => representation hI hex hp hg hf, ?_, ?_⟩
  · intro f g hg hf
    rw [representation hI hex hp hg hf]
    exact hsharp.1 g hg
  · intro C hC
    apply hsharp.2
    intro g hg
    obtain ⟨f, hf, _⟩ := realization hI.1 n hp hg
    rw [← representation hI hex hp hg hf]
    exact hC f g hg hf

end JointExpansions.AN13.Sobolev
