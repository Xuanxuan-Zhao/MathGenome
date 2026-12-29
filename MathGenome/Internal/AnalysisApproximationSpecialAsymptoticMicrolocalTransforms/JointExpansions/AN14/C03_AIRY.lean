import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_AIRY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SeriesData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS

open MeasureTheory
namespace JointExpansions.AN14
open JointExpansions.AN15.Airy

theorem airyNormalization : Expected.airyNormalization := by
  refine ⟨?_, fun _ => rfl, canonicalAi, canonicalBi, asymptotics.2.2⟩
  intro z
  have ray (u : ℂ) (hu : u = uPlus ∨ u = uMinus) :
      IntegrableOn (fun r : ℝ => u * kernel (r * u) z) (Set.Ioi 0) := by
    have h := rayMoment_integrable u hu 0 z
    unfold rayMoment at h
    simpa only [pow_zero, mul_one] using h
  have hp := ray uPlus (.inl rfl)
  have hm := ray uMinus (.inr rfl)
  refine ⟨hp, hm, ?_⟩
  unfold Ai
  rw [integral_sub hp hm]

end JointExpansions.AN14
