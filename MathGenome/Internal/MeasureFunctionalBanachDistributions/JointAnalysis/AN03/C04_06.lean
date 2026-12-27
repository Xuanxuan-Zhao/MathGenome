import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C04_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C04_09
import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch04.Disintegration
import MathGenome.Internal.ProbabilityFoundations.ProbabilityFoundations.Ch04.DisintegrationUniqueness

open MeasureTheory ProbabilityTheory ProbabilityFoundations.Ch04

universe u v

namespace JointAnalysis.AN03.C04_06

theorem disintegration : Specs.JointAnalysis.AN03.C04_06.disintegration.{u,v} := by
  intro S T mS mT hne hT M hM
  let μ := M.map Prod.fst
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hM
  refine ⟨hμ, ?_, ProbabilityFoundations.Ch04.disintegration hT M μ rfl, ?_⟩
  · intro A hA
    have hpre : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set T) := by
      ext z
      simp
    rw [← hpre]
    exact C04_09.pushforward_apply Prod.fst measurable_fst M A hA
  · intro K L hK hL eK eL
    exact disintegration_simultaneous_uniqueness hT μ M rfl K L eK eL

end JointAnalysis.AN03.C04_06
