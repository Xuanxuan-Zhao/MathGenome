import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D04_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.BilinearBound
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SchwartzFrechet
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SeparateBilinear
import MathGenome.Internal.FourierSobolev.P102.U4.StrictLF
import MathGenome.Internal.FourierSobolev.P102.U4.LocalOrder

open TopologicalSpace P102.U4 ExpandedFA.P1

namespace JointAnalysis.AN11.D04_02

private theorem fSpaceOfComplete {A : Type*} [AddCommGroup A] [Module ℂ A]
    [UniformSpace A] [IsUniformAddGroup A] [ContinuousSMul ℂ A]
    (hm : MetrizableSpace A) (hc : CompleteSpace A) : FSpace ℂ A := by
  refine ⟨inferInstance, inferInstance, hm, ?_⟩
  unfold TranslationComplete
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  exact hc

theorem fixedSupports : D04_02Spec.fixedSupports := by
  intro d e X Y E _ _ _ _ _ _ B h₁ h₂ K L hK hL q hq
  obtain ⟨tK, mK, _, cK, pK⟩ := fixedSupportFrechet d ℂ K
  obtain ⟨tL, mL, _, _, pL⟩ := fixedSupportFrechet e ℂ L
  let i := stageInclusion ℂ hK
  let j := stageInclusion ℂ hL
  let b := B.compl₁₂ i.toLinearMap j.toLinearMap
  have hb := separately_continuous_bilinear_continuous (fSpaceOfComplete mK cK) b
    (fun g => (h₁ (j g)).comp i.continuous)
    (fun f => (h₂ (i f)).comp j.continuous)
  exact AN07.BilinearBound.increasingBound pK pL
    (coordinateSupSeminorm_monotone ℂ K) (coordinateSupSeminorm_monotone ℂ L) b hb q hq

theorem schwartz : D04_02Spec.schwartz := by
  intro d e E _ _ _ _ _ _ B h₁ h₂ q hq
  obtain ⟨_, _, td, md, cd⟩ := Schwartz.frechet d
  obtain ⟨_, _, te, me, _⟩ := Schwartz.frechet e
  obtain ⟨hd, _, pd⟩ := Schwartz.diagonal d
  obtain ⟨he, _, pe⟩ := Schwartz.diagonal e
  have hb := separately_continuous_bilinear_continuous (fSpaceOfComplete md cd) B h₁ h₂
  exact AN07.BilinearBound.increasingBound pd pe hd he B hb q hq

end JointAnalysis.AN11.D04_02
