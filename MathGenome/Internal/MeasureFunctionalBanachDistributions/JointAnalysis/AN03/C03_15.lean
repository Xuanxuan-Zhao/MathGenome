import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.VectorImage
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.ClosedDensity
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C03_12

open MeasureTheory
universe u v w z
namespace JointAnalysis.AN03.C03_15
open C03_12

private theorem transport :
  ∀ {𝕜 : Type w} [RCLike 𝕜] {E : Type v} {F : Type z}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (_e : E ≃L[𝕜] F),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
    RNP.{v,u} E → RNP.{z,u} F := by
  intro 𝕜 _ E F _ _ _ _ _ _ e
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
  intro h X _ μ _ m hb ha
  let T := e.symm.toContinuousLinearMap
  obtain ⟨f, hf, he⟩ := h X μ _ (VectorImage.boundedVariation T m hb)
    (VectorImage.absolutelyContinuous T m μ ha)
  refine ⟨fun x => e (f x), e.toContinuousLinearMap.integrable_comp hf, ?_⟩
  intro A hA
  change m A = ∫ x in A, e.toContinuousLinearMap (f x) ∂μ
  rw [e.toContinuousLinearMap.integral_comp_comm hf.integrableOn, ← he A hA]
  exact (e.apply_symm_apply (m A)).symm

theorem rnp_iso :
  ∀ {𝕜 : Type w} [RCLike 𝕜] {E : Type v} {F : Type z}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    (_e : E ≃L[𝕜] F),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    letI : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ 𝕜 F
    RNP.{v,u} E ↔ RNP.{z,u} F := by
  intro 𝕜 _ E F _ _ _ _ _ _ e
  exact ⟨transport e, transport e.symm⟩

theorem rnp_closed :
  ∀ {𝕜 : Type w} [RCLike 𝕜] {E : Type v}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
    (Y : Submodule 𝕜 E) (hY : IsClosed (Y : Set E)),
    letI : CompleteSpace Y := hY.isComplete.completeSpace_coe
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    letI : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
    RNP.{v,u} E → RNP.{v,u} Y := by
  intro 𝕜 _ E _ _ _ Y hY
  let : CompleteSpace Y := hY.isComplete.completeSpace_coe
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  intro h X _ μ _ m hb ha
  obtain ⟨f, hf, he⟩ := h X μ _ (VectorImage.boundedVariation Y.subtypeL m hb)
    (VectorImage.absolutelyContinuous Y.subtypeL m μ ha)
  obtain ⟨_, g, hg, hgf⟩ := ClosedDensity.exists_density μ Y f hY
    ((D01_02.identification μ f).mpr hf) (by
      intro A hA
      rw [← he A hA]
      exact (m A).property)
  have hi := (D01_02.identification μ g).mp hg
  refine ⟨g, hi, ?_⟩
  intro A hA
  apply Subtype.ext
  change Y.subtypeL (m A) = Y.subtypeL (∫ x in A, g x ∂μ)
  rw [← Y.subtypeL.integral_comp_comm hi.integrableOn]
  exact (he A hA).trans (integral_congr_ae (ae_restrict_of_ae hgf.symm))

end JointAnalysis.AN03.C03_15
