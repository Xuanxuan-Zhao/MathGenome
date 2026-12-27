import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.GlobalKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.StrongKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.D04_08

open TopologicalSpace P102.U4
namespace JointAnalysis.AN07

theorem schwartzKernel : Expected.SchwartzKernel := by
  intro a b ha hb U V
  have forms : ∀ B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ,
      ((∀ g, Continuous fun f => B f g) ∧ (∀ f, Continuous (B f))) ↔
      ∃! K : DistributionSpace ℂ (productOpen U V),
        Expected.Represents (fun f g => B f g) K := by
    intro B
    constructor
    · rintro ⟨h₁, h₂⟩
      obtain ⟨K, hK⟩ := globalKernel a b ha hb U V B h₁ h₂
      refine ⟨K, hK, fun L hL => kernelUniqueness a b U V L K ?_⟩
      exact fun f g h e => (hL f g h e).symm.trans (hK f g h e)
    · rintro ⟨K, hK, _⟩
      have he : ∀ f g, B f g = kernelOperator K f g :=
        fun f g => hK f g (productTest f g) (fun _ => rfl)
      obtain ⟨h₁, h₂⟩ := operatorSeparate a b U V (kernelOperator K)
      exact ⟨fun g => (h₁ g).congr (fun f => (he f g).symm),
        fun f => (h₂ f).congr (fun g => (he f g).symm)⟩
  refine ⟨forms, ?_, ?_⟩
  · intro A
    let B : TestSpace ℂ U →ₗ[ℂ] TestSpace ℂ V →ₗ[ℂ] ℂ :=
      { toFun := fun f => (A f).toLinearMap
        map_add' := fun f g => by rw [map_add]; rfl
        map_smul' := fun c f => by rw [map_smul]; rfl }
    exact (forms B).mp (operatorSeparate a b U V A)
  · intro K
    refine ⟨kernelOperator K, ?_, ?_⟩
    · intro f g h e
      exact (kernelOperator_apply K f g).trans
        (congrArg K (show h = productTest f g from TestFunction.ext e).symm)
    · intro A hA
      apply ContinuousLinearMap.ext
      intro f
      apply ContinuousLinearMap.ext
      intro g
      exact hA f g (productTest f g) (fun _ => rfl)

end JointAnalysis.AN07
