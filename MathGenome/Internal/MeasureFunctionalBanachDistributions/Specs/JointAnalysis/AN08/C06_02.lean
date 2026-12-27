import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.TensorFunctors
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PiLinearize
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.EpsRealization
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.PiQuotient

open scoped TensorProduct
open UniformSpace
namespace JointAnalysis.AN08.C06_02Spec
open AN07.TensorTopologySpec C06_01Spec

universe u v w r s t

def estimates : Prop :=
  ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y],
    (∀ a : X ⊗[𝕜] Y, epsValue a ≤ piValue a) ∧
    ∀ (x : X) (y : Y), epsValue (x ⊗ₜ[𝕜] y) = ‖x‖ * ‖y‖ ∧
      piValue (x ⊗ₜ[𝕜] y) = ‖x‖ * ‖y‖

/-- Restriction of a continuous functional to simple tensors, in curried form. -/
def projectiveDual : Prop :=
  ∀ (𝕜 X Y : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace 𝕜 X] [NormedSpace 𝕜 Y],
    letI : Norm (Space true 𝕜 X Y) := ⟨piValue⟩
    ∃ (c : NormedSpace.Core 𝕜 (Space true 𝕜 X Y))
      (h : topology true 𝕜 X Y =
        (PseudoEMetricSpace.ofSeminormedSpaceCore c.toCore).toUniformSpace.toTopologicalSpace),
      letI := NormedAddCommGroup.ofCoreReplaceTopology c h
      letI : NormedSpace 𝕜 (Space true 𝕜 X Y) := ⟨fun a x => (c.norm_smul a x).le⟩
      let j : Space true 𝕜 X Y →ₗᵢ[𝕜] completedValue true 𝕜 X Y := Completion.toComplₗᵢ
      ∃ e : (completedValue true 𝕜 X Y →L[𝕜] 𝕜) ≃ₗᵢ[𝕜] (X →L[𝕜] Y →L[𝕜] 𝕜),
        ∀ f x y, e f x y = f (j (x ⊗ₜ[𝕜] y))

def statement : Prop :=
  AN07.D03_02Spec.norms.{u,v,w} ∧ estimates.{u,v,w} ∧
  TensorFunctorsSpec.extensions.{u,v,w,r,s} ∧
  PiLinearizeSpec.linearization.{u,v,w,t} ∧ projectiveDual.{u,v,w} ∧
  EpsRealizationSpec.inclusions.{u,v,w,r,s} ∧ EpsRealizationSpec.realization.{u,v,w} ∧
  PiQuotientSpec.statement.{u,v,w}

end JointAnalysis.AN08.C06_02Spec
