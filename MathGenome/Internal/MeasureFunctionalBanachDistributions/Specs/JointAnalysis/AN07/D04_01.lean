import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrongDual
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakModels
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C01_01
import Mathlib.Analysis.LocallyConvex.WeakDual

namespace JointAnalysis.AN07.D04_01.Spec
universe u v w

def Topologies : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousSMul 𝕜 E],
    WithSeminorms (fun x : E =>
      (LinearMap.toSeminormFamily (topDualPairing 𝕜 E) x : Seminorm 𝕜 (WeakDual 𝕜 E))) ∧
    (∀ (x : E) (f : WeakDual 𝕜 E),
      LinearMap.toSeminormFamily (topDualPairing 𝕜 E) x f.toStrongDual = ‖f x‖) ∧
    StrongDualSpec.Formula 𝕜 E ∧ StrongDualSpec.Generates 𝕜 E ∧
    Continuous (StrongDual.toWeakDual : StrongDual 𝕜 E ≃ₗ[𝕜] WeakDual 𝕜 E)

def Transpose : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] (T : E →L[𝕜] F),
    Continuous (fun μ : WeakDual 𝕜 F => StrongDual.toWeakDual (μ.toStrongDual.comp T)) ∧
    Continuous (fun μ : StrongDual 𝕜 F => μ.comp T)

def NormTopology : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E],
    WithSeminorms (fun _ : Unit => normSeminorm 𝕜 (StrongDual 𝕜 E)) ∧
    ∀ f : StrongDual 𝕜 E, ‖f‖ = sSup ((fun x => ‖f x‖) '' {x : E | ‖x‖ ≤ 1})

end JointAnalysis.AN07.D04_01.Spec
