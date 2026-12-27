import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Mackey

namespace JointAnalysis.AN07.MackeyDual.Spec
universe u v w

def continuous_iff : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜), B.SeparatingLeft → B.SeparatingRight →
    letI := Mackey.Spec.tauValue B
    ∀ g : E →ₗ[𝕜] 𝕜, Continuous g ↔ ∃ y : F, B y = g

end JointAnalysis.AN07.MackeyDual.Spec
