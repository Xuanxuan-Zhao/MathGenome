import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_03
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.GeneralBipolar

namespace JointAnalysis.AN07.C04_04.Spec

open ExpandedFA.P1 C12DualPairSpec
universe u v w

/-- For B y x the polar of A is B.flip.polar A. The hull allows the empty sum. -/
def bipolar : Prop := GeneralBipolar.Spec.Bipolar.{u,v,w}

def doubleAnnihilator : Prop := GeneralBipolar.Spec.DoubleAnnihilator.{u,v,w}

/-- Compatibility identifies the continuous functionals as the image of B. -/
def compatible : Prop :=
  ∀ (𝕜 : Type u) (E : Type v) (F : Type w) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F]
    (B : F →ₗ[𝕜] E →ₗ[𝕜] 𝕜), B.SeparatingLeft → B.SeparatingRight →
    letI := Module.restrictScalars ℝ 𝕜 E
    ∀ [t : TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E]
      [LocallyConvexSpace ℝ E],
      (∀ g : E →ₗ[𝕜] 𝕜, Continuous g ↔ ∃ y : F, B y = g) →
      ∀ C : Set E, Convex ℝ C →
        (IsClosed C ↔ @IsClosed E (DualPairTopologyValue 𝕜 E F B) C)

end JointAnalysis.AN07.C04_04.Spec
