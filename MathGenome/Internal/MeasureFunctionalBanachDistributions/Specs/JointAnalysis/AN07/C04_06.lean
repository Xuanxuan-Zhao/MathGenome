import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.WeakProjection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_01

namespace JointAnalysis.AN07.C04_06.Spec

def restriction : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [T2Space E],
    ExpandedFA.P1.LCS 𝕜 E → ∀ M : Submodule 𝕜 E,
      Topology.IsInducing (WeakSpace.map M.subtypeL)

/-- Pullback from the original quotient is linear, injective and has
exactly the functionals vanishing on M as its range. -/
def dual : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (M : Submodule 𝕜 E),
    ∃ P : ((E ⧸ M) →L[𝕜] 𝕜) →ₗ[𝕜] (E →L[𝕜] 𝕜),
      (∀ g x, P g x = g (M.mkQ x)) ∧ Function.Injective P ∧
      ∀ f, f ∈ P.range ↔ ∀ x ∈ M, f x = 0

/-- WeakSpace on the quotient uses the original quotient dual,
identified by pullback in dual. Openness works even without closedness. -/
def quotient : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (M : Submodule 𝕜 E),
    Topology.IsQuotientMap (WeakSpace.map M.mkQL)

end JointAnalysis.AN07.C04_06.Spec
