import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS

open ExpandedFA.P1

namespace JointAnalysis.AN07.D02_04Spec

def Extension : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E],
    LCS 𝕜 E → ∀ (M : Submodule 𝕜 E) (p : Seminorm 𝕜 M), Continuous p →
      ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ m : M, q m.val = p m

def Separation : Prop :=
  ∀ {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E],
    LCS 𝕜 E → ∀ (M : Submodule 𝕜 E), IsClosed (M : Set E) →
      ∀ x : E, x ∉ M → ∃ q : Seminorm 𝕜 E, Continuous q ∧
        (∀ m : M, q m.val = 0) ∧ 0 < q x

end JointAnalysis.AN07.D02_04Spec
