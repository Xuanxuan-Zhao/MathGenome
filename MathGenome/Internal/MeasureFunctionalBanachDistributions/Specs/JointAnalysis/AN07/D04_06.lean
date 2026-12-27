import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.TvsDefinitions
import Mathlib.Analysis.LocallyConvex.WithSeminorms

open ExpandedFA.P1

namespace JointAnalysis.AN07.D04_06Spec

/-- AN07-D04-06. The estimate uses one member of each given sequence. -/
def SeparateContinuity : Prop :=
  ∀ {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [Module ℝ E] [Module ℝ F]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    FrechetSpace 𝕜 E → FrechetSpace 𝕜 F →
    ∀ {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F},
    WithSeminorms p → WithSeminorms q → Monotone p → Monotone q →
    ∀ B : E →ₗ[𝕜] F →ₗ[𝕜] 𝕜,
    (∀ y, Continuous (fun x => B x y)) → (∀ x, Continuous (B x)) →
    (∃ (r s : ℕ) (C : ℝ), 0 < C ∧ ∀ x y, ‖B x y‖ ≤ C * p r x * q s y) ∧
      Continuous (fun z : E × F => B z.1 z.2)

end JointAnalysis.AN07.D04_06Spec
