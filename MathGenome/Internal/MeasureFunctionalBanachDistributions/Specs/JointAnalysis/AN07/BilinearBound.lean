import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_02

open ExpandedFA.P1

namespace JointAnalysis.AN07.BilinearBoundSpec

def Criterion : Prop :=
  ∀ {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G]
    [Module ℝ E] [Module ℝ F] [Module ℝ G]
    [IsScalarTower ℝ 𝕜 E] [IsScalarTower ℝ 𝕜 F] [IsScalarTower ℝ 𝕜 G]
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    [T2Space E] [T2Space F] [T2Space G],
    LCS 𝕜 E → LCS 𝕜 F → LCS 𝕜 G → ∀ b : E →ₗ[𝕜] F →ₗ[𝕜] G,
    Continuous (fun z : E × F => b z.1 z.2) ↔
      ∀ r : Seminorm 𝕜 G, Continuous r →
        ∃ (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F), Continuous p ∧ Continuous q ∧
          ∀ x y, r (b x y) ≤ p x * q y

def IncreasingBound : Prop :=
  ∀ {𝕜 E F G : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module 𝕜 E] [Module 𝕜 F] [Module 𝕜 G]
    [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {p : ℕ → Seminorm 𝕜 E} {q : ℕ → Seminorm 𝕜 F},
    WithSeminorms p → WithSeminorms q → Monotone p → Monotone q →
    ∀ b : E →ₗ[𝕜] F →ₗ[𝕜] G, Continuous (fun z : E × F => b z.1 z.2) →
    ∀ r : Seminorm 𝕜 G, Continuous r →
      ∃ (i j : ℕ) (C : ℝ), 0 < C ∧ ∀ x y, r (b x y) ≤ C * p i x * q j y

end JointAnalysis.AN07.BilinearBoundSpec
