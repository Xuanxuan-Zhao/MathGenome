import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TensorEvaluation
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.EquicontinuousTests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.FiniteRadonDual

open MeasureTheory D11.Ch18 ExpandedFA.P1
open scoped ENNReal
namespace JointAnalysis.AN07.D03_05Spec
open TensorEvaluationSpec TensorTopologySpec Specs.JointAnalysis.AN03.C03_03

def uniformConvergence.{a,b,c,d} : Prop := EquicontinuousTestsSpec.uniformConvergence.{a,b,c,d}

noncomputable def integrand {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E] [AddCommGroup F]
    [Module 𝕜 E] [Module 𝕜 F] [TopologicalSpace E] [TopologicalSpace F]
    (p : Seminorm 𝕜 E) (q : Seminorm 𝕜 F) (u : Space false 𝕜 E F)
    (z : Disk p × Disk q) : 𝕜 :=
  D03_01Spec.productEvalValue z.1.val.toStrongDual z.2.val.toStrongDual u


def realDual : Prop :=
  ∀ (E F : Type*) [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS ℝ E → LCS ℝ F → ∀ L : Space false ℝ E F → ℝ,
    (∃ A : Space false ℝ E F →L[ℝ] ℝ, ∀ u, L u = A u) ↔
      ∃ (p : Seminorm ℝ E) (q : Seminorm ℝ F), Continuous p ∧ Continuous q ∧
        ∃ _hc : CompactSpace (Disk p × Disk q),
          letI : MeasurableSpace (Disk p × Disk q) := borel (Disk p × Disk q)
          ∃ ν : @SignedMeasure (Disk p × Disk q) (borel (Disk p × Disk q)),
            ν.variation Set.univ < ∞ ∧ isFullyRegular ν.variation ∧
            ∀ u, ∃ h : signedIntegrable_value ν (integrand p q u),
              L u = signedIntegral_value ν (integrand p q u) h

def complexDual : Prop :=
  ∀ (E F : Type*) [AddCommGroup E] [AddCommGroup F] [Module ℂ E] [Module ℂ F]
    [Module ℝ E] [Module ℝ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace E] [TopologicalSpace F] [T2Space E] [T2Space F],
    LCS ℂ E → LCS ℂ F → ∀ L : Space false ℂ E F → ℂ,
    (∃ A : Space false ℂ E F →L[ℂ] ℂ, ∀ u, L u = A u) ↔
      ∃ (p : Seminorm ℂ E) (q : Seminorm ℂ F), Continuous p ∧ Continuous q ∧
        ∃ _hc : CompactSpace (Disk p × Disk q),
          letI : MeasurableSpace (Disk p × Disk q) := borel (Disk p × Disk q)
          ∃ ν : @ComplexMeasure (Disk p × Disk q) (borel (Disk p × Disk q)),
            ν.variation Set.univ < ∞ ∧ isFullyRegular ν.variation ∧
            ∀ u, ∃ h : complexIntegrable_value ν (integrand p q u),
              L u = complexIntegral_value ν (integrand p q u) h

end JointAnalysis.AN07.D03_05Spec
