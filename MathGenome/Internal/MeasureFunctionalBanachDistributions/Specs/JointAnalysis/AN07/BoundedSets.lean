import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TVS
import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.P1.BalancedBounded

open ExpandedFA.P1

namespace JointAnalysis.AN07.BoundedSetsSpec

def BoundedIff : Prop :=
  ∀ (𝕜 : Type*) {E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [Module ℝ E] [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] (B : Set E),
    Bounded B ↔ Bornology.IsVonNBounded 𝕜 B

def Empty : Prop :=
  ∀ (E : Type*) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E],
    Bounded (∅ : Set E)

universe u v w

def Sequence : Prop := BalancedBoundedSpec.ConvergentSequenceBounded.{u, v}
def Image : Prop := BalancedBoundedSpec.ContinuousLinearImageBounded.{u, v, w}

end JointAnalysis.AN07.BoundedSetsSpec
