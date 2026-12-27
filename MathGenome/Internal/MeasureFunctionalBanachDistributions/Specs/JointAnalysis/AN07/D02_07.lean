import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.TestStages
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.BoundedSets

open TopologicalSpace Topology Filter P102.U4 ExpandedFA.P1

namespace JointAnalysis.AN07.D02_07Spec

def BoundedCriterion : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (B : Set (TestSpace 𝕜 Ω)),
    Bounded B ↔ ∃ (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Ω)
      (S : Set (FixedSupport d 𝕜 K)), B = stageInclusion 𝕜 h '' S ∧
        ∀ m, BddAbove (coordinateSupSeminorm 𝕜 K m '' S)

def SequenceCriterion : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (u : ℕ → TestSpace 𝕜 Ω),
    Tendsto u atTop (𝓝 0) ↔ ∃ (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Ω)
      (v : ℕ → FixedSupport d 𝕜 K), u = stageInclusion 𝕜 h ∘ v ∧
        ∀ m, Tendsto (fun n => coordinateSupSeminorm 𝕜 K m (v n)) atTop (𝓝 0)

def TestFunctionLimit : Prop :=
  TestStagesSpec.Formula ∧ TestStagesSpec.Stages ∧ TestStagesSpec.Exhaustions ∧
  TestStagesSpec.Strict ∧ BoundedCriterion ∧ SequenceCriterion

end JointAnalysis.AN07.D02_07Spec
