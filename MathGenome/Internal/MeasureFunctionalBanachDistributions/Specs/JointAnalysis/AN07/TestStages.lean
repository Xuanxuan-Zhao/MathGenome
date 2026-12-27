import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.Tests
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.StrictSystem
import MathGenome.Internal.FourierSobolev.Specs.P102.U4.StrictLF

open P102.U4 TopologicalSpace Topology ExpandedFA.P1

namespace JointAnalysis.AN07.TestStagesSpec

def Exhaustions : Prop :=
  P102.U4.Expected.ExistsTestExhaustion ∧ P102.U4.Expected.ExhaustionCofinality

def Stages : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (K : Compacts (Space d)),
    FrechetSpace 𝕜 (FixedSupport d 𝕜 K) ∧ T2Space (FixedSupport d 𝕜 K) ∧
    WithSeminorms (coordinateSupSeminorm 𝕜 K)

def Images : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (K : Compacts (Space d)) (h : (K : Set (Space d)) ⊆ Ω),
    IsClosedEmbedding (stageInclusion 𝕜 h) ∧
    Set.range (stageInclusion 𝕜 h) = {f | ∀ x ∉ K, f x = 0}

/-- Upper cuts in the nonnegative reals determine the exact maximum of suprema,
with the empty supremum equal to zero. -/
def Formula : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d))
    (K : Compacts (Space d)), (K : Set (Space d)) ⊆ Ω →
    ∀ (m : ℕ) (f : FixedSupport d 𝕜 K) (C : ℝ), 0 ≤ C →
    (coordinateSupSeminorm 𝕜 K m f ≤ C ↔
      ∀ α : MultiIndex d, α.card ≤ m → ∀ x ∈ Ω, ‖multiPartial f α x‖ ≤ C)

def Strict : Prop :=
  ∀ (d : ℕ) (𝕜 : Type) [RCLike 𝕜] (Ω : Opens (Space d)) (e : TestExhaustion Ω),
    IsStrictSystem (fun n => (stageInclusion 𝕜 (e.subset_open n)).toLinearMap) ∧
    TestFunction.topologicalSpace Ω 𝕜 ⊤ = exhaustionTopology 𝕜 e

end JointAnalysis.AN07.TestStagesSpec
