import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_04

open MeasureTheory
universe u v
namespace Specs.JointAnalysis.AN03.PettisSeries
open D01_04

/-- Norm countable additivity in AN03-D01-05. -/
def hasSum_pettisIntegral : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete]
    (f : X → E) (hf : PettisIntegrableValue 𝕜 μ f)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)),
    Pairwise (Function.onFun Disjoint A) →
    HasSum (fun n => pettisIntegralValue 𝕜 μ f hf (A n) (hA n))
      (pettisIntegralValue 𝕜 μ f hf (⋃ n, A n) (MeasurableSet.iUnion hA))

end Specs.JointAnalysis.AN03.PettisSeries
