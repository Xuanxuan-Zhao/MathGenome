import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D01_04

open MeasureTheory
universe u v w
namespace Specs.JointAnalysis.AN03.D01_05
open D01_01 D01_04

def bochner_pettis : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete] (f : X → E),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    BochnerIntegrableValue μ f → ∃ hp : PettisIntegrableValue 𝕜 μ f,
      ∀ (A : Set X) (hA : MeasurableSet A),
        pettisIntegralValue 𝕜 μ f hp A hA = ∫ x in A, f x ∂μ

def representative_completion : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) (f : X → E),
    letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    BochnerIntegrableValue μ f →
    (∃ g : X → E, StronglyMeasurable g ∧ f =ᵐ[μ] g ∧ BochnerIntegrableValue μ g ∧
      (∀ ℓ : E →L[𝕜] 𝕜, C02_04.scalarIntegrable_value μ (fun x => ℓ (g x))) ∧
      ∀ A : Set X, MeasurableSet A →
        RepresentsValue 𝕜 μ g A (∫ x in A, g x ∂μ) ∧
        (∫ x in A, g x ∂μ) = ∫ x in (A : Set (NullMeasurableSpace X μ)), f x ∂μ.completion) ∧
    (∃ hp : PettisIntegrableValue 𝕜 μ.completion f,
      ∀ (A : Set (NullMeasurableSpace X μ)) (hA : MeasurableSet A),
        pettisIntegralValue 𝕜 μ.completion f hp A hA = ∫ x in A, f x ∂μ.completion)

def countably_additive : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete]
    (f : X → E) (hf : PettisIntegrableValue 𝕜 μ f)
    (A : ℕ → Set X) (hA : ∀ n, MeasurableSet (A n)),
    Pairwise (Function.onFun Disjoint A) →
    HasSum (fun n => pettisIntegralValue 𝕜 μ f hf (A n) (hA n))
      (pettisIntegralValue 𝕜 μ f hf (⋃ n, A n) (MeasurableSet.iUnion hA))

def map_pettis : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] {E : Type v} [NormedAddCommGroup E]
    (𝕜 : Type) [RCLike 𝕜] [NormedSpace 𝕜 E] [CompleteSpace E]
    {F : Type w} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure X) [μ.IsComplete]
    (f : X → E) (hf : PettisIntegrableValue 𝕜 μ f) (T : E →L[𝕜] F),
    ∃ ht : PettisIntegrableValue 𝕜 μ (T ∘ f), ∀ (A : Set X) (hA : MeasurableSet A),
      pettisIntegralValue 𝕜 μ (T ∘ f) ht A hA = T (pettisIntegralValue 𝕜 μ f hf A hA)

end Specs.JointAnalysis.AN03.D01_05
