import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInformation
import Mathlib.MeasureTheory.MeasurableSpace.Prod

open MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.ApMutual.Specs

open ApEntropyDefsSpec
open ApInformation.Specs (posteriorDivergence)

noncomputable def conditionalMutualInformation {α β Ω : Type*}
    [m : MeasurableSpace Ω] [mβ : MeasurableSpace β] (μ : Measure Ω)
    (G : MeasurableSpace Ω) (A : Ω → α) (B : Ω → β) : ℝ :=
  @conditionalEntropyReal α Ω m μ G A -
    @conditionalEntropyReal α Ω m μ (G ⊔ mβ.comap B) A

def ConditionalMutualInformationType :=
  ∀ {α β Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace β], Measure Ω →
    MeasurableSpace Ω → (Ω → α) → (Ω → β) → ℝ

def ExpectedPosteriorDivergence : Prop :=
  ∀ {α β Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [mβ : MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A → Measurable[m] B →
      (∫⁻ ω, @posteriorDivergence α Ω m μ G (G ⊔ mβ.comap B) A ω ∂μ) =
        ENNReal.ofReal (@conditionalMutualInformation α β Ω m mβ μ G A B)

def Nonnegative : Prop :=
  ∀ {α β Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [mβ : MeasurableSpace β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A → Measurable[m] B →
      0 ≤ @conditionalMutualInformation α β Ω m mβ μ G A B

def ChainRule : Prop :=
  ∀ {α β γ Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [mβ : MeasurableSpace β]
    [mγ : MeasurableSpace γ] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α} {B : Ω → β} {C : Ω → γ},
    G ≤ m → Measurable[m] A → Measurable[m] B → Measurable[m] C →
      @conditionalMutualInformation α (β × γ) Ω m (mβ.prod mγ) μ G A
        (fun ω => (B ω, C ω)) =
      @conditionalMutualInformation α β Ω m mβ μ G A B +
        @conditionalMutualInformation α γ Ω m mγ μ (G ⊔ mβ.comap B) A C

def ExpectedJointDivergence : Prop :=
  ∀ {α β Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [mβ : MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A → Measurable[m] B →
      (∫⁻ ω, relativeEntropy
        (@conditionalLaw (α × β) Ω m μ G (fun x => (A x, B x)) ω)
        (fun ab => @conditionalLaw α Ω m μ G A ω ab.1 *
          @conditionalLaw β Ω m μ G B ω ab.2) ∂μ) =
        ENNReal.ofReal (@conditionalMutualInformation α β Ω m mβ μ G A B)

def Symmetry : Prop :=
  ∀ {α β Ω : Type*} [m : MeasurableSpace Ω] [mα : MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [mβ : MeasurableSpace β]
    [MeasurableSingletonClass β] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A → Measurable[m] B →
      @conditionalMutualInformation α β Ω m mβ μ G A B =
        @conditionalMutualInformation β α Ω m mα μ G B A

end OrdinaryV89.ApMutual.Specs
