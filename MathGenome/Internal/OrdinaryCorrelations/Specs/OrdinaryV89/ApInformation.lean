import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory
open scoped ENNReal BigOperators

namespace OrdinaryV89.ApInformation.Specs

open ApEntropyDefsSpec

variable {α Ω : Type*}

/-- Pointwise entropy of the message's posterior law. -/
noncomputable def posteriorEntropy [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F : MeasurableSpace Ω) (C : Ω → α) (ω : Ω) : ℝ :=
  entropyReal (@conditionalLaw α Ω m μ F C ω)

/-- Pointwise divergence of the finer posterior from the coarser posterior. -/
noncomputable def posteriorDivergence [m : MeasurableSpace Ω] (μ : Measure Ω)
    (F G : MeasurableSpace Ω) (C : Ω → α) (ω : Ω) : ℝ≥0∞ :=
  relativeEntropy (@conditionalLaw α Ω m μ G C ω) (@conditionalLaw α Ω m μ F C ω)

def PosteriorTower : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    ∀ a : α, μ[(fun ω => @conditionalLaw α Ω m μ G C ω a) | F] =ᵐ[μ]
      (fun ω => @conditionalLaw α Ω m μ F C ω a)

def PosteriorZero : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    ∀ᵐ ω ∂μ, ∀ a : α, @conditionalLaw α Ω m μ F C ω a = 0 → @conditionalLaw α Ω m μ G C ω a = 0

def ExpectedDivergence : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    (∫⁻ ω, @posteriorDivergence α Ω m μ F G C ω ∂μ) =
      ENNReal.ofReal (@conditionalEntropyReal α Ω m μ F C - @conditionalEntropyReal α Ω m μ G C)

def EventDivergence : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K F G : MeasurableSpace Ω} {C : Ω → α} {s : Set Ω},
    K ≤ F → F ≤ G → G ≤ m → Measurable[m] C → MeasurableSet[K] s → μ s ≠ 0 →
    (∫⁻ ω in s, @posteriorDivergence α Ω m μ F G C ω ∂μ) / μ s =
      ENNReal.ofReal (((∫ ω in s, @posteriorEntropy α Ω m μ F C ω ∂μ) -
        (∫ ω in s, @posteriorEntropy α Ω m μ G C ω ∂μ)) / (μ s).toReal)

def ConditionalDivergenceTelescope : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : MeasurableSpace Ω} (F : ℕ → MeasurableSpace Ω) (n : ℕ) {C : Ω → α},
    K ≤ F 0 → (∀ j < n, F j ≤ F (j + 1)) → F n ≤ m → Measurable[m] C →
    (∀ j < n, (∫⁻ ω, @posteriorDivergence α Ω m μ (F j) (F (j + 1)) C ω ∂μ) ≠ ⊤) ∧
      μ[(fun ω => ∑ j ∈ Finset.range n,
        (@posteriorDivergence α Ω m μ (F j) (F (j + 1)) C ω).toReal) | K] =ᵐ[μ]
      μ[(fun ω => @posteriorEntropy α Ω m μ (F 0) C ω - @posteriorEntropy α Ω m μ (F n) C ω) | K]

end OrdinaryV89.ApInformation.Specs
