import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs

open MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.ApEntropy.Specs

open ApEntropyDefsSpec

variable {α β Ω : Type*}

def EntropySupportBound : Prop :=
  ∀ {α : Type*} {p : α → ℝ}, IsProbabilityVector p →
    (Function.support p).Finite →
    entropy p ≤ ENNReal.ofReal (Real.log ((Function.support p).ncard : ℝ))

def LetterRangeBound : Prop :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → α},
    Measurable A → (Set.range A).Finite →
    0 ≤ letterEntropyReal μ A ∧
      letterEntropyReal μ A ≤ Real.log ((Set.range A).ncard : ℝ)

def ConditionalSupportBound : Prop :=
  ∀ {α Ω : Type*} [Fintype α] [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
      @conditionalEntropy _ _ m μ G A ≤
        ∫⁻ ω, ENNReal.ofReal
          (Real.log ((Function.support (@conditionalLaw _ _ m μ G A ω)).ncard : ℝ)) ∂μ

def ConditioningDecreases : Prop :=
  ∀ {α Ω : Type*} [Countable α] [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {A : Ω → α}, F ≤ G → G ≤ m → Measurable[m] A →
      @conditionalEntropy _ _ m μ G A ≤ @conditionalEntropy _ _ m μ F A

def ConditionalChainRule : Prop :=
  ∀ {α β Ω : Type*} [Countable α] [Countable β] [m : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A → Measurable[m] B →
      @conditionalEntropy _ _ m μ G (fun ω => (A ω, B ω)) =
        @conditionalEntropy _ _ m μ G A + @conditionalEntropy _ _ m μ (G ⊔ mα.comap A) B

def ConditionalSubadditivity : Prop :=
  ∀ {α β Ω : Type*} [Countable α] [Countable β] [m : MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A → Measurable[m] B →
      @conditionalEntropy _ _ m μ G (fun ω => (A ω, B ω)) ≤
        @conditionalEntropy _ _ m μ G A + @conditionalEntropy _ _ m μ G B

def EntropyOfDeterminedLetter : Prop :=
  ∀ {α β Ω : Type*} [Countable α] [Countable β] [m : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A →
      Measurable[G ⊔ mα.comap A] B →
      @conditionalEntropy _ _ m μ G B ≤ @conditionalEntropy _ _ m μ G A

def EntropyZeroIff : Prop :=
  ∀ {α : Type*} {p : α → ℝ}, IsProbabilityVector p →
    (entropy p = 0 ↔ ∃ a, p a = 1 ∧ ∀ b ≠ a, p b = 0)

def ZeroConditionalEntropyRecovery : Prop :=
  ∀ {α Ω : Type*} [Countable α] [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
    @conditionalEntropy _ _ m μ G A = 0 →
      ∃ R : Ω → α, Measurable[G] R ∧ R =ᵐ[μ] A ∧
        ∀ᵐ ω ∂μ, @conditionalLaw _ _ m μ G A ω (R ω) = 1

def ContinuousOnSimplex : Prop :=
  ∀ {α : Type*} [Fintype α],
    ContinuousOn (fun p : α → ℝ => entropyReal p) {p | IsProbabilityVector p}

end OrdinaryV89.ApEntropy.Specs
