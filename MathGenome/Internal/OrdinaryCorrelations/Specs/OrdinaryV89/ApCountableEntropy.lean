import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs

open MeasureTheory
open scoped ENNReal

namespace OrdinaryV89.ApCountableEntropy.Specs

open ApEntropyDefsSpec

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
      @conditionalEntropy _ _ m μ (G ⊔ mα.comap A) B = 0 ∧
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

def ZeroConditionalEntropyIffRecoverable : Prop :=
  ∀ {α Ω : Type*} [Countable α] [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
    (@conditionalEntropy _ _ m μ G A = 0 ↔ ∃ R : Ω → α, Measurable[G] R ∧ R =ᵐ[μ] A)

end OrdinaryV89.ApCountableEntropy.Specs
