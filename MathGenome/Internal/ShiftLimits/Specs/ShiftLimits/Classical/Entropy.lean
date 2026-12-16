import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApEntropyDefs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory
open scoped ENNReal BigOperators

namespace ShiftLimits.Classical.EntropySpec

open OrdinaryV89.ApEntropyDefsSpec

/-- Shannon entropy in nats on the finite simplex. The summand at zero is zero. -/
def FiniteEntropyFormula : Prop :=
  ∀ {α : Type*} [Fintype α] {p : α → ℝ}, IsProbabilityVector p →
    entropyReal p = -(∑ a, p a * Real.log (p a))

def ContinuousOnSimplex : Prop :=
  ∀ {α : Type*} [Fintype α],
    ContinuousOn (fun p : α → ℝ => entropyReal p) {p | IsProbabilityVector p}

/-- For a finite alphabet the expected entropy also has an ordinary real integral. -/
def FiniteConditionalEntropyFormula : Prop :=
  ∀ {α Ω : Type*} [Fintype α] [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} (A : Ω → α),
    G ≤ m →
      @conditionalEntropy _ _ m μ G A ≠ ⊤ ∧
      @conditionalEntropyReal _ _ m μ G A =
        ∫ ω, entropyReal (@conditionalLaw _ _ m μ G A ω) ∂μ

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
      @conditionalEntropy _ _ m μ (G ⊔ mα.comap A) B = 0 ∧
        @conditionalEntropy _ _ m μ G B ≤ @conditionalEntropy _ _ m μ G A

def EntropyOfAeDeterminedLetter : Prop :=
  ∀ {α β Ω : Type*} [Countable α] [Countable β] [m : MeasurableSpace Ω]
    [mα : MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α} {B : Ω → β} {R : Ω → β}, G ≤ m → Measurable[m] A →
      Measurable[G ⊔ mα.comap A] R → R =ᵐ[μ] B →
      @conditionalEntropy _ _ m μ (G ⊔ mα.comap A) B = 0 ∧
        @conditionalEntropy _ _ m μ G B ≤ @conditionalEntropy _ _ m μ G A

def EntropyZeroIff : Prop :=
  ∀ {α : Type*} {p : α → ℝ}, IsProbabilityVector p →
    (entropy p = 0 ↔ ∃ a, p a = 1 ∧ ∀ b ≠ a, p b = 0)

/-- A fixed enumeration orders letters in case of ties. The point-mass
conclusion gives a unique maximizer almost surely. -/
def ZeroConditionalEntropyRecovery : Prop :=
  ∀ {α Ω : Type*} [Countable α] [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
    @conditionalEntropy _ _ m μ G A = 0 →
      ∃ R : Ω → α, Measurable[G] R ∧ R =ᵐ[μ] A ∧
        ∀ᵐ ω ∂μ,
          let p := @conditionalLaw _ _ m μ G A ω
          p (R ω) = 1 ∧
            (∀ b, p b ≤ p (R ω)) ∧
            (∀ e : α ↪ ℕ, ∀ b, p b = p (R ω) → e (R ω) ≤ e b)

def ZeroConditionalEntropyIffRecoverable : Prop :=
  ∀ {α Ω : Type*} [Countable α] [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
    (@conditionalEntropy _ _ m μ G A = 0 ↔ ∃ R : Ω → α, Measurable[G] R ∧ R =ᵐ[μ] A)

end ShiftLimits.Classical.EntropySpec
