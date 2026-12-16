import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Entropy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

open MeasureTheory
open scoped ENNReal BigOperators

namespace ShiftLimits.BitRulesSpec

open EntropySpec
open OrdinaryV89.ApEntropyDefsSpec (IsProbabilityVector conditionalLaw)

variable {Ω α β : Type*}

def entropySupportBoundStatement : Prop :=
  ∀ {α : Type*} [Finite α] {p : α → ℝ}, IsProbabilityVector p →
    entropyBits p ≤ Real.log ((Function.support p).ncard : ℝ) / Real.log 2

def letterEntropyRangeBoundStatement : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → α},
    Measurable[m] A →
    0 ≤ letterEntropyBits μ A ∧
      letterEntropyBits μ A ≤
        Real.log ((Set.range A).ncard : ℝ) / Real.log 2

def conditionalEntropySupportBoundStatement : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α}, G ≤ m → Measurable[m] A →
    conditionalEntropyBits (m := m) μ G A ≤
      ∫ x, Real.log ((Function.support (conditionalLaw (m := m) μ G A x)).ncard : ℝ) / Real.log 2 ∂μ

def conditionalEntropyChainRuleStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω] [ma : MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α} {B : Ω → β},
    G ≤ m → Measurable[m] A → Measurable[m] B →
    conditionalEntropyBits (m := m) μ G (fun x => (A x, B x)) =
      conditionalEntropyBits (m := m) μ G A + conditionalEntropyBits (m := m) μ (G ⊔ ma.comap A) B

def conditionalEntropyDecreasesStatement : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {A : Ω → α}, F ≤ G → G ≤ m → Measurable[m] A →
    conditionalEntropyBits (m := m) μ G A ≤ conditionalEntropyBits (m := m) μ F A

def conditionalEntropySubadditiveStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α} {B : Ω → β},
    G ≤ m → Measurable[m] A → Measurable[m] B →
    conditionalEntropyBits (m := m) μ G (fun x => (A x, B x)) ≤
      conditionalEntropyBits (m := m) μ G A + conditionalEntropyBits (m := m) μ G B

def conditionalEntropyBlockSubadditiveStatement : Prop :=
  ∀ {Ω : Type*} {n : ℕ} {α : Fin n → Type*} [m : MeasurableSpace Ω]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)] [∀ i, Finite (α i)]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : (i : Fin n) → Ω → α i}, G ≤ m →
    (∀ i, Measurable[m] (A i)) →
    conditionalEntropyBits (m := m) μ G (fun x i => A i x) ≤ ∑ i, conditionalEntropyBits (m := m) μ G (A i)

def conditionalEntropyDeterminedStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω] [ma : MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] [mb : MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α} {B : Ω → β}, G ≤ m → Measurable[m] A →
    Measurable[G ⊔ ma.comap A] B →
    conditionalEntropyBits (m := m) μ G B ≤ conditionalEntropyBits (m := m) μ G A

def conditionalEntropyLosslessStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Finite α] [MeasurableSpace β]
    [MeasurableSingletonClass β] [Finite β] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {A : Ω → α} {f : α → β}, G ≤ m → Measurable[m] A →
    Set.InjOn f (Set.range A) →
    conditionalEntropyBits (m := m) μ G (f ∘ A) = conditionalEntropyBits (m := m) μ G A

def conditionalEntropyBotStatement : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → α}, Measurable[m] A →
    conditionalEntropyBits μ ⊥ A = letterEntropyBits μ A

def entropyContinuousOnSimplexStatement : Prop :=
  ∀ {α : Type} [Fintype α],
    ContinuousOn (fun p : α → ℝ => entropyBits p) {p | IsProbabilityVector p}

def conditionalBinaryEntropyStatement : Prop :=
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : MeasurableSpace Ω} {D : Set Ω}, G ≤ m → MeasurableSet[m] D →
    conditionalEntropyBits (m := m) μ G (fun x => @decide (x ∈ D) (Classical.propDecidable _)) =
      ∫ x, binaryEntropy (μ[D.indicator (1 : Ω → ℝ) | G] x) ∂μ

def conditionalEntropyGivenFibresStatement : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Finite α] [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → α} {B : Ω → β},
    Measurable[m] A → Measurable[m] B →
    conditionalEntropyGivenBits μ A B =
      ∑ b, (μ (B ⁻¹' {b})).toReal *
        entropyBits (fun a => (μ (B ⁻¹' {b} ∩ A ⁻¹' {a})).toReal /
          (μ (B ⁻¹' {b})).toReal)

def entropyMixtureBoundsStatement : Prop :=
  ∀ {α β : Type*} [Fintype α] [Fintype β] {w : β → ℝ} {p : β → α → ℝ},
    IsProbabilityVector w → (∀ b, IsProbabilityVector (p b)) →
    (∑ b, w b * entropyBits (p b)) ≤ entropyBits (fun a => ∑ b, w b * p b a) ∧
      entropyBits (fun a => ∑ b, w b * p b a) ≤ entropyBits w + ∑ b, w b * entropyBits (p b)

end ShiftLimits.BitRulesSpec
