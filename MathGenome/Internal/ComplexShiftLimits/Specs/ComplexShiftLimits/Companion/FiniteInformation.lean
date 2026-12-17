import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApDivergence
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApInformation

open MeasureTheory
open scoped BigOperators ENNReal

namespace ComplexShiftLimits.Companion.FiniteInformationSpec

open OrdinaryV89.ApEntropyDefsSpec

/-- The signed finite KL sum over the positive numerator coordinates. -/
noncomputable def klSum {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => 0 < p a), p a * Real.log (p a / q a)

def KLSumType := ∀ {α : Type*} [Fintype α], (α → ℝ) → (α → ℝ) → ℝ

def EntropyFormula : Prop :=
  ∀ {α : Type*} [Fintype α] {p : α → ℝ}, IsProbabilityVector p →
    entropyReal p = -∑ a, p a * Real.log (p a)

def EntropySupportBound : Prop :=
  ∀ {α : Type*} [Fintype α] {p : α → ℝ}, IsProbabilityVector p →
    entropyReal p ≤ Real.log ((Function.support p).ncard : ℝ)

/-- In the covered case the signed sum is nonnegative before conversion to ENNReal. -/
def CoveredKL : Prop :=
  ∀ {α : Type*} [Fintype α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    0 ≤ klSum p q ∧ relativeEntropy p q = ENNReal.ofReal (klSum p q) ∧
      (relativeEntropy p q).toReal = klSum p q

/-- Both finite parts represent the signed sum, with no loss from truncated subtraction. -/
def KLParts : Prop :=
  ∀ {α : Type*} [Fintype α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q → Covers p q →
    let t := fun a => p a * Real.log (p a / q a)
    let pos := ∑ a, ENNReal.ofReal (t a)
    let neg := ∑ a, ENNReal.ofReal (-t a)
    neg ≤ pos ∧ pos ≠ ⊤ ∧ neg ≠ ⊤ ∧ relativeEntropy p q = pos - neg

def UncoveredKL : Prop :=
  ∀ {α : Type*} [Fintype α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    (∃ a, 0 < p a ∧ q a = 0) → relativeEntropy p q = ⊤

def GroupingDecreasesKL : Prop := by
  classical
  exact ∀ {α β : Type*} [Fintype α] [Fintype β] (f : α → β) {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    let grouped := fun r : α → ℝ => fun b =>
      ∑ a ∈ Finset.univ.filter (fun a => f a = b), r a
    relativeEntropy (grouped p) (grouped q) ≤ relativeEntropy p q

def Pinsker : Prop := by
  classical
  exact ∀ {α : Type*} [Fintype α] {p q : α → ℝ},
    IsProbabilityVector p → IsProbabilityVector q →
    let A := Finset.univ.filter (fun a => q a < p a)
    let l1 := ∑ a, |p a - q a|
    let gap := (∑ a ∈ A, p a) - (∑ a ∈ A, q a)
    totalVariation p q = l1 / 2 ∧ totalVariation p q = gap ∧
      l1 ^ 2 / 2 = 2 * gap ^ 2 ∧
      ENNReal.ofReal (l1 ^ 2 / 2) ≤ relativeEntropy p q


/-- The information bound for the change in prediction of a real test bounded by one. -/
def PredictionDifference : Prop :=
  ∀ {α : Type*} [Fintype α] {p q : α → ℝ}, IsProbabilityVector p → IsProbabilityVector q →
    ∀ f : α → ℝ, (∀ a, |f a| ≤ 1) →
    ENNReal.ofReal (((∑ a, p a * f a) - (∑ a, q a * f a)) ^ 2) ≤ 2 * relativeEntropy p q

def ConditionalEntropyFormula : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : MeasurableSpace Ω} {C : Ω → α}, F ≤ m → Measurable[m] C →
    let _ : MeasurableSpace Ω := m
    conditionalEntropyReal μ F C =
      ∫ ω, -(∑ a, conditionalLaw μ F C ω a * Real.log (conditionalLaw μ F C ω a)) ∂μ

def ConditioningDecreases : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    let _ : MeasurableSpace Ω := m
    conditionalEntropyReal μ G C ≤ conditionalEntropyReal μ F C

def ConditionalChainRule : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω] [mα : MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : MeasurableSpace Ω}
    {C : Ω → α} {B : Ω → β}, F ≤ m → Measurable[m] C → Measurable[m] B →
    let _ : MeasurableSpace Ω := m
    conditionalEntropyReal μ F (fun ω => (C ω, B ω)) =
      conditionalEntropyReal μ F C + conditionalEntropyReal μ (F ⊔ mα.comap C) B

def ConditionalSubadditivity : Prop :=
  ∀ {Ω α β : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Fintype β]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : MeasurableSpace Ω}
    {C : Ω → α} {B : Ω → β}, F ≤ m → Measurable[m] C → Measurable[m] B →
    let _ : MeasurableSpace Ω := m
    conditionalEntropyReal μ F (fun ω => (C ω, B ω)) ≤
      conditionalEntropyReal μ F C + conditionalEntropyReal μ F B

def PosteriorTower : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    let _ : MeasurableSpace Ω := m
    ∀ a : α, μ[(fun ω => conditionalLaw μ G C ω a) | F] =ᵐ[μ]
      (fun ω => conditionalLaw μ F C ω a)

def ExpectedDivergence : Prop :=
  ∀ {Ω α : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F G : MeasurableSpace Ω} {C : Ω → α}, F ≤ G → G ≤ m → Measurable[m] C →
    let _ : MeasurableSpace Ω := m
    let p := conditionalLaw μ G C
    let q := conditionalLaw μ F C
    let d := conditionalEntropyReal μ F C - conditionalEntropyReal μ G C
    (∀ᵐ ω ∂μ, Covers (p ω) (q ω)) ∧
      (∫⁻ ω, relativeEntropy (p ω) (q ω) ∂μ) = ENNReal.ofReal d ∧
      Integrable (fun ω => klSum (p ω) (q ω)) μ ∧
      (∫ ω, klSum (p ω) (q ω) ∂μ) = d

end ComplexShiftLimits.Companion.FiniteInformationSpec
