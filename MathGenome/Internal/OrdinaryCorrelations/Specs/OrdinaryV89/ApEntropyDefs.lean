import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.ConditionalLExpectation
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Info

open MeasureTheory
open scoped ENNReal BigOperators

set_option linter.checkUnivs false

namespace OrdinaryV89.ApEntropyDefsSpec

variable {α Ω : Type*}

/-- A discrete probability vector, with normalization in the extended nonnegative reals. -/
def IsProbabilityVector (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ (∑' a, ENNReal.ofReal (p a)) = 1

/-- The masses of a discrete letter. -/
noncomputable def letterLaw [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → α) (a : α) : ℝ :=
  (μ (A ⁻¹' {a})).toReal

/-- Versions of the conditional masses of the singleton events given the sub-σ-field `G`. -/
noncomputable def conditionalLaw [m : MeasurableSpace Ω] (μ : Measure Ω)
    (G : MeasurableSpace Ω) (A : Ω → α) (ω : Ω) (a : α) : ℝ := by
  classical
  exact (μ⁻[Set.indicator (A ⁻¹' {a}) (fun _ => (1 : ℝ≥0∞))|G] ω).toReal

/-- Shannon entropy in nats, including infinite entropy. -/
noncomputable def entropy (p : α → ℝ) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (Real.negMulLog (p a))

/-- The real value of Shannon entropy when it is finite. -/
noncomputable def entropyReal (p : α → ℝ) : ℝ :=
  (entropy p).toReal

noncomputable def letterEntropy [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → α) : ℝ≥0∞ :=
  entropy (letterLaw μ A)

noncomputable def letterEntropyReal [MeasurableSpace Ω] (μ : Measure Ω) (A : Ω → α) : ℝ :=
  (letterEntropy μ A).toReal

/-- Expected entropy of the conditional law given an arbitrary sub-σ-field. -/
noncomputable def conditionalEntropy [m : MeasurableSpace Ω] (μ : Measure Ω)
    (G : MeasurableSpace Ω) (A : Ω → α) : ℝ≥0∞ :=
  ∫⁻ ω, entropy (@conditionalLaw α Ω m μ G A ω) ∂μ

noncomputable def conditionalEntropyReal [m : MeasurableSpace Ω] (μ : Measure Ω)
    (G : MeasurableSpace Ω) (A : Ω → α) : ℝ :=
  (@conditionalEntropy α Ω m μ G A).toReal

def Covers (p q : α → ℝ) : Prop :=
  ∀ a, 0 < p a → 0 < q a

/-- The real summand on covered support. A zero numerator contributes zero. -/
noncomputable def relativeEntropyTerm (p q : ℝ) : ℝ :=
  p * Real.log (p / q)

/-- Relative entropy in nats. For probability laws the sum of negative parts is finite. -/
noncomputable def relativeEntropy (p q : α → ℝ) : ℝ≥0∞ := by
  classical
  exact if Covers p q then
    (∑' a, ENNReal.ofReal (relativeEntropyTerm (p a) (q a))) -
      (∑' a, ENNReal.ofReal (-relativeEntropyTerm (p a) (q a)))
    else ⊤

/-- Total variation between two discrete probability vectors. -/
noncomputable def totalVariation (p q : α → ℝ) : ℝ :=
  (∑' a, |p a - q a|) / 2

def IsProbabilityVectorType := ∀ {α : Type*}, (α → ℝ) → Prop
def letterLawType :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω], Measure Ω → (Ω → α) → α → ℝ
def conditionalLawType :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω],
    Measure Ω → MeasurableSpace Ω → (Ω → α) → Ω → α → ℝ
def entropyType := ∀ {α : Type*}, (α → ℝ) → ℝ≥0∞
def entropyRealType := ∀ {α : Type*}, (α → ℝ) → ℝ
def letterEntropyType :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω], Measure Ω → (Ω → α) → ℝ≥0∞
def letterEntropyRealType :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω], Measure Ω → (Ω → α) → ℝ
def conditionalEntropyType :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω], Measure Ω → MeasurableSpace Ω → (Ω → α) → ℝ≥0∞
def conditionalEntropyRealType :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω], Measure Ω → MeasurableSpace Ω → (Ω → α) → ℝ
def CoversType := ∀ {α : Type*}, (α → ℝ) → (α → ℝ) → Prop
def relativeEntropyTermType := ℝ → ℝ → ℝ
def relativeEntropyType := ∀ {α : Type*}, (α → ℝ) → (α → ℝ) → ℝ≥0∞
def totalVariationType := ∀ {α : Type*}, (α → ℝ) → (α → ℝ) → ℝ

def letterLaw_isProbabilityVectorStatement : Prop :=
  ∀ {α Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (μ : Measure Ω) [IsProbabilityMeasure μ] {A : Ω → α},
    Measurable A → IsProbabilityVector (letterLaw μ A)

def conditionalLaw_ae_isProbabilityVectorStatement : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω}
    {A : Ω → α}, G ≤ m → Measurable[m] A →
      ∀ᵐ ω ∂μ, IsProbabilityVector (@conditionalLaw α Ω m μ G A ω)

def conditionalLaw_measurableStatement : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) (G : MeasurableSpace Ω)
    (A : Ω → α) (a : α), Measurable[G] (fun ω => @conditionalLaw α Ω m μ G A ω a)

def conditionalLaw_setLIntegralStatement : Prop :=
  ∀ {α Ω : Type*} [m : MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G : MeasurableSpace Ω} {A : Ω → α},
    G ≤ m → Measurable[m] A → ∀ (a : α) {s : Set Ω}, MeasurableSet[G] s →
      (∫⁻ ω in s, ENNReal.ofReal (@conditionalLaw α Ω m μ G A ω a) ∂μ) = μ (s ∩ A ⁻¹' {a})

def entropyReal_eq_finiteStatement : Prop :=
  ∀ {α : Type} [Fintype α] {p : α → ℝ}, IsProbabilityVector p →
    entropyReal p = LocalUniformity.InfoSpec.entropy p

def relativeEntropy_eq_finiteStatement : Prop :=
  ∀ {α : Type} [Fintype α] (p q : α → ℝ),
    relativeEntropy p q = LocalUniformity.InfoSpec.relativeEntropy p q

def conditionalEntropy_ne_top_of_finiteStatement : Prop :=
  ∀ {α Ω : Type*} [Fintype α] [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G : MeasurableSpace Ω) (A : Ω → α),
    @conditionalEntropy α Ω m μ G A ≠ ⊤

end OrdinaryV89.ApEntropyDefsSpec
