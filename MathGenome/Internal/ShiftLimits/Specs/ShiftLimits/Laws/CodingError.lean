import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.PastRate

open MeasureTheory
open scoped BigOperators

namespace ShiftLimits.CodingErrorSpec

open ProcessSpec EntropySpec

noncomputable section
universe u v
set_option linter.checkUnivs false

/-- The probability of a disagreement of two observations under their common law. -/
def disagreementProbability {Ω A : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → A) : ℝ :=
  (μ {x | X x ≠ Y x}).toReal

abbrev disagreementProbabilityType := type_of% @disagreementProbability

/-- The expected fraction of positions at which two coupled words disagree. -/
def meanWordError {Ω A : Type*} [inst : MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X Y : Ω → Fin n → A) : ℝ :=
  (∑ i : Fin n, disagreementProbability μ (fun x => X x i) (fun x => Y x i)) / n

abbrev meanWordErrorType := type_of% @meanWordError

/-- Word correction and entropy comparison under a common conditioning field.
A finite label gives the special case of its pulled-back σ-field. -/
def WordBound {A : Type u} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (cost : ℝ → ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {n : ℕ} {X Y : Ω → Fin n → A}, Measurable X → Measurable Y →
    (∀ {G : MeasurableSpace Ω}, G ≤ m →
      conditionalEntropyBits (m := m) μ (G ⊔ MeasurableSpace.comap Y inferInstance) X ≤
          n * cost (meanWordError (inst := m) μ X Y) ∧
      |conditionalEntropyBits (m := m) μ G X - conditionalEntropyBits (m := m) μ G Y| ≤
          n * cost (meanWordError (inst := m) μ X Y)) ∧
    |letterEntropyBits μ X - letterEntropyBits μ Y| ≤ n * cost (meanWordError (inst := m) μ X Y)

def wordCodingErrorStatement : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A],
    WordBound.{u,v} (A := A) (fun δ => binaryEntropy δ + δ * (Real.log (Nat.card A) / Real.log 2))

def binaryWordCodingErrorStatement : Prop :=
  WordBound.{0,v} (A := Bool) binaryEntropy

/-- Rate comparison for the two marginals of a stationary joining. -/
def RateBound {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (cost : ℝ → ℝ) : Prop :=
  ∀ (μ : ProcessLaw (A × A)), Stationary μ →
    |entropyRate (firstProcessMarginal μ) - entropyRate (secondProcessMarginal μ)| ≤
      cost (disagreementProbability (μ : Measure (Path (A × A)))
        (fun x => (x 0).1) (fun x => (x 0).2))

def rateCodingErrorStatement : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A],
    RateBound (A := A) (fun δ => binaryEntropy δ + δ * (Real.log (Nat.card A) / Real.log 2))

def binaryRateCodingErrorStatement : Prop :=
  RateBound (A := Bool) binaryEntropy

/-- Average the entropy cost over an arbitrary probability space of tests. -/
def averageCodingCostStatement : Prop :=
  ∀ {T : Type*} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν]
    {d : T → ℝ}, AEMeasurable d ν → (∀ᵐ t ∂ν, d t ∈ Set.Icc 0 1) → ∀ c : ℝ,
    (∫ t, (binaryEntropy (d t) + d t * c) ∂ν) ≤
      binaryEntropy (∫ t, d t ∂ν) + (∫ t, d t ∂ν) * c

def codingCostMonotoneStatement : Prop :=
  ∀ {c : ℝ}, 0 ≤ c →
    MonotoneOn (fun δ => binaryEntropy δ + δ * c) (Set.Icc 0 (1 / 2 : ℝ))

end

end ShiftLimits.CodingErrorSpec
