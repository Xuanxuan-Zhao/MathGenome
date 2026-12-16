import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.PastRate

open MeasureTheory
open scoped ENNReal BigOperators

namespace ShiftLimits.ShiftEntropySpec

open ProcessSpec EntropySpec

/-- Finite tests of one symbol generate the measure entropy of the shift. -/
def shiftEntropyEqProcessEntropyStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E), Stationary μ →
    shiftEntropy μ = processEntropy μ

/-- On a finite alphabet the shift entropy is the finite-alphabet rate in bits. -/
def shiftEntropyFiniteStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Finite E]
    (μ : ProcessLaw E), Stationary μ → shiftEntropy μ = ENNReal.ofReal (entropyRate μ)

/-- Pulling back finite observations along an almost surely equivariant factor. -/
def processEntropyFactorLeStatement : Prop :=
  ∀ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw E), Stationary μ → ∀ f : Path E → Path F, Measurable f →
    (∀ᵐ x ∂(μ : Measure (Path E)), f (shift x) = shift (f x)) →
    processEntropy (μ.map f) ≤ processEntropy μ

/-- A common positive period almost surely suffices for zero entropy. -/
def processEntropyPeriodicStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E), Stationary μ →
    ∀ p : ℕ+, (∀ᵐ x ∂(μ : Measure (Path E)), Function.Periodic x ((p : ℕ) : ℤ)) →
    processEntropy μ = 0

/-- Subadditivity over a finite stationary joining, with no independence assumption. -/
def processEntropyJoiningLeStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [Fintype ι] [∀ a, MeasurableSpace (E a)]
    (μ : JointLaw E), Stationary μ →
    processEntropy μ ≤ ∑ a, processEntropy (processMarginal a μ)

/-- Zero entropy is preserved by stationary joinings, including countable ones.
Every finite approximation uses only finitely many components. -/
def processEntropyJoiningZeroStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [∀ a, MeasurableSpace (E a)]
    (μ : JointLaw E), Stationary μ →
    (∀ a, processEntropy (processMarginal a μ) = 0) → processEntropy μ = 0

/-- Arbitrarily small mesh and null-boundary cells suffice to test zero entropy. -/
def processEntropyFinePartitionsZeroStatement : Prop :=
  ∀ {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (μ : ProcessLaw K), Stationary μ →
    (∀ δ : ℝ, 0 < δ → ∃ (n : ℕ) (q : K → Fin n), Measurable q ∧
      (∀ i, (marginal 0 μ : Measure K) (frontier (q ⁻¹' {i})) = 0) ∧
      (∀ x y, q x = q y → dist x y < δ) ∧
      entropyRate (μ.map (symbolCoding q)) = 0) →
    processEntropy μ = 0

end ShiftLimits.ShiftEntropySpec
