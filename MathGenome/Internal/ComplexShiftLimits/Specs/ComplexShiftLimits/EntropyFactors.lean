import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Entropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.CodingError
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ShiftEntropy

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.EntropyFactorsSpec

open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (letterEntropyBits symbolCoding pathCoding shiftEntropy binaryEntropy)
open ShiftLimits.PastRateSpec (pastField window)
open ShiftLimits.CodingErrorSpec (disagreementProbability)

def entropyRateTendstoStatement : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ →
    Tendsto (fun n : ℕ => letterEntropyBits (μ : Measure (Path A)) (word n) / (n : ℝ))
      atTop (𝓝 (EntropySpec.entropyRate μ))

def entropyRateEqPastStatement : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ →
    EntropySpec.entropyRate μ =
      EntropySpec.conditionalEntropyBits (μ : Measure (Path A)) pastField (fun x => x 0)

/-- A finite path observation is approximated by a decoder of one finite symbol
quantization on a window centered at zero. -/
def finiteWindowCodingApproximationStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E) {b : ℕ} [NeZero b]
    (P : Path E → Fin b), Measurable P → ∀ {ε : ℝ≥0∞}, 0 < ε →
    ∃ (a : ℕ) (c : ℕ+) (Q : E → Fin (c : ℕ)) (D : (Fin (2 * a + 1) → Fin (c : ℕ)) → Fin b),
      Measurable Q ∧
      (μ : Measure (Path E)) {x | D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding Q x)) ≠ P x} < ε

/-- In a stationary law the error probability at time zero is the per-site
error throughout the output block. The input block starts at site `-a`. -/
def windowCodingEntropyBoundStatement : Prop :=
  ∀ {E A B : Type*} [MeasurableSpace E]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (μ : ProcessLaw E), Stationary μ →
    ∀ (P : Path E → B) (Q : E → A), Measurable P → Measurable Q →
    ∀ (a n : ℕ) (D : (Fin (2 * a + 1) → A) → B),
      let R x := D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding Q x))
      let u := disagreementProbability (μ : Measure (Path E)) P R
      letterEntropyBits (μ : Measure (Path E)) (word n ∘ pathCoding P) ≤
        letterEntropyBits (μ : Measure (Path E))
          (window (-(a : ℤ)) (n + 2 * a) ∘ symbolCoding Q) +
          n * (binaryEntropy u + u * Real.logb 2 (Nat.card B))

def shiftEntropyEqProcessEntropyStatement : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E), Stationary μ →
    shiftEntropy μ = EntropySpec.processEntropy μ

def processEntropyFactorLeStatement : Prop :=
  ∀ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw E), Stationary μ → ∀ f : Path E → Path F, Measurable f →
    (∀ᵐ x ∂(μ : Measure (Path E)), f (shift x) = shift (f x)) →
    EntropySpec.processEntropy (μ.map f) ≤ EntropySpec.processEntropy μ

def processEntropyJoiningZeroStatement : Prop :=
  ∀ {ι : Type*} {E : ι → Type*} [∀ a, MeasurableSpace (E a)]
    (μ : JointLaw E), Stationary μ →
    (∀ a, EntropySpec.processEntropy (processMarginal a μ) = 0) →
    EntropySpec.processEntropy μ = 0

def processEntropyPairZeroStatement : Prop :=
  ∀ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : ProcessLaw (E × F)), Stationary μ →
    EntropySpec.processEntropy (firstProcessMarginal μ) = 0 →
    EntropySpec.processEntropy (secondProcessMarginal μ) = 0 →
    EntropySpec.processEntropy μ = 0

end ComplexShiftLimits.EntropyFactorsSpec
