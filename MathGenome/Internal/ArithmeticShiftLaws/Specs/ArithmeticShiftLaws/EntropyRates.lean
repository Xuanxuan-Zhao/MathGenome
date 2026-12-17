import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.EntropyFactors

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.EntropyRatesSpecs

open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec ShiftLimits.PastRateSpec

/-- Entropy per site of the block on sites `1, …, n`. -/
def BlockRateLimit : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ →
    Tendsto (fun n : ℕ => letterEntropyBits (μ : Measure (Path A)) (window 1 n) / (n : ℝ))
      atTop (𝓝 (entropyRate μ))
abbrev RateEqPast.{u} := ComplexShiftLimits.EntropyFactorsSpec.entropyRateEqPastStatement.{u}

/-- The conditional entropies of site zero given sites `-n, …, -1`
decrease to the entropy rate. -/
def FinitePastLimit : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ →
    let c (n : ℕ) := conditionalEntropyBits (μ : Measure (Path A))
      (MeasurableSpace.comap (window (-(n : ℤ)) n) inferInstance) (fun x => x 0)
    Antitone c ∧ Tendsto c atTop (𝓝 (entropyRate μ))

/-- The conditional entropy given the entire past agrees with its value
on the probability completion with the past field saturated by null events. -/
def RateEqCompletedPast : Prop :=
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ →
    let M : Measure (NullMeasurableSpace (Path A) (μ : Measure (Path A))) :=
      (ComplexShiftLimits.EntropySpec.completedLaw μ : Measure _)
    entropyRate μ = @conditionalEntropyBits (NullMeasurableSpace (Path A) (μ : Measure (Path A)))
      A inferInstance inferInstance M
      (@ComplexShiftLimits.EntropySpec.completedField (Path A) MeasurableSpace.pi (μ : Measure (Path A))
        (@pastField A inferInstance))
      (fun x => x 0)

/-- Finite alphabet partitions are refining and generate the one-site σ-field. -/
def IsRefiningGenerator {E : Type*} [m : MeasurableSpace E]
    {b : ℕ → ℕ+} (Q : (n : ℕ) → E → Fin (b n : ℕ)) : Prop :=
  let F (n : ℕ) := MeasurableSpace.comap (Q n) inferInstance
  Monotone F ∧ (⨆ n, F n) = m

def RefiningQuantizationRate : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E), Stationary μ →
    ∀ {b : ℕ → ℕ+} (Q : (n : ℕ) → E → Fin (b n : ℕ)), IsRefiningGenerator Q →
      processEntropy μ = ⨆ n, ENNReal.ofReal (entropyRate (μ.map (symbolCoding (Q n))))

/-- Every finite path test on the completed law can be approximated by a
finite window of one finite measurable quantization. -/
def FiniteWindowApproximation : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E) {d : ℕ} [NeZero d]
    (P : Path E → Fin d), NullMeasurable P (μ : Measure (Path E)) →
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (a : ℕ) (b : ℕ+) (Q : E → Fin (b : ℕ)) (D : (Fin (2 * a + 1) → Fin (b : ℕ)) → Fin d),
        Measurable Q ∧
        (μ : Measure (Path E)) {x | D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding Q x)) ≠ P x} < ε

/-- Approximation in probability can use the prescribed refining partitions,
even for finite tests on the completion of path space. -/
def RefiningWindowApproximation : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (μ : ProcessLaw E)
    {b : ℕ → ℕ+} (Q : (n : ℕ) → E → Fin (b n : ℕ)), IsRefiningGenerator Q →
    ∀ {d : ℕ} [NeZero d] (P : Path E → Fin d), NullMeasurable P (μ : Measure (Path E)) →
    ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ (n a : ℕ) (D : (Fin (2 * a + 1) → Fin (b n : ℕ)) → Fin d),
        (μ : Measure (Path E))
          {x | D (window (-(a : ℤ)) (2 * a + 1) (symbolCoding (Q n) x)) ≠ P x} < ε

/-- The error flag and a correction symbol determine the true symbol from
the predicted one. Their joint entropy is bounded by the binary entropy
of the error probability plus the cost of the symbol on the error event. -/
def SingleDisagreementBound : Prop :=
  ∀ {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X Y : Ω → A}, Measurable X → Measurable Y →
    ∀ a₀ : A,
      let e (x : Ω) : Bool := @decide (X x ≠ Y x) (Classical.propDecidable _)
      let C (x : Ω) := (e x, if e x then X x else a₀)
      let η := ShiftLimits.CodingErrorSpec.disagreementProbability μ X Y
      (∀ x, (if (C x).1 then (C x).2 else Y x) = X x) ∧
        letterEntropyBits μ C ≤ binaryEntropy η + η * Real.logb 2 (Nat.card A)

/-- Correction cost for coupled blocks, per site at their mean
disagreement probability. -/
def DisagreementBound.{u, v} : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A],
    ShiftLimits.CodingErrorSpec.WordBound.{u, v} (A := A)
      (fun η => binaryEntropy η + η * Real.logb 2 (Nat.card A))

abbrev WindowEntropyBound.{u, v, w} := ComplexShiftLimits.EntropyFactorsSpec.windowCodingEntropyBoundStatement.{u, v, w}

abbrev FactorRateLe.{u, v} := ComplexShiftLimits.EntropyFactorsSpec.processEntropyFactorLeStatement.{u, v}

/-- A path factor measurable on the completed law has the same entropy bound.
The pushforward of the completed law is an ordinary Borel path law. -/
def CompletedFactorRateLe : Prop :=
  ∀ {E F : Type*} [MeasurableSpace E] [MeasurableSpace F] [StandardBorelSpace F]
    (μ : ProcessLaw E), Stationary μ → ∀ f : Path E → Path F,
      NullMeasurable f (μ : Measure (Path E)) →
      (∀ᵐ x ∂(μ : Measure (Path E)), f (shift x) = shift (f x)) →
      processEntropy ((ComplexShiftLimits.EntropySpec.completedLaw μ).map f) ≤ processEntropy μ

abbrev JoiningRateZero.{u, v} := ComplexShiftLimits.EntropyFactorsSpec.processEntropyJoiningZeroStatement.{u, v}
abbrev PeriodicRateZero.{u} := ShiftLimits.ShiftEntropySpec.processEntropyPeriodicStatement.{u}

def ConstantRateZero : Prop :=
  ∀ {E : Type*} [MeasurableSpace E] (ν : ProbabilityMeasure E),
    processEntropy (ν.map (fun z : E => fun _ : ℤ => z)) = 0

/-- The path obtained from one Haar profinite integer by translating by each
integer has a stationary law of zero entropy. -/
def ResidueRateZero : Prop :=
  let ν : ProbabilityMeasure ResidueSpecs.profiniteIntValue :=
    ⟨ResidueSpecs.haarValue, inferInstance⟩
  let μ := ν.map (fun z : ResidueSpecs.profiniteIntValue => fun h : ℤ => ResidueSpecs.translateValue h z)
  Stationary μ ∧ processEntropy μ = 0

end ArithmeticShiftLaws.EntropyRatesSpecs
