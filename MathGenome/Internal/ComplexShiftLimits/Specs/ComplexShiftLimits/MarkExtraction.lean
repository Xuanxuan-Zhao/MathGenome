import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.DivisorVariance
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeSimplex

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology
open ShiftLimits.BinIntensitySpec (WeakLimit largePrimes)
open ShiftLimits.ValuationCostSpec (average)
open ShiftLimits.RotationTailData (divides)

namespace ComplexShiftLimits.MarkExtractionSpec

open NoiseDataSpec

noncomputable section

abbrev Rectangle := Set.Icc (0 : ℝ) 1 × Angle

def includePositive (z : MarkedPart) : Rectangle :=
  (⟨z.1, z.1.property.1.le, z.1.property.2⟩, z.2)

def atZero (θ : Angle) : Rectangle := (⟨0, le_rfl, zero_le_one⟩, θ)

def squaredAngleMeasure (μ : Measure MarkedPart) : Measure Rectangle :=
  (μ.withDensity (fun z => ENNReal.ofReal ((z.2 : ℝ) ^ 2))).map includePositive

def lowerAngleMeasure (ν : Measure Rectangle) (δ : ℝ) : Measure Angle :=
  (ν.restrict {z | (z.1 : ℝ) ≤ δ}).map Prod.snd

def ambientStrip (μ : Measure MarkedPart) (ε : ℝ) : Measure (ℝ × Angle) :=
  (μ.restrict (markStrip ε)).map (fun z => ((z.1 : ℝ), z.2))

def HasMarkLimits (μj : ℕ → Measure MarkedPart) (μ : Measure MarkedPart)
    (B : JumpMeasure) (γ : Circle) (δ : ℕ → ℝ) : Prop :=
  IsNoiseIntensity μ ∧
  (∀ ε > 0, WeakLimit (fun j => ambientStrip (μj j) ε) (ambientStrip μ ε)) ∧
  WeakLimit (fun j => squaredAngleMeasure (μj j))
    (squaredAngleMeasure μ + (B : Measure Angle).map atZero) ∧
  Tendsto (fun j => noiseRotation (μj j)) atTop (𝓝 γ) ∧
  (∀ j, 0 < δ j) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
  WeakLimit (fun j => lowerAngleMeasure (squaredAngleMeasure (μj j)) (δ j))
    (B : Measure Angle)

def primeBand (N : ℕ) (δ ε : ℝ) : Finset ℕ :=
  (largePrimes δ N).filter (fun p => primePartSize N p ≤ ε)

def primeMiddleMoment (N : ShiftSpec.Positive) (g : ShiftSpec.Phase)
    (δ ε : ℝ) : ℝ :=
  average (N : ℕ) (fun n => (∑ p ∈ primeBand N δ ε,
    (principalAngle (g p) : ℝ) * (divides p n - 1 / (p : ℝ))) ^ 2)

def stepMiddleMoment (K : NoiseSpec.PartSize → Circle) (δ ε : ℝ) : ℝ :=
  ∫ a, ((∑ᶠ i : ℕ,
      if δ < a i ∧ a i ≤ ε then (principalAngle (NoiseSpec.extendMark K (a i)) : ℝ)
      else 0) -
      angleCentre ((stepMarkMeasure K).restrict (markStrip δ \ markStrip ε))) ^ 2
    ∂(NoiseSpec.poissonDirichletOne : Measure ShiftLimits.ListsSpec.LengthSequence)

def HasMiddleBound (V : ℕ → ℝ → ℝ) (μ : Measure MarkedPart) : Prop :=
  ∃ C : ℝ≥0, ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
    limsup (fun j => ENNReal.ofReal (V j ε)) atTop ≤
      (C : ℝ≥0∞) * angleEnergy (μ.restrict (markStrip ε)ᶜ)

def repeatedAngleCost (N : ShiftSpec.Positive) (g : ShiftSpec.Phase) : ℝ :=
  average (N : ℕ) (fun n =>
    |∑ p ∈ (Finset.range ((N : ℕ) + 1)).filter Nat.Prime,
      (principalAngle (g p) : ℝ) * ((n.factorization p : ℝ) - divides p n)|)

def repeatedAngleCostLimitStatement : Prop :=
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase),
    (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) →
    Tendsto (fun j => repeatedAngleCost (N j) (g j)) atTop (𝓝 0)

def primeMarkExtractionStatement : Prop :=
  ∀ (N : ℕ → ShiftSpec.Positive) (g : ℕ → ShiftSpec.Phase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    (∀ j, ShiftSpec.IsCompletelyMultiplicative (fun n => g j n)) →
    (∀ p : ℕ, p.Prime → Tendsto (fun j => g j p) atTop (𝓝 1)) →
    (∃ C : ℝ, ∀ j, ShiftSpec.delta (N j) (g j) 1 ≤ C) →
    ∃ (φ : ℕ → ℕ) (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle)
      (δ : ℕ → ℝ), StrictMono φ ∧
      HasMarkLimits (fun j => primeMarkMeasure (N (φ j)) (g (φ j))) μ B γ δ ∧
      HasMiddleBound (fun j ε => primeMiddleMoment (N (φ j)) (g (φ j)) (δ j) ε) μ

def stepMarkExtractionStatement : Prop :=
  ∀ (K : ℕ → NoiseSpec.PartSize → Circle),
    (∀ j, NoiseSpec.IsIntervalStepMark (K j)) →
    (∃ C : ℝ≥0, ∀ j, stepEnergy (K j) ≤ (C : ℝ≥0∞)) →
    ∃ (φ : ℕ → ℕ) (μ : Measure MarkedPart) (B : JumpMeasure) (γ : Circle)
      (δ : ℕ → ℝ), StrictMono φ ∧
      HasMarkLimits (fun j => stepMarkMeasure (K (φ j))) μ B γ δ ∧
      HasMiddleBound (fun j ε => stepMiddleMoment (K (φ j)) (δ j) ε) μ

end

end ComplexShiftLimits.MarkExtractionSpec
