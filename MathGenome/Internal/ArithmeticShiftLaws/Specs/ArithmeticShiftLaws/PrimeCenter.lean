import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.CentredLocal

open Filter MeasureTheory
open scoped BigOperators Topology
set_option synthInstance.maxSize 512

namespace ArithmeticShiftLaws.PrimeCenterSpec

open CoreSpec (CompletePhase signedExtension uniformPrefix)
open ResidueSpecs (profiniteIntValue translateValue)
open ResidueLimitsSpec (residueCharacter)
open ComplexShiftLimits.ResidueSpec
  (SquareSummablePrimeWeights principalAngle centreRotation centredSeries)

noncomputable section

/-- The fixed phase's additive argument, centred at the sampling cutoff. -/
abbrev centredInteger := ComplexShiftLimits.CentredLocalSpec.integerCentred

/-- The corresponding Haar series, with its Borel version at every signed site. -/
abbrev centredResidue := ComplexShiftLimits.CentredLocalSpec.centredSeriesPath

/-- Multiply the phase by the character completed at all primes of its modulus
and divide by the deterministic rotation at the sampling cutoff. -/
def integerFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : CompletePhase) (N : ℕ) (m : ℤ) : Circle :=
  signedExtension 1 (fun n => CharacterPhaseSpec.characterStar χ n * w n / centreRotation w N) m

def residueFactor {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : CompletePhase) (z : profiniteIntValue) (h : ℤ) : Circle :=
  residueCharacter χ (translateValue h z) * Circle.exp (centredResidue (principalAngle w) z h)

abbrev integerFactorType := type_of% @integerFactor
abbrev residueFactorType := type_of% @residueFactor

def angleStatement : Prop := ComplexShiftLimits.ResidueSpec.principalAngleSpecStatement

def independentValuationsStatement : Prop :=
  ComplexShiftLimits.ResidueBasicsSpec.valuationsIndependentStatement

def blockVarianceStatement : Prop :=
  ComplexShiftLimits.LocalSeriesSpec.centredBlockVarianceStatement

def seriesL2Statement : Prop :=
  ComplexShiftLimits.LocalSeriesSpec.centredSeriesL2Statement

def seriesTailStatement : Prop :=
  ComplexShiftLimits.LocalSeriesSpec.centredSeriesTailStatement

def adjoinCentredStatement : Prop :=
  ComplexShiftLimits.CentredLocalSpec.adjoinCentredStatement

/-- Both observations are adjoined to the same limit, using one common draw
and retaining the residue and every coordinate of the original mark. -/
def adjoinFactorStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    (N : ℕ → ℕ+) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × profiniteIntValue))
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (w : CompletePhase),
    SquareSummablePrimeWeights (principalAngle w) →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map
      (fun n : ℕ => (x j n, (n : profiniteIntValue)))) atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map (fun n : ℕ =>
      ((x j n, (n : profiniteIntValue)), fun h : ℤ =>
        (centredInteger (principalAngle w) (N j) ((n : ℤ) + h),
          integerFactor χ w (N j) ((n : ℤ) + h)))))
      atTop (𝓝 (μ.map fun y => (y, fun h : ℤ =>
        (centredResidue (principalAngle w) y.2 h, residueFactor χ w y.2 h))))

/-- Simultaneous reconstruction for any finite or countable family, with
possibly different fixed characters and phases. -/
def adjoinCountableStatement : Prop :=
  ∀ {A : Type} [TopologicalSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]
    {ι : Type} [Countable ι]
    (N : ℕ → ℕ+) (x : ℕ → ℕ → A) (μ : ProbabilityMeasure (A × profiniteIntValue))
    (q : ι → ℕ+) (χ : ∀ i, DirichletCharacter ℂ (q i).val) (w : ι → CompletePhase),
    (∀ i, SquareSummablePrimeWeights (principalAngle (w i))) →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map
      (fun n : ℕ => (x j n, (n : profiniteIntValue)))) atTop (𝓝 μ) →
    Tendsto (fun j => (uniformPrefix (N j) (N j).pos).map (fun n : ℕ =>
      ((x j n, (n : profiniteIntValue)), fun (i : ι) (h : ℤ) =>
        (centredInteger (principalAngle (w i)) (N j) ((n : ℤ) + h),
          integerFactor (χ i) (w i) (N j) ((n : ℤ) + h)))))
      atTop (𝓝 (μ.map fun y => (y, fun (i : ι) (h : ℤ) =>
        (centredResidue (principalAngle (w i)) y.2 h, residueFactor (χ i) (w i) y.2 h))))

end

end ArithmeticShiftLaws.PrimeCenterSpec
