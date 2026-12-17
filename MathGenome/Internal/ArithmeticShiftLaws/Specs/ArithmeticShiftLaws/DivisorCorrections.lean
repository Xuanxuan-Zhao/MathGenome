import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueQuotient

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ArithmeticShiftLaws.DivisorCorrectionsSpec

open ResidueSpecs ScaleReadingsSpec

noncomputable section
open Classical

def excess (k : ℕ) : ℝ := ((k - 1 : ℕ) : ℝ)

def logExcess (k : ℕ) : ℝ :=
  if 2 ≤ k then Real.log (((k : ℝ) + 1) / 2) / Real.log 2 else 0

def primeCorrection (z : profiniteIntValue) : ℝ :=
  ∑' p : Nat.Primes, excess (valuationValue p z)

def logDivisorCorrection (z : profiniteIntValue) : ℝ :=
  ∑' p : Nat.Primes, logExcess (valuationValue p z)

def divisorTerm (d : ℕ+) (z : profiniteIntValue) : ℝ≥0∞ :=
  if dividesValue d.val z then (d.val : ℝ≥0∞)⁻¹ else 0

def divisorRatioTail (y : ℕ) (z : profiniteIntValue) : ℝ≥0∞ :=
  ∑' d : ℕ+, if y < d.val then divisorTerm d z else 0

def divisorRatio (z : profiniteIntValue) : ℝ :=
  (∑' d : ℕ+, divisorTerm d z).toReal

def inverseSquareTail (y : ℕ) : ℝ≥0∞ :=
  ∑' d : ℕ+, if y < d.val then ((d.val : ℝ≥0∞)⁻¹)^2 else 0

def largeSquares (y : ℕ) : Set profiniteIntValue :=
  {z | ∃ p : Nat.Primes, y < p.val ∧ dividesValue (p.val ^ 2) z}

/-- Ignore the initial nonpositive arguments when estimating along an affine form. -/
def positiveAffineSample (s : ℚ) (N : ℕ+) : Measure profiniteIntValue :=
  Measure.map (fun n : ℕ => diagonalValue (primitiveArgument s n))
    ((CoreSpec.uniformPrefix N.val N.pos : Measure ℕ).restrict
      {n | 0 < primitiveArgument s n})

def residueCorrections (z : profiniteIntValue) : ℝ × ℝ × ℝ :=
  (primeCorrection z, logDivisorCorrection z, divisorRatio z)

def integerCorrections (n : ℕ) : ℝ × ℝ × ℝ :=
  ((CountingFunctionsSpec.bigOmega n : ℝ) - CountingFunctionsSpec.omega n,
    Real.log (CountRowsSpec.divisorCount n : ℝ) / Real.log 2 - CountingFunctionsSpec.omega n,
    (CountRowsSpec.divisorSum n : ℝ) / n)

def affineCorrections (default : ℚ → ℝ × ℝ × ℝ) (s : ℚ) (n : ℕ) : ℝ × ℝ × ℝ :=
  CoreSpec.signedExtension (default s) integerCorrections (primitiveArgument s n)

abbrev primeCorrectionType := type_of% @primeCorrection
abbrev logDivisorCorrectionType := type_of% @logDivisorCorrection
abbrev divisorRatioType := type_of% @divisorRatio
abbrev divisorRatioTailType := type_of% @divisorRatioTail
abbrev residueCorrectionsType := type_of% @residueCorrections
abbrev integerCorrectionsType := type_of% @integerCorrections
abbrev affineCorrectionsType := type_of% @affineCorrections

def integerIdentitiesStatement : Prop :=
  ∀ n : ℕ, 0 < n → integerCorrections n = residueCorrections (diagonalValue n)

def seriesConverge (z : profiniteIntValue) : Prop :=
  (∀ p : Nat.Primes, z p ≠ 0) ∧
    (Function.support (fun p => excess (valuationValue p z))).Finite ∧
    (Function.support (fun p => logExcess (valuationValue p z))).Finite ∧
    (∑' d : ℕ+, divisorTerm d z) ≠ ∞

def haarSeriesStatement : Prop :=
  (∀ᵐ z ∂haarValue, seriesConverge z) ∧
    Integrable divisorRatio haarValue ∧
    (∫ z, divisorRatio z ∂haarValue) = ∑' d : ℕ+, ((d.val : ℝ)⁻¹)^2

def classSeriesStatement : Prop :=
  ∀ (a : ℕ+) (b : ℤ),
    let μ := (a.val : ℝ≥0∞) • haarValue.restrict {z | residueValue a.val z = (b : ZMod a.val)}
    (∀ᵐ z ∂μ, seriesConverge z) ∧ Integrable divisorRatio μ

def tailBoundsStatement : Prop :=
  ∀ s : ℚ, ∃ C : ℝ≥0, ∀ (y : ℕ) (N : ℕ+),
    let μ := positiveAffineSample s N
    let ν := Measure.map (primitiveResidue s) haarValue
    μ (largeSquares y) ≤ C * inverseSquareTail y ∧
    ν (largeSquares y) ≤ C * inverseSquareTail y ∧
    (∫⁻ z, divisorRatioTail y z ∂μ) ≤ C * inverseSquareTail y ∧
    (∫⁻ z, divisorRatioTail y z ∂ν) ≤ C * inverseSquareTail y

def initialArgumentsStatement : Prop :=
  ∀ s : ℚ, ∀ N : ℕ+,
    (CoreSpec.uniformPrefix N.val N.pos : Measure ℕ) {n | primitiveArgument s n ≤ 0} ≤
      (s.num.natAbs : ℝ≥0∞) / (N.val : ℝ≥0∞)

def tightCorrectionsStatement : Prop :=
  ∀ (default : ℚ → ℝ × ℝ × ℝ) (s : ℚ) (ε : ℝ≥0∞), 0 < ε →
    ∃ K : ℝ, ∀ N : ℕ+,
      (CoreSpec.uniformPrefix N.val N.pos : Measure ℕ)
        {n | K < ‖affineCorrections default s n‖} < ε

def measurableCorrectionsStatement : Prop :=
  Measurable residueCorrections

/-- The mark may include the position and any other jointly converging observations.
The sample laws allow randomized marks and retain the common uniform integer. -/
def jointCorrectionsStatement.{u} : Prop :=
  ∀ {E : Type u} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [PolishSpace E]
    (default : ℚ → ℝ × ℝ × ℝ) (N : ℕ → ℕ+) (μ : ℕ → ProbabilityMeasure (ℕ × E))
    (ν : ProbabilityMeasure (profiniteIntValue × E)),
    Tendsto (fun k => (N k).val) atTop atTop →
    (∀ k, (μ k).map Prod.fst = CoreSpec.uniformPrefix (N k).val (N k).pos) →
    Tendsto (fun k => (μ k).map (fun x => (diagonalValue x.1, x.2))) atTop (𝓝 ν) →
    Tendsto (fun k => (μ k).map
      (fun x => ((diagonalValue x.1, x.2), fun s => affineCorrections default s x.1)))
      atTop (𝓝 (ν.map (fun x => (x, fun s => residueCorrections (primitiveResidue s x.1)))))

end
end ArithmeticShiftLaws.DivisorCorrectionsSpec
