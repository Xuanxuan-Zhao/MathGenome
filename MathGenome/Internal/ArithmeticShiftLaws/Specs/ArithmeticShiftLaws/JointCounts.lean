import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.GaussianPoissonLaw
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DivisorCorrections
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EntropyRates

open MeasureTheory Filter
open scoped Topology NNReal

namespace ArithmeticShiftLaws.JointCountsSpec

open CountRowsSpec CountingFunctionsSpec DivisorCorrectionsSpec GaussianPoissonLawSpec
open ResidueSpecs ScaleReadingsSpec
open ShiftLimits.ProcessSpec ShiftLimits.EntropySpec

noncomputable section

abbrev Corrections := ℝ × ℝ × ℝ

/-- Normalized distinct-prime, total-prime and log-divisor counts, then the moving-band
count and the three unscaled divisor corrections. -/
abbrev CountReading := ℝ × ℝ × ℝ × ℕ × Corrections

instance : BorelSpace (ℚ → CountReading) :=
  @Pi.borelSpace ℚ (fun _ => CountReading) inferInstance
    (fun _ => inferInstance) (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance)

abbrev MarkedCounts := (profiniteIntValue × ℝ) × (ℚ → CountReading)

instance : TopologicalSpace (ProbabilityMeasure MarkedCounts) :=
  @ProbabilityMeasure.instTopologicalSpace MarkedCounts inferInstance inferInstance inferInstance

def countReading (θ : ℝ) (N n : ℕ) : CountReading :=
  (centeredOmega N n,
    ((bigOmega n : ℝ) - countPrimeReciprocalSum N) / Real.sqrt (countPrimeReciprocalSum N),
    (Real.log (divisorCount n : ℝ) / Real.log 2 - countPrimeReciprocalSum N) /
      Real.sqrt (countPrimeReciprocalSum N),
    poissonPrimeCount θ N n, integerCorrections n)

def countRow (default : ℚ → CountReading) (θ : ℝ) (N n : ℕ) (s : ℚ) : CountReading :=
  CoreSpec.signedExtension (default s) (countReading θ N) (primitiveArgument s n)

def zeroCountDefaults : ℚ → CountReading := fun _ => (0, 0, 0, 0, 0, 0, 0)

def jointCountLaw (default : ℚ → CountReading) (θ : ℝ) (N : ℕ+) : ProbabilityMeasure MarkedCounts :=
  (CoreSpec.uniformPrefix N.val N.pos).map fun n : ℕ =>
    ((diagonalValue n, (n : ℝ) / N.val), countRow default θ N.val n)

/-- The product law supplies independent Gaussian and Poisson families and the
independent residue-position background. At each position the same Gaussian is
read three times and the unscaled corrections use the corresponding affine residue. -/
def jointCountTarget (θ : ℝ≥0) : ProbabilityMeasure MarkedCounts :=
  (markedGaussianPoissonTarget θ).map fun x =>
    (x.1, fun s =>
      (x.2.1 s, x.2.1 s, x.2.1 s, x.2.2 s, residueCorrections (primitiveResidue s x.1.1)))

def jointCountConvergenceStatement : Prop :=
  ∀ (default : ℚ → CountReading) (θ : ℝ≥0), 0 < θ → ∀ N : ℕ → ℕ+,
    Tendsto (fun j => (N j).val) atTop atTop →
    Tendsto (fun j => jointCountLaw default θ (N j)) atTop (𝓝 (jointCountTarget θ))

/-- The joint correction process under translation of the common centre.
At every integer time the alphabet records all rational positions. -/
def correctionProcess : ProcessLaw (ℚ → Corrections) :=
  let ρ : ProbabilityMeasure profiniteIntValue := ⟨haarValue, inferInstance⟩
  ρ.map fun z h s => residueCorrections (primitiveResidue s (translateValue h z))

def correctionProcessZeroEntropyStatement : Prop :=
  Stationary correctionProcess ∧ processEntropy correctionProcess = 0

abbrev countReadingType := type_of% @countReading
abbrev countRowType := type_of% @countRow
abbrev jointCountLawType := type_of% @jointCountLaw
abbrev jointCountTargetType := type_of% @jointCountTarget
abbrev correctionProcessType := type_of% @correctionProcess

end
end ArithmeticShiftLaws.JointCountsSpec
