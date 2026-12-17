import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MomentLimit
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Residues

open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal

namespace ArithmeticShiftLaws.GaussianPoissonLawSpec

noncomputable section

abbrev Observation := (ℚ → ℝ) × (ℚ → ℕ)

abbrev MarkedObservation := (ResidueSpecs.profiniteIntValue × ℝ) × Observation

/-- The rows for all primitive rational positions, read at one positive integer.
Both rows use zero at nonpositive primitive arguments. -/
def primitiveGaussianPoisson (θ : ℝ) (N n : ℕ) : Observation :=
  (fun s => CoreSpec.signedExtension 0 (CountRowsSpec.centeredOmega N)
      (ScaleReadingsSpec.primitiveArgument s n),
   fun s => CoreSpec.signedExtension 0 (CountRowsSpec.poissonPrimeCount θ N)
      (ScaleReadingsSpec.primitiveArgument s n))

/-- The common draw retains both the diagonal profinite residue and its normalized position. -/
def markedGaussianPoisson (θ : ℝ) (N : ℕ+) : ProbabilityMeasure MarkedObservation :=
  (CoreSpec.uniformPrefix N N.pos).map fun n : ℕ =>
    (((n : ResidueSpecs.profiniteIntValue), (n : ℝ) / (N : ℕ)),
      primitiveGaussianPoisson θ N n)

/-- Mutually independent standard Gaussian coordinates, Poisson coordinates of mean
`θ`, and residue-position background. -/
def markedGaussianPoissonTarget (θ : ℝ≥0) : ProbabilityMeasure MarkedObservation :=
  ⟨ResidueSpecs.residuePositionLawValue.toMeasure.prod
    ((Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)).prod
      (Measure.infinitePi (fun _ : ℚ => poissonMeasure θ))), inferInstance⟩

abbrev primitiveGaussianPoissonType := type_of% @primitiveGaussianPoisson
abbrev markedGaussianPoissonType := type_of% @markedGaussianPoisson
abbrev markedGaussianPoissonTargetType := type_of% @markedGaussianPoissonTarget

def gaussianPoissonLawStatement : Prop :=
  ∀ θ : ℝ≥0, 0 < θ → ∀ N : ℕ → ℕ+,
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => markedGaussianPoisson θ (N j)) atTop
      (𝓝 (markedGaussianPoissonTarget θ))

end
end ArithmeticShiftLaws.GaussianPoissonLawSpec
