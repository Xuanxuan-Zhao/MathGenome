import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel
import Mathlib.Probability.Distributions.Gaussian.Real

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

namespace ArithmeticShiftLaws.GaussianLawSpec

open ResidueSpecs

noncomputable section

abbrev MarkedReadings (ι : Type*) := profiniteIntValue × ℝ × (ι → ℝ)

/-- One common uniform sample supplies the centre and every affine reading. -/
def affineCountLaw {ι : Type*} (a c d : ι → ℕ+) (b : ι → ℤ) (N : ℕ+) :
    ProbabilityMeasure (MarkedReadings ι) :=
  (CoreSpec.uniformPrefix N.val N.pos).map fun n =>
    (diagonalValue n, (n : ℝ) / (N.val : ℝ), fun i =>
      ScaleReadingsSpec.signedScaleReading 0 (c i) (d i)
        (CountRowsSpec.centeredOmega N.val) ((a i : ℕ) * (n : ℤ) + b i))

/-- The gate uses the residue of the original form modulo the original denominator. -/
def residueGate (a : ℕ+) (b : ℤ) (d : ℕ+) (z : profiniteIntValue) : Prop :=
  letI : NeZero d.val := ⟨d.ne_zero⟩
  (a.val : ZMod d.val) * residueValue d.val z + (b : ZMod d.val) = 0

/-- The Gaussian field is indexed by reduced rational position and is sampled
independently of the centre residue and macroscopic position. -/
def affineCountTarget {ι : Type*} (a d : ι → ℕ+) (b : ι → ℤ) :
    ProbabilityMeasure (MarkedReadings ι) := by
  classical
  let μ : ProbabilityMeasure ((profiniteIntValue × ℝ) × (ℚ → ℝ)) :=
    ⟨residuePositionLawValue.toMeasure.prod (Measure.infinitePi
      (fun _ : ℚ => gaussianReal 0 1)), inferInstance⟩
  exact μ.map fun x => (x.1.1, x.1.2, fun i =>
    if residueGate (a i) (b i) (d i) x.1.1
    then x.2 ((b i : ℚ) / ((a i).val : ℚ)) else 0)

/-- Index the full sequence by the positive cutoffs j+1. -/
def affineCountConvergenceStatement.{u} : Prop :=
  ∀ {ι : Type u} [Countable ι] (a c d : ι → ℕ+) (b : ι → ℤ),
    Tendsto (fun j : ℕ => affineCountLaw a c d b ⟨j + 1, Nat.succ_pos j⟩)
      atTop (𝓝 (affineCountTarget a d b))

/-- The opening example has an even-site division and a third reading at position 1/2. -/
def openingGaussianLaw (N : ℕ+) : ProbabilityMeasure (ℝ × ℝ × ℝ) :=
  (CoreSpec.uniformPrefix N.val N.pos).map fun n =>
    (CountRowsSpec.centeredOmega N.val n,
      if 2 ∣ n then CountRowsSpec.centeredOmega N.val (n / 2) else 0,
      CountRowsSpec.centeredOmega N.val (2 * n + 1))

/-- The first and second coordinates reuse the same Gaussian draw. -/
def openingGaussianTarget : ProbabilityMeasure (ℝ × ℝ × ℝ) :=
  ProbabilityMeasure.map
    (⟨haarValue.prod (Measure.infinitePi (fun _ : ℚ => gaussianReal 0 1)), inferInstance⟩ :
      ProbabilityMeasure (profiniteIntValue × (ℚ → ℝ)))
    (fun x => (x.2 0, if residueValue 2 x.1 = 0 then x.2 0 else 0, x.2 (1 / 2)))

def openingGaussianConvergenceStatement : Prop :=
  Tendsto (fun j : ℕ => openingGaussianLaw ⟨j + 1, Nat.succ_pos j⟩)
    atTop (𝓝 openingGaussianTarget)

end

end ArithmeticShiftLaws.GaussianLawSpec
