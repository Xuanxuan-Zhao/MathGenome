import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellValue

noncomputable section
open VariationalNotes.Sobolev (VectorTest)

namespace FourVolumeAnalysis.AN17

variable {m n : ℕ} [NeZero m] [NeZero n]

/-- The hypotheses of the cell envelope theorem with the original constants. -/
def CellGrowth (f : Gradient m n → ℝ) (p α C : ℝ) : Prop :=
  CellSpecs.growth f p α C

/-- Energy of the affine gradient perturbed by a smooth compact cube test. -/
def cellCost (f : Gradient m n → ℝ) (A : Gradient m n)
    (φ : VectorTest (unitCube n) m) : ℝ :=
  CellSpecs.cost f A φ

/-- Real cell formula q_f. Use HasFiniteCellValue to certify its interpretation
as a finite infimum when working with general integrands. -/
def cellValue (f : Gradient m n → ℝ) (A : Gradient m n) : ℝ :=
  sInf (Set.range (cellCost f A))

/-- Every test has integrable energy and q_f(A) is the greatest lower bound. -/
def HasFiniteCellValue (f : Gradient m n → ℝ) (A : Gradient m n) : Prop :=
  CellSpecs.finite f A

end FourVolumeAnalysis.AN17
