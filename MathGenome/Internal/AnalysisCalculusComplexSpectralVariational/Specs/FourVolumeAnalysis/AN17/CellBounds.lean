import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellValue
import Mathlib.Topology.Semicontinuity.Basic

open VariationalNotes.Sobolev (VectorTest)

namespace FourVolumeAnalysis.AN17.CellBoundsSpecs

def cellCost_continuous : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ},
    Continuous f → ∀ φ : VectorTest (unitCube n) m,
      Continuous (fun A => CellSpecs.cost f A φ)

def cellBounds : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ},
    CellSpecs.growth f p α C →
    UpperSemicontinuous (CellSpecs.value f) ∧
    ∀ A, CellSpecs.finite f A ∧ CellSpecs.value f A ≤ f A ∧
      α * ‖A‖ ^ p - C ≤ CellSpecs.value f A ∧
      CellSpecs.value f A ≤ C * (1 + ‖A‖ ^ p)

end FourVolumeAnalysis.AN17.CellBoundsSpecs
