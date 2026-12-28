import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.SmoothRecovery

open MeasureTheory
open VariationalNotes.Sobolev (Domain domainMeasure)
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)

namespace FourVolumeAnalysis.AN17.CellQCSpecs

def cellValue_integrable : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ},
    CellSpecs.growth f p α C →
    ∀ (A : Gradient m n) (ψ : CellGrid.Test m n),
      Integrable (fun x => CellSpecs.value f (A + classicalGradient ψ x))
        (domainMeasure (unitCube n))

def cellQC : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ},
    CellSpecs.growth f p α C → QCSpecs.quasiconvexValue (CellSpecs.value f)

end FourVolumeAnalysis.AN17.CellQCSpecs
