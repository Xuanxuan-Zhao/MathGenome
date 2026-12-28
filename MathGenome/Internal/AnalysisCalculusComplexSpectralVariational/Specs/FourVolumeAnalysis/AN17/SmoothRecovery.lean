import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.FiniteTests
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellGrid

open MeasureTheory
open VariationalNotes.Sobolev (Domain domainMeasure)
open VariationalNotes.Sobolev.MinorDivergence (classicalGradient)

namespace FourVolumeAnalysis.AN17.SmoothRecoverySpecs

/-- The affine offset drops out of the gradient. The common bound r
controls the uniform norm on the whole ambient space. -/
def smoothRecovery : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ},
    CellSpecs.growth f p α C →
    ∀ (A : Gradient m n) (ψ : CellGrid.Test m n) (ε : ℝ), 0 < ε →
    let Z := fun x => A + classicalGradient (ψ : Domain n → State m) x
    let μ := domainMeasure (unitCube n)
    ∃ ξ : CellGrid.Test m n,
      (∃ r : ℝ, r < ε ∧ ∀ x, ‖ξ x‖ ≤ r) ∧
      Integrable (fun x => f (Z x + classicalGradient ξ x)) μ ∧
      Integrable (fun x => CellSpecs.value f (Z x)) μ ∧
      (∫ x, f (Z x + classicalGradient ξ x) ∂μ) ≤
        (∫ x, CellSpecs.value f (Z x) ∂μ) + ε

end FourVolumeAnalysis.AN17.SmoothRecoverySpecs
