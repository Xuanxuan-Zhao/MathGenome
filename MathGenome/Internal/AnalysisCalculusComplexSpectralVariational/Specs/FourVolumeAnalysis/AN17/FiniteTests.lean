import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellBounds

open MeasureTheory
open VariationalNotes.Sobolev (Domain VectorTest domainMeasure)

namespace FourVolumeAnalysis.AN17.FiniteTestsSpecs

def finiteTests : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ},
    CellSpecs.growth f p α C →
    ∀ Z : Domain n → Gradient m n, ContinuousOn Z (closure (unitCube n : Set (Domain n))) →
    ∀ ε : ℝ, 0 < ε →
    ∃ (s : Finset (VectorTest (unitCube n) m)) (hs : s.Nonempty),
      0 ∈ s ∧
      let μ := domainMeasure (unitCube n)
      let g := fun x => s.inf' hs (CellSpecs.cost f (Z x))
      Integrable g μ ∧ Integrable (fun x => CellSpecs.value f (Z x)) μ ∧
      (∫ x, g x ∂μ) ≤ (∫ x, CellSpecs.value f (Z x) ∂μ) + ε

end FourVolumeAnalysis.AN17.FiniteTestsSpecs
