import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CellValue

namespace FourVolumeAnalysis.AN17.CellEnvelopeSpecs

/-- AN17-D01-CELL-ENVELOPE, Theorem 6.8. -/
def cellEnvelope : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] {f : Gradient m n → ℝ} {p α C : ℝ},
    CellSpecs.growth f p α C →
    Continuous (CellSpecs.value f) ∧
    (∀ A, α * ‖A‖ ^ p - C ≤ CellSpecs.value f A ∧
      CellSpecs.value f A ≤ C * (1 + ‖A‖ ^ p)) ∧
    QCSpecs.quasiconvexValue (CellSpecs.value f) ∧
    CellSpecs.value f ≤ f ∧
    (∃ K : ℝ, ∀ A, |CellSpecs.value f A| ≤ K * (1 + ‖A‖ ^ p)) ∧
    ∀ (g : Gradient m n → ℝ), Continuous g →
      (∃ K : ℝ, ∀ A, |g A| ≤ K * (1 + ‖A‖ ^ p)) →
      QCSpecs.quasiconvexValue g → g ≤ f → g ≤ CellSpecs.value f

end FourVolumeAnalysis.AN17.CellEnvelopeSpecs
