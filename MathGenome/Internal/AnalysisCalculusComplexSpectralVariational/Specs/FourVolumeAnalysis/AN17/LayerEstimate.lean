import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D01_TESTS

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.LayerSpecs

/-- Applies in particular to every open cube of side r by taking its centre. -/
def layer_estimate : Prop :=
  ∀ {m n : ℕ} [NeZero m] [NeZero n] (p : Exponent), 1 < p.real →
    ∀ C : ℝ, ∃ K : ℝ, 0 < K ∧
    ∀ f : Gradient m n → ℝ, Continuous f → QCSpecs.quasiconvexValue f →
    (∀ Z, 0 ≤ f Z ∧ f Z ≤ C * (1 + ‖Z‖ ^ p.real)) →
    ∀ (D : Opens (Domain n)) (c : Domain n) (r : ℝ), 0 < r →
    Bornology.IsBounded (D : Set (Domain n)) → Convex ℝ (D : Set (Domain n)) →
    Metric.ball c (r / 2) ⊆ (D : Set (Domain n)) →
    ∀ (w : W1p D m p) (A : Gradient m n) (T : Domain n →L[ℝ] State m) (b : State m),
    (∀ i j, T (P102.U4.coordinateVector n j) i = A (i,j)) →
    ∀ (δ : ℝ), 0 < δ → δ < 1/4 → ∀ N : ℕ, 1 ≤ N →
    let μ := domainMeasure D
    let V := volume.real (D : Set (Domain n))
    f A ≤ (∫ x, f (gradient D m p w x) ∂μ) / V +
      K * (δ * (1 + ‖A‖ ^ p.real) +
        ((∫ x, (1 + ‖gradient D m p w x‖ ^ p.real) ∂μ) / V) / N +
        ((N : ℝ) / (δ * r)) ^ p.real *
          ((∫ x, ‖value D m p w x - (T x + b)‖ ^ p.real ∂μ) / V))

end FourVolumeAnalysis.AN17.LayerSpecs
