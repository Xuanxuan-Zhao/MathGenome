import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_01

noncomputable section
open MeasureTheory
open scoped ENNReal
open P102.Specs.U3 (Euclidean Test)
open AN06.Fourier.Tempered (regularLp fourier)
namespace Specs.JointAnalysis.AN11.Diagonal

/-- Distributional Fourier support, tested on compactly supported smooth tests. -/
def ballSumType : Prop :=
  ∀ {d : ℕ} [NeZero d] {a : Axis d} (ha : Valid a)
    {φ : ℕ → Symbol d} (hφ : Admissible a φ)
    {t : ℝ} (ht : 0 < t) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : ℝ≥0∞} (hu : 1 ≤ u) (C : ℝ),
    ∃ K : ℝ≥0∞, K < ∞ ∧
      ∀ v : ℕ → Lp ℂ p (volume : Measure (Euclidean d)),
      (∀ j (ψ : Test d), HasCompactSupport (ψ : Euclidean d → ℂ) →
        (∀ ξ, rho a ξ ≤ C * 2^j → ξ ∉ tsupport (ψ : Euclidean d → ℂ)) →
        fourier d (regularLp (v j)) ψ = 0) →
      let A := eLpNorm (fun j => factor t j * ‖v j‖ₑ) u Measure.count
      A < ∞ → Summable (fun j => ‖v j‖) ∧ Summable v ∧
        bSize 1 t p u (blockFun φ (regularLp (∑' j, v j))) ≤ K * A

end Specs.JointAnalysis.AN11.Diagonal
