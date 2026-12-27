import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PullbackCones
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PhaseDecay

noncomputable section
namespace JointAnalysis.AN11.Expected
open P102.U4 TopologicalSpace MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- Only the wavefront directions over the cutoff support matter.
The normalization of the cutoff is needed later for independence. -/
def pullbackIntegral : Prop :=
  ∀ {d m : ℕ} (X : Opens (Space d)) {V : Opens (Space m)}
    (F : Space d → Space m) (u : DistributionSpace ℂ V)
    (a : TestSpace ℂ V) (Γ : Set (Space m)),
    ContDiffOn ℝ ∞ F X → IsOpenConeValue Γ →
    (∀ y ∈ tsupport a, ∀ η, (y, η) ∈ wavefrontSetValue u → η ∈ Γ) →
    ∀ c : ℝ, 0 < c →
    (∀ x ∈ X, ∀ η ∈ Γ, c * ‖η‖ ≤ ‖(fderiv ℝ F x).adjoint η‖) →
    ∃ w : DistributionSpace ℂ X,
      (∀ φ : TestSpace ℂ X,
        let g := fun η => localizedFourierValue u a η *
          ∫ x, Complex.exp (2 * Real.pi * Complex.I * ↑⟪F x, η⟫) * φ x
        Integrable g ∧ w φ = ∫ η, g η) ∧
      ∀ (Λ : Set (Space d)) (c' : ℝ), 0 < c' →
        (∀ x ∈ X, ∀ η ∈ Γ, ∀ ξ ∈ Λ,
          c' * (‖η‖ + ‖ξ‖) ≤ ‖(fderiv ℝ F x).adjoint η - ξ‖) →
        ∀ b : TestSpace ℂ X, RapidDecayOnValue (localizedFourierValue w b) Λ

end JointAnalysis.AN11.Expected
