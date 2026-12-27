import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.WaveClosed
import Mathlib.Analysis.InnerProductSpace.Adjoint

namespace JointAnalysis.AN11.Expected
open P102.U4 TopologicalSpace ContinuousLinearMap
open scoped ContDiff

/-- Taking ξ₀ = 0 gives the neighborhood estimate alone, by noncharacteristicity. -/
def pullbackCones : Prop :=
  ∀ {d m : ℕ} {U : Opens (Space d)} {V : Opens (Space m)}
    (F : Space d → Space m) (u : DistributionSpace ℂ V)
    (x₀ ξ₀ : Space d), x₀ ∈ U → Set.MapsTo F U V → ContDiffOn ℝ ∞ F U →
    (∀ η, (F x₀, η) ∈ wavefrontSetValue u → adjoint (fderiv ℝ F x₀) η ≠ 0) →
    (∀ η, (F x₀, η) ∈ wavefrontSetValue u → adjoint (fderiv ℝ F x₀) η ≠ ξ₀) →
    ∃ (X : Set (Space d)) (Y Γ : Set (Space m)) (c : ℝ),
      IsOpen X ∧ x₀ ∈ X ∧ IsCompact (closure X) ∧ closure X ⊆ U ∧
      IsOpen Y ∧ F x₀ ∈ Y ∧ IsCompact (closure Y) ∧ closure Y ⊆ V ∧
      Set.MapsTo F (closure X) Y ∧ IsOpenConeValue Γ ∧
      (∀ y ∈ closure Y, ∀ η, (y, η) ∈ wavefrontSetValue u → η ∈ Γ) ∧
      0 < c ∧ (∀ x ∈ X, ∀ η ∈ Γ, c * ‖η‖ ≤ ‖adjoint (fderiv ℝ F x) η‖) ∧
      (ξ₀ ≠ 0 → ∃ (Λ : Set (Space d)) (c' : ℝ), IsOpenConeValue Λ ∧ ξ₀ ∈ Λ ∧
        0 < c' ∧ ∀ x ∈ X, ∀ η ∈ Γ, ∀ ξ ∈ Λ,
          c' * (‖η‖ + ‖ξ‖) ≤ ‖adjoint (fderiv ℝ F x) η - ξ‖)

end JointAnalysis.AN11.Expected
