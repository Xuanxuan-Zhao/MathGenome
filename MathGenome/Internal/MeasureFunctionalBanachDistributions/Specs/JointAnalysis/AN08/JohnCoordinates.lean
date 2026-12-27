import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Bodies

namespace Specs.JointAnalysis.AN08.John

universe u

def unitBallBody : Prop :=
  ∀ {n : ℕ} [NeZero n] {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : Space n ≃ₗ[ℝ] X), IsSymmetricBody {x | ‖e x‖ ≤ 1}

def existsJohnCoordinates : Prop :=
  ∀ {n : ℕ} [NeZero n] (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X], Module.finrank ℝ X = n →
    ∃ e : Space n ≃ₗ[ℝ] X, IsSymmetricBody {x | ‖e x‖ ≤ 1} ∧
      IsJohnPosition {x | ‖e x‖ ≤ 1} ∧
      ∀ x, (Real.sqrt n)⁻¹ * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ ‖x‖

end Specs.JointAnalysis.AN08.John
