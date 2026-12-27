import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_BM_DEF

open MeasureTheory ProbabilityTheory
namespace JointAnalysis.AN08.Specs
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

/-- The coordinate identification e equips the underlying real vector space
with the norm x ↦ ‖e x‖ while retaining the Euclidean Gaussian law. -/
def gaussianSection : Prop :=
  ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n k : ℕ} (e : E n ≃ₗ[ℝ] X) {b ε : ℝ},
    0 < b → (∀ x, ‖e x‖ ≤ b * ‖x‖) → 0 < ε → ε ≤ 1 / 2 → 1 ≤ k →
    let δ := ε / 10
    let M := ∫ x, ‖e x‖ ∂stdGaussian (E n)
    2 * (1 + 2 / δ) ^ k * Real.exp (-(δ ^ 2 * M ^ 2) / (2 * b ^ 2)) < 1 →
    ∃ V : Submodule ℝ X, Module.finrank ℝ V = k ∧
      BM.Spec.distanceValue ℝ V (E k) ≤ 1 + ε

end JointAnalysis.AN08.Specs
