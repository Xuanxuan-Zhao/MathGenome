import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

def Specs.herbst : Prop :=
  ∀ {n : ℕ} (f : E n → ℝ) (b : ℝ≥0), LipschitzWith b f →
    ContDiff ℝ 2 f → ∀ C : ℝ, (∀ x, ‖f x‖ ≤ C) →
    (∀ x, ‖fderiv ℝ f x‖ ≤ C) →
    (∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) →
    ∀ t : ℝ, let μ := stdGaussian (E n)
    Real.log (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ (b : ℝ)^2 * t^2 / 2

end JointAnalysis.AN08
