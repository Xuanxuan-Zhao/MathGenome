import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace JointAnalysis.AN08.Specs

def gaussianConcentration : Prop :=
  ∀ {n : ℕ} {b : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ},
    LipschitzWith b f → 0 < b → ∀ r : ℝ, 0 < r →
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    μ.real {x | r ≤ |f x - ∫ y, f y ∂μ|} ≤
      2 * Real.exp (-(r ^ 2) / (2 * (b : ℝ) ^ 2))

end JointAnalysis.AN08.Specs
