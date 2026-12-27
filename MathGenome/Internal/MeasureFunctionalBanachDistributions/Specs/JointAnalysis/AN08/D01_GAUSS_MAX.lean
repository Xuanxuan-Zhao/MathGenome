import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Gaussian

open MeasureTheory
namespace JointAnalysis.AN08.Specs
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

/-- AN08-D01-GAUSS-MAX, expressed in terms of the two marginal laws. -/
def gaussianMaxComparison : Prop :=
  ∀ {m : ℕ} [NeZero m] {μ ν : Measure (E m)},
    IsCenteredGaussianLaw μ → IsCenteredGaussianLaw ν →
    (∀ i j : Fin m, (∫ x, (x i - x j)^2 ∂ν) ≤ ∫ x, (x i - x j)^2 ∂μ) →
    (∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i => x i) ∂ν) ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i => x i) ∂μ

end JointAnalysis.AN08.Specs
