import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GaussianByParts

open MeasureTheory
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {m : ℕ}

def gaussianMix (t : ℝ) (z : E m × E m) : E m :=
  Real.sqrt t • z.1 + Real.sqrt (1-t) • z.2

def centeredCov (μ : Measure (E m)) (i j : Fin m) : ℝ :=
  ∫ x, x i * x j ∂μ

def Specs.interpolation : Prop :=
  ∀ {m : ℕ} {μ ν : Measure (E m)}, IsCenteredGaussianLaw μ → IsCenteredGaussianLaw ν →
    ∀ (Φ : E m → ℝ), ContDiff ℝ 2 Φ → ∀ C : ℝ, 0 ≤ C →
    (∀ x, ‖fderiv ℝ Φ x‖ ≤ C) → (∀ x, ‖fderiv ℝ (fderiv ℝ Φ) x‖ ≤ C) →
    let F := fun t => ∫ z, Φ (gaussianMix t z) ∂μ.prod ν
    ContinuousOn F (Set.Icc 0 1) ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F
      ((1/2) * ∑ i, ∑ j, (centeredCov μ i j - centeredCov ν i j) *
        ∫ z, coordD j (coordD i Φ) (gaussianMix t z) ∂μ.prod ν) t

end JointAnalysis.AN08
