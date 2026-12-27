import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory ProbabilityTheory
noncomputable section

namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

/-- A law on Euclidean space obtained by any linear image, including singular ones. -/
def IsCenteredGaussianLaw {n : ℕ} (μ : Measure (E n)) : Prop :=
  ∃ (m : ℕ) (A : E m →L[ℝ] E n), μ = (stdGaussian (E m)).map A

namespace Specs

def centeredType := ∀ {n : ℕ}, Measure (E n) → Prop

def centeredValue : centeredType := @IsCenteredGaussianLaw

def productLaw : Prop :=
  ∀ n : ℕ, (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (WithLp.toLp 2) =
    stdGaussian (E n)

def density : Prop :=
  ∀ n : ℕ, stdGaussian (E n) = volume.withDensity (fun x : E n =>
    ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)))

def standardCentered : Prop :=
  ∀ n : ℕ, IsCenteredGaussianLaw (stdGaussian (E n))

def moments : Prop :=
  ∀ {n : ℕ} {μ : Measure (E n)}, IsCenteredGaussianLaw μ →
    IsProbabilityMeasure μ ∧ Integrable id μ ∧ Integrable (fun x => ‖x‖ ^ 2) μ ∧
    (∫ x, x ∂μ) = 0

end Specs
end JointAnalysis.AN08
