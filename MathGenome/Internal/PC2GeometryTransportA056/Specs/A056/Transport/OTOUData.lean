import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpData
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open MeasureTheory ProbabilityTheory
noncomputable section
namespace A056.OT

variable {n : ℕ}

/- Real parameters extend the formulas for κ ≥ 0 and t ≥ 0 so they can
also be used with real derivatives. For P₂ inputs use μ.law. -/
def ouPotential (κ : ℝ) (x : E n) : ℝ := κ * ‖x‖ ^ 2 / 2

def ouVariance (κ t : ℝ) : ℝ :=
  if κ = 0 then 2 * t else (1 - Real.exp (-2 * κ * t)) / κ

def ouMap (κ t : ℝ) (z : E n × E n) : E n :=
  Real.exp (-κ * t) • z.1 + Real.sqrt (ouVariance κ t) • z.2

/-- The two projections of the product law are independent. -/
def ouFlow (κ t : ℝ) (μ : ProbabilityMeasure (E n)) : ProbabilityMeasure (E n) :=
  ProbabilityMeasure.map
    (⟨(μ : Measure (E n)).prod (stdGaussian (E n)), inferInstance⟩ :
      ProbabilityMeasure (E n × E n)) (ouMap κ t)

namespace OUSpec

def potentialType := ∀ {n : ℕ}, ℝ → E n → ℝ
def varianceType := ℝ → ℝ → ℝ
def mapType := ∀ {n : ℕ}, ℝ → ℝ → E n × E n → E n
def flowType := ∀ {n : ℕ}, ℝ → ℝ → ProbabilityMeasure (E n) → ProbabilityMeasure (E n)

def measurable_map : Prop :=
  ∀ {n : ℕ} (κ t : ℝ), Measurable (ouMap (n := n) κ t)

def covariance : Prop :=
  ∀ n : ℕ, covarianceBilin (stdGaussian (E n)) = innerSL ℝ

def gaussian_zero : Prop := stdGaussian (E 0) = Measure.dirac 0

end OUSpec
end A056.OT
