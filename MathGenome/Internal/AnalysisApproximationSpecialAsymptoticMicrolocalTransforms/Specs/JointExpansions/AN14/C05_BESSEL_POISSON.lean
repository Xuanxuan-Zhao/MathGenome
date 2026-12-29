import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.CylinderSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Complex MeasureTheory
namespace JointExpansions.AN14.Specs

-- On the open interval the base is positive, so principal cpow uses the real log.
def poisson_even_moment : Prop :=
  ∀ (ν : ℂ), -1 / 2 < ν.re → ∀ k : ℕ,
    (∫ t : ℝ in (-1)..1, (t : ℂ)^(2*k) * (1 - (t : ℂ)^2)^(ν - 1/2)) =
      betaIntegral (k + 1/2) (ν + 1/2)

def bessel_poisson : Prop :=
  ∀ ν z : ℂ, -1 / 2 < ν.re → z ∈ slitPlane →
    IntervalIntegrable (fun t : ℝ => exp (I*z*t) * (1 - (t : ℂ)^2)^(ν - 1/2)) volume (-1) 1 ∧
    IntervalIntegrable (fun t : ℝ => exp (z*t) * (1 - (t : ℂ)^2)^(ν - 1/2)) volume (-1) 1 ∧
    besselJ ν z = (z/2)^ν / (↑(Real.sqrt Real.pi) * Gamma (ν + 1/2)) *
      (∫ t : ℝ in (-1)..1, exp (I*z*t) * (1 - (t : ℂ)^2)^(ν - 1/2)) ∧
    besselI ν z = (z/2)^ν / (↑(Real.sqrt Real.pi) * Gamma (ν + 1/2)) *
      (∫ t : ℝ in (-1)..1, exp (z*t) * (1 - (t : ℂ)^2)^(ν - 1/2))

end JointExpansions.AN14.Specs
