import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.NoiseData
import Mathlib.MeasureTheory.Measure.Haar.Basic

open MeasureTheory ProbabilityTheory TopologicalSpace
open scoped ComplexConjugate

namespace ComplexShiftLimits.PrescribedKernelSpec

noncomputable section

/-- The admissible signed Fourier data. -/
def Admissible (c : ℤ → ℂ) : Prop :=
  c 0 = 1 ∧ (∀ b, c (-b) = conj (c b)) ∧ ∀ b, ‖c b‖ ≤ 1

def heatMoment (x : NoiseSpec.PartSize) (b : ℤ) : ℂ :=
  (Real.exp (-6 * (b : ℝ) ^ 2 * (x : ℝ)) : ℝ)

def largeMoment (c : ℤ → ℂ) (x : NoiseSpec.PartSize) (b : ℤ) : ℂ :=
  if b = 0 then 1 else
    ((c b - 1 + (Real.log 2 : ℂ)) / (Real.log 2 : ℂ)) * heatMoment x b

def circleHaar : Measure Circle :=
  Measure.haarMeasure (⊤ : PositiveCompacts Circle)

def densitySeries (c : ℤ → ℂ) (x : NoiseSpec.PartSize) (z : Circle) : ℂ :=
  ∑' b : ℤ, largeMoment c x b * (z : ℂ) ^ (-b)

def density (c : ℤ → ℂ) (x : NoiseSpec.PartSize) (z : Circle) : ℝ :=
  (densitySeries c x z).re

def largeDensityStatement : Prop :=
  ∀ c : ℤ → ℂ, Admissible c → ∀ x : NoiseSpec.PartSize, (1 / 2 : ℝ) < x →
    (∀ z : Circle, Summable (fun b : ℤ => ‖largeMoment c x b * (z : ℂ) ^ (-b)‖) ∧
      (density c x z : ℂ) = densitySeries c x z ∧ 0 < density c x z) ∧
    (∫ z, density c x z ∂circleHaar) = 1

def prescribedMarkKernelStatement : Prop :=
  ∀ c : ℤ → ℂ, Admissible c →
    ∃ (κ : Kernel NoiseSpec.PartSize NoiseDataSpec.Angle) (_ : IsMarkovKernel κ),
      (∀ x : NoiseSpec.PartSize, (x : ℝ) ≤ 1 / 2 →
        (∀ b : ℤ, (∫ θ, ((Circle.exp (θ : ℝ) : Circle) : ℂ) ^ b ∂κ x) = heatMoment x b) ∧
        (∫ θ, (θ : ℝ) ^ 2 ∂κ x) ≤ 12 * (x : ℝ)) ∧
      (∀ x : NoiseSpec.PartSize, (1 / 2 : ℝ) < x →
        (∀ b : ℤ, (∫ θ, ((Circle.exp (θ : ℝ) : Circle) : ℂ) ^ b ∂κ x) =
          largeMoment c x b) ∧
        (κ x).map (fun θ : NoiseDataSpec.Angle => Circle.exp (θ : ℝ)) =
          circleHaar.withDensity (fun z => ENNReal.ofReal (density c x z)))

end
end ComplexShiftLimits.PrescribedKernelSpec
