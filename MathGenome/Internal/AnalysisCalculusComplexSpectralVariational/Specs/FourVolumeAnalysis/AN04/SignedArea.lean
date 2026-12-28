import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.AreaKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

open MeasureTheory Metric Set Real
open scoped ComplexConjugate

namespace FourVolumeAnalysis.AN04.Expected

def diskKernelBound : Prop :=
  ∀ (M : ℝ) (z : ℂ), ‖z‖ < M →
    IntegrableOn (fun a => (z - a)⁻¹) (ball 0 M) volume ∧
    (∫ a in ball (0 : ℂ) M, ‖z - a‖⁻¹) ≤ 2 * π * (2 * M)

def diskKernelIntegral : Prop :=
  ∀ (M : ℝ) (z : ℂ), ‖z‖ < M →
    (∫ a in ball (0 : ℂ) M, (z - a)⁻¹) = (π : ℂ) * conj z

def curveTraceNull : Prop :=
  ∀ w : ℝ → ℂ, ContDiffOn ℝ 1 w (Icc 0 (2 * π)) →
    volume (w '' Icc 0 (2 * π)) = 0

/-- The index is written in its parametrized integral form from AN04-C01-04.
Values on the null trace do not affect either conclusion. -/
def signedArea : Prop :=
  ∀ (M : ℝ) (w : ℝ → ℂ), ContDiffOn ℝ 1 w (Icc 0 (2 * π)) →
    w 0 = w (2 * π) → MapsTo w (Icc 0 (2 * π)) (ball 0 M) →
    let ind := fun a : ℂ => (2 * (π : ℂ) * Complex.I)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π, (w t - a)⁻¹ * deriv w t
    IntegrableOn ind (ball 0 M) volume ∧
    (∫ a in ball (0 : ℂ) M, ind a) =
      (2 * Complex.I)⁻¹ * ∫ t in (0 : ℝ)..2 * π, conj (w t) * deriv w t

end FourVolumeAnalysis.AN04.Expected
