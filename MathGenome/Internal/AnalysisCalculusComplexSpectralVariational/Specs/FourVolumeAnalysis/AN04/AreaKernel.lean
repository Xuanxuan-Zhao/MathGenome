import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Wirtinger
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open MeasureTheory Metric
open scoped ContDiff

namespace FourVolumeAnalysis.AN04.Expected

def integral_inv_norm_sub_ball : Prop :=
  ∀ (z : ℂ) (R : ℝ), 0 < R →
    (∫ w in ball z R, ‖w - z‖⁻¹ ∂volume) = 2 * Real.pi * R

def integrableOn_inv_norm_sub_ball : Prop :=
  ∀ (z : ℂ) (R : ℝ), 0 < R →
    IntegrableOn (fun w : ℂ => ‖w - z‖⁻¹) (ball z R) volume

def locallyIntegrable_inv_norm_sub : Prop :=
  ∀ z : ℂ, LocallyIntegrable (fun w : ℂ => ‖w - z‖⁻¹) volume

def integrable_cauchyKernel_mul_dbar : Prop :=
  ∀ (φ : ℂ → ℂ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∀ z : ℂ, Integrable (fun w => cauchyKernel (z - w) * dbar φ w) volume

end FourVolumeAnalysis.AN04.Expected
