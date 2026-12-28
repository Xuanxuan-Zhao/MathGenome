import Mathlib.Analysis.Fourier.LpSpace

open MeasureTheory FourierTransform Filter Topology
open scoped Real

namespace Specs.FourVolumeAnalysis.AN09

def fourier_ae_eq_L2 : Prop :=
  ∀ (g : ℝ → ℂ), Integrable g → ∀ h : MemLp g 2,
    (fun ξ : ℝ => ∫ x : ℝ, Complex.exp (-2 * π * Complex.I * ξ * x) * g x)
      =ᵐ[volume] (⇑(𝓕 (h.toLp g) : Lp ℂ 2 (volume : Measure ℝ)))

def spectral_plancherel : Prop :=
  ∀ (g : ℝ → ℂ), Integrable g → MemLp g 2 →
    let F := fun t : ℝ => ∫ x : ℝ, Complex.exp (-Complex.I * t * x) * g x
    Integrable (fun t => ‖F t‖ ^ 2) ∧
      (∫ t, ‖F t‖ ^ 2) = 2 * π * ∫ x, ‖g x‖ ^ 2

def spectral_decay : Prop :=
  ∀ (g : ℝ → ℂ), Integrable g →
    let F := fun t : ℝ => ∫ x : ℝ, Complex.exp (-Complex.I * t * x) * g x
    Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0)

end Specs.FourVolumeAnalysis.AN09
