import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.BochnerRieszKernel
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Fourier.Convolution

open MeasureTheory Set
open scoped ContDiff Convolution ENNReal FourierTransform

namespace FourierAN06.Oscillatory.BochnerRieszShellSpec

open BochnerRieszSpec (Space)

noncomputable section

/-- A radial frequency cutoff, equal to one on the half-unit ball. -/
def lowCutoff {n : ℕ} (ξ : Space n) : ℝ :=
  Real.smoothTransition ((9 / 16 - ‖ξ‖ ^ (2 : ℕ)) / (5 / 16))

abbrev SymbolType := {n : ℕ} → ℝ → Space n → ℂ

def lowSymbol : SymbolType := fun {n} δ ξ =>
  ((lowCutoff (n := n) ξ : ℝ) : ℂ) * BochnerRieszSpec.multiplier δ ξ

def highSymbol : SymbolType := fun δ ξ =>
  BochnerRieszSpec.multiplier δ ξ - lowSymbol δ ξ

def highKernel : SymbolType := fun δ => 𝓕⁻ (highSymbol δ)

abbrev ShellKernelType := {n : ℕ} → ℝ → (Space n → ℂ) → ℕ → Space n → ℂ

def shellKernel : ShellKernelType := fun δ ψ j x =>
  ψ (((2 : ℝ) ^ j)⁻¹ • x) * highKernel δ x

/-- A fixed smooth radial cutoff supported on an annulus of positive inner radius. -/
def IsShellCutoff {n : ℕ} (ψ : Space n → ℂ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ ψ.IsRadial ∧
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ x, (‖x‖ < a ∨ b < ‖x‖) → ψ x = 0

def convolve {n : ℕ} (k f : Space n → ℂ) : Space n → ℂ :=
  k ⋆[ContinuousLinearMap.mul ℂ ℂ] f

def frequencySplit : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    ContDiff ℝ ∞ (lowSymbol (n := n) δ) ∧
    HasCompactSupport (lowSymbol (n := n) δ) ∧
    (∃ k : SchwartzMap (Space n) ℂ, ∀ x, k x = 𝓕⁻ (lowSymbol δ) x) ∧
    (highSymbol (n := n) δ).IsRadial ∧
    (∀ ξ : Space n, (‖ξ‖ < 1 / 2 ∨ 1 < ‖ξ‖) → highSymbol δ ξ = 0)

def estimates : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ δ : ℝ, 0 ≤ δ →
    ∀ p : ℝ, 1 ≤ p → p ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3) →
    ∀ ψ : Space n → ℂ, IsShellCutoff ψ →
    ∃ C₂ Cₚ : ℝ, 0 ≤ C₂ ∧ 0 ≤ Cₚ ∧ ∀ j : ℕ, 1 ≤ j →
      let T := convolve (shellKernel δ ψ j)
      (∀ f : SchwartzMap (Space n) ℂ,
        MemLp (T f) 2 volume ∧
        eLpNorm (T f) 2 volume ≤
          ENNReal.ofReal (C₂ * ((2 : ℝ) ^ j) ^ (-δ - 1 / 2)) *
            eLpNorm f (ENNReal.ofReal p) volume ∧
        MemLp (T f) (ENNReal.ofReal p) volume ∧
        eLpNorm (T f) (ENNReal.ofReal p) volume ≤
          ENNReal.ofReal (Cₚ * ((2 : ℝ) ^ j) ^
            ((n : ℝ) * (1 / p - 1 / 2) - δ - 1 / 2)) *
            eLpNorm f (ENNReal.ofReal p) volume) ∧
      (∀ f : Space n → ℂ, MemLp f (ENNReal.ofReal p) volume →
        (∃ s, IsCompact s ∧ ∀ᵐ x ∂(volume : Measure (Space n)), x ∉ s → f x = 0) →
        MemLp (T f) 2 volume ∧
        eLpNorm (T f) 2 volume ≤
          ENNReal.ofReal (C₂ * ((2 : ℝ) ^ j) ^ (-δ - 1 / 2)) *
            eLpNorm f (ENNReal.ofReal p) volume)

end
end FourierAN06.Oscillatory.BochnerRieszShellSpec
