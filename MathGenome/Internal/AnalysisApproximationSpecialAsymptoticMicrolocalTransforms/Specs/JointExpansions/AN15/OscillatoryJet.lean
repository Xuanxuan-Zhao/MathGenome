import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic

open MeasureTheory Set Filter Topology Complex Asymptotics ContDiff

namespace Specs.JointExpansions.AN15

def oscillatoryJet : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ χ : ℝ → ℂ, ContDiffOn ℝ ∞ χ (Ioi 0) →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), χ t = 1) → (∀ᶠ t in atTop, χ t = 0) →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ k : ℕ, γ < k →
    (fun L : ℝ => (∫ t : ℝ in Ioi 0,
      exp (↑σ * I * ↑L * ↑t) * ↑(t ^ (γ - 1)) * χ t) -
      ↑(Real.Gamma γ) * exp (↑σ * I * ↑Real.pi * ↑γ / 2) * ↑(L ^ (-γ))) =O[atTop]
      (fun L : ℝ => (L ^ k)⁻¹)

end Specs.JointExpansions.AN15
