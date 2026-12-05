import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Normed.Group.RadialFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped FourierTransform

namespace FourierAN06.Oscillatory

namespace BochnerRieszSpec

/-- The Euclidean space with its standard inner product and Lebesgue measure. -/
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The open-ball convention also defines the value at the sphere when `δ = 0`. -/
noncomputable def multiplier {n : ℕ} (δ : ℝ) (ξ : Space n) : ℂ :=
  if ‖ξ‖ < 1 then ((1 - ‖ξ‖ ^ (2 : ℕ)) ^ δ : ℝ) else 0

noncomputable def kernel {n : ℕ} (δ : ℝ) : Space n → ℂ :=
  𝓕⁻ (multiplier δ)

noncomputable def firstAxis {n : ℕ} (hn : 0 < n) : Space n :=
  EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)

def multiplierType : Type := {n : ℕ} → ℝ → Space n → ℂ

def kernelType : Type := {n : ℕ} → ℝ → Space n → ℂ

def sizeAndOscillation : Prop :=
  ∀ (n : ℕ) (hn : 2 ≤ n) (δ : ℝ), 0 ≤ δ →
    let β : ℝ := δ + ((n : ℝ) - 1) / 2
    (kernel (n := n) δ).IsRadial ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x : Space n, ‖kernel δ x‖ ≤ B) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ r₀ : ℝ, 1 ≤ r₀ ∧
      ∀ r : ℝ, r₀ ≤ r →
        ‖kernel δ (r • firstAxis (by omega : 0 < n)) -
          ((c * r ^ (-β - 1) * Real.cos (2 * Real.pi * r - Real.pi * (β + 1) / 2) : ℝ) : ℂ)‖
          ≤ C * r ^ (-β - 2)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space n,
      ‖kernel δ x‖ ≤ C * (1 + ‖x‖) ^ (-β - 1))

end BochnerRieszSpec
end FourierAN06.Oscillatory
