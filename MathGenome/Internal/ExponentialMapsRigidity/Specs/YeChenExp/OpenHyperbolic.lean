import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

open Function Metric Set

namespace Specs.YeChenExp.OpenHyperbolic

open Exp

/-- An attracting cycle has a local holomorphic continuation through nonzero parameters.
The specified return time persists, and no smaller positive return time appears. -/
def attractingCyclePersists_type : Prop :=
  ∀ (c₀ : Parameter) (n : ℕ) (z₀ : ℂ), Attracting (c₀ : ℂ) n z₀ →
    ∃ (ε : ℝ) (g : ℂ → ℂ), 0 < ε ∧ ball (c₀ : ℂ) ε ⊆ ({0} : Set ℂ)ᶜ ∧
      g c₀ = z₀ ∧ DifferentiableOn ℂ g (ball (c₀ : ℂ) ε) ∧
      ∀ c ∈ ball (c₀ : ℂ) ε, Attracting c n (g c) ∧
        ∀ j : ℕ, 0 < j → j < n → (f c₀)^[j] z₀ ≠ z₀ → (f c)^[j] (g c) ≠ g c

/-- Hyperbolicity is open in the subtype of nonzero complex parameters. -/
def isOpen_hyperbolic_type : Prop :=
  IsOpen {c : Parameter | Hyperbolic c}

end Specs.YeChenExp.OpenHyperbolic
