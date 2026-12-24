import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp

namespace Specs.YeChenExp.UnitProjection

open Set Metric

abbrev unitMultiplierParameters_type := ℕ → ℂ → Set ℂ

/-- Nonzero parameters with a point of positive return time (n) and
prescribed multiplier (zeta). The return time need not be minimal. -/
def unitMultiplierParameters : unitMultiplierParameters_type := fun n ζ =>
  {c | c ≠ 0 ∧ ∃ z, Exp.PeriodicPoint c n z ∧ Exp.multiplier c n z = ζ}

def unitMultiplierParameters_locally_zero_type : Prop :=
  ∀ (n : ℕ) (ζ : ℂ), 0 < n → ‖ζ‖ = 1 →
    ∀ c₀ : ℂ, c₀ ≠ 0 → ∃ (ε : ℝ) (g : ℂ → ℂ),
      0 < ε ∧ ball c₀ ε ⊆ ({0} : Set ℂ)ᶜ ∧
      DifferentiableOn ℂ g (ball c₀ ε) ∧
      ∀ c ∈ ball c₀ ε, c ∈ unitMultiplierParameters n ζ ↔ g c = 0

def unitMultiplierParameters_empty_interior_type : Prop :=
  ∀ (n : ℕ) (ζ : ℂ), 0 < n → ‖ζ‖ = 1 →
    interior (unitMultiplierParameters n ζ) = ∅

end Specs.YeChenExp.UnitProjection
