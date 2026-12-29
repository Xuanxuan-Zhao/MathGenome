import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open scoped Real
namespace JointExpansions.AN14.Specs

def separatedOscillation : Prop :=
  ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Ioi 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ z ∈ K,
      let d := Real.sqrt (z^2 - 1)
      let A := d - Real.arccos (1 / z)
      ‖Complex.besselJ n (n * (z : ℂ)) -
        ↑(Real.sqrt (2 / (π * n * d)) * Real.cos (n * A - π / 4))‖ ≤
          C * (n : ℝ) ^ (-(3 : ℝ) / 2)

end JointExpansions.AN14.Specs
