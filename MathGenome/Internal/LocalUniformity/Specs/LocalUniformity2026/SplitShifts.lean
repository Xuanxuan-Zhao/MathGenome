import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.DirichletCharacter.Basic

namespace LocalUniformity.SplitShiftsSpec

open scoped BigOperators

/-- The split-shift character sum over the prime field. The Boolean sign
selects the character or its inverse, both extended by zero at zero. -/
def statement : Prop :=
  ∀ (p v : ℕ) [Fact p.Prime], 0 < v →
    ∀ (χ : DirichletCharacter ℂ p), χ ≠ 1 →
      ∀ (a : Fin v → ZMod p), Function.Injective a →
        ∀ positive : Fin v → Bool,
          ‖∑ x : ZMod p, ∏ i : Fin v, (if positive i then χ else χ⁻¹) (x - a i)‖
            ≤ (↑(v - 1) : ℝ) * Real.sqrt (p : ℝ)

end LocalUniformity.SplitShiftsSpec
