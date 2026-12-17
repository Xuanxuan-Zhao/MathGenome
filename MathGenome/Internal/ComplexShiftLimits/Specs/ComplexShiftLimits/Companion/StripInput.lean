import Mathlib.NumberTheory.LSeries.DirichletContinuation

namespace ComplexShiftLimits.Companion.StripInputSpec

/-- NT-LU Theorem M.2, cited in §22 of the arithmetic companion. -/
def nonvanishingStatement : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, (47 / 48 : ℝ) < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      χ.LFunction s ≠ 0

end ComplexShiftLimits.Companion.StripInputSpec
