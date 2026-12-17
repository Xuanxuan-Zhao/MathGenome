import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows

open scoped BigOperators

namespace ComplexShiftLimits.Companion.MarkedCornerSpec

open CubeWindowsSpec (cubesValue blockGowersValue)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open OrdinaryV89 (IntegerSequence)

/-- C20.1. The mixed cube average on `[0,H)` has weight `q` at base points
congruent to `a` modulo `q`. Its bound uses the norm of the base word along
that progression, with a constant depending only on the cube order. -/
noncomputable def markedCornerStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (H q : ℕ), 0 < q → q ≤ H → ∀ a : Fin q,
      ∀ f : CubeVertex s → IntegerSequence,
        (∀ ω i, 0 ≤ i → i < (H : ℤ) → ‖f ω i‖ ≤ 1) →
        let n := ((Finset.Ico (0 : ℤ) (H : ℤ)).filter
          (fun i => i % (q : ℤ) = (a.val : ℤ))).card
        ‖(∑ c ∈ cubesValue s H, if c.1 % (q : ℤ) = (a.val : ℤ) then
          (q : ℂ) * ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω) else 0) /
            ((cubesValue s H).card : ℂ)‖ ≤
          C * blockGowersValue s n (fun j => f ∅ ((a.val : ℤ) + (q : ℤ) * j))

end ComplexShiftLimits.Companion.MarkedCornerSpec
