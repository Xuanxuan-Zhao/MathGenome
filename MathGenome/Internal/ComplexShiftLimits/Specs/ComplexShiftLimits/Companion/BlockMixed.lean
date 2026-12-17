import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows

open scoped BigOperators

namespace ComplexShiftLimits.Companion.BlockMixedSpec

open CubeWindowsSpec (cubesValue blockGowersValue)
open LocalUniformity (CubeVertex IntegerSequence)
open LocalUniformity.CubeSpec (position)

/-- The mixed cube mean is bounded by the full-block Gowers norms of the
base word and the relative length of the final incomplete block. -/
def blockMixedStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ) (x : IntegerSequence) (f : CubeVertex s → IntegerSequence),
      1 ≤ m → m ≤ n →
      (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖x i‖ ≤ 1) →
      (∀ ω : CubeVertex s, ω ≠ ∅ →
        ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖f ω i‖ ≤ 1) →
      ‖(∑ c ∈ cubesValue s n, x c.1 *
          ∏ ω ∈ Finset.univ.erase ∅, f ω (position c.1 c.2 ω)) /
          ((cubesValue s n).card : ℂ)‖ ≤
        C * ((m : ℝ) / (n : ℝ) *
          (∑ a ∈ Finset.range (n / m),
            blockGowersValue s m (fun j => x ((a : ℤ) * (m : ℤ) + j))) +
          ((n - m * (n / m) : ℕ) : ℝ) / (n : ℝ))

end ComplexShiftLimits.Companion.BlockMixedSpec
