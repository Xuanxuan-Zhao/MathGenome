import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open scoped BigOperators

namespace ShiftLimits.Coding.BlocksSpec

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open OrdinaryV89 (cubes blockGowers)

/-- The block estimate for the mixed cube average in Section 27.
The normalization counts all cubes in the zero-based interval, including degenerate cubes. -/
def blockMixedStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (m n : ℕ) (x : ℤ → ℂ) (f : CubeVertex s → ℤ → ℂ),
      1 ≤ m → m ≤ n →
      (∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖x i‖ ≤ 1) →
      (∀ ω : CubeVertex s, ω ≠ ∅ → ∀ i : ℤ, 0 ≤ i → i < (n : ℤ) → ‖f ω i‖ ≤ 1) →
      ‖(∑ c ∈ cubes s n, x c.1 *
          ∏ ω ∈ Finset.univ.erase ∅, f ω (position c.1 c.2 ω)) /
          ((cubes s n).card : ℂ)‖ ≤
        C * ((m : ℝ) / (n : ℝ) *
          (∑ a ∈ Finset.range (n / m),
            blockGowers s m (fun j => x ((a : ℤ) * (m : ℤ) + j))) +
          ((n - m * (n / m) : ℕ) : ℝ) / (n : ℝ))

end ShiftLimits.Coding.BlocksSpec
