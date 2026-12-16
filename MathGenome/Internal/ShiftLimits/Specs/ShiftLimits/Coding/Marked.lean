import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open scoped BigOperators

namespace ShiftLimits.Coding.MarkedSpec

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open OrdinaryV89 (cubes blockGowers)

/-- Lemma 27.1. Only the base of the cube is restricted to the residue class.
The integer functions represent words by restriction to `[0, H)`. -/
noncomputable def markedCornerStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (H q : ℕ), 0 < q → q ≤ H → ∀ a : Fin q,
      ∀ f : CubeVertex s → ℤ → ℂ,
        (∀ ω i, 0 ≤ i → i < (H : ℤ) → ‖f ω i‖ ≤ 1) →
        let n := ((Finset.Ico (0 : ℤ) (H : ℤ)).filter
          (fun i => i % (q : ℤ) = (a.val : ℤ))).card
        ‖(∑ c ∈ cubes s H, if c.1 % (q : ℤ) = (a.val : ℤ) then
          (q : ℂ) * ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω) else 0) /
            ((cubes s H).card : ℂ)‖ ≤
          C * blockGowers s n (fun j => f ∅ ((a.val : ℤ) + (q : ℤ) * j))

end ShiftLimits.Coding.MarkedSpec
