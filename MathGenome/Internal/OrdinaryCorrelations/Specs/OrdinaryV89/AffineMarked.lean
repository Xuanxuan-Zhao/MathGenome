import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCornerBound

open scoped BigOperators

namespace OrdinaryV89.AffineMarkedSpec

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)

/-- The normalized corner estimate with the base restricted to one residue class.
The functions represent words on the block, so their values outside it are immaterial. -/
noncomputable def markedCornerStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (H q : ℕ), 0 < q → q ≤ H → ∀ a : Fin q,
      ∀ f : CubeVertex s → IntegerSequence,
        (∀ ω i, 0 ≤ i → i < (H : ℤ) → ‖f ω i‖ ≤ 1) →
        let n := ((Finset.Ico (0 : ℤ) (H : ℤ)).filter
          (fun i => i % (q : ℤ) = (a.val : ℤ))).card
        ‖(∑ c ∈ cubes s H, if c.1 % (q : ℤ) = (a.val : ℤ) then
          (q : ℂ) * ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω) else 0) /
            ((cubes s H).card : ℂ)‖ ≤
          C * blockGowers s n (fun j => f ∅ ((a.val : ℤ) + (q : ℤ) * j))

end OrdinaryV89.AffineMarkedSpec
