import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData

open scoped BigOperators

namespace ArithmeticShiftLaws.D7MarkedCornerSpec

open ACubeDataSpec (cubesValue blockGowersValue)
open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)
open OrdinaryV89 (IntegerSequence)

/-- MD.7. The cube mean weighted at the base by the modulus on a single residue class
is bounded by the Gowers norm of the base word on that class, with its actual length. -/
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

end ArithmeticShiftLaws.D7MarkedCornerSpec
