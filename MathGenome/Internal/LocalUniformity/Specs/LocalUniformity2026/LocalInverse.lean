import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms

open Filter MeasureTheory
open scoped Topology

namespace LocalUniformity.LocalInverseSpec

/-- Vanishing of each fixed test implies vanishing of the mean local Gowers norm.
The bounded sequence may vary with the location and length parameters along the
given sequence. In a fixed test only the polynomial trajectory varies. -/
def meanGowersStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (b : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
      (∀ m n, 0 < n → ‖b m n‖ ≤ 3) →
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) →
      (∀ (k : ℕ), k ≤ j - 1 →
        ∀ (N : NilpotentLieGroup.{0,0}) (M : FilteredNilmanifold N k)
          (d : ℕ) (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
          AtomSpec.IsFixedObservable B F →
          Tendsto (fun m => AtomSpec.localUniformity F (b m) (X m) (H m) /
            (X m * H m)) atTop (𝓝 0)) →
      Tendsto (fun m => (∫ x in Set.Icc (X m) (2 * X m),
        CubeSpec.intervalGowers j ⟨x, H m⟩ (zeroExtend (b m)) ∂volume) / X m)
        atTop (𝓝 0)

end LocalUniformity.LocalInverseSpec
