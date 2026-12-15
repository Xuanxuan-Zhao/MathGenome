import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel

namespace OrdinaryV89.ModelGowersSpec

open LocalUniformity
open LocalUniformity.SimultaneousModelSpec (meanLocalGowers)

/-- The mean local Gowers norm of the remainder tends to zero as both real
window parameters diverge, uniformly in the input and the choice at `X`. -/
def meanGowersStatement : Prop :=
  ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ X₀ H₀ : ℝ,
    ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
      X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      |meanLocalGowers j (ModelSpec.remainder f X a) X H| < ε

end OrdinaryV89.ModelGowersSpec
