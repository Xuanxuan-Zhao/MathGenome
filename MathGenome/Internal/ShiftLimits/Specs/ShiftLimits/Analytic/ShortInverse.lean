import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model

open LocalUniformity (AdaptedIntegralBasis FilteredNilmanifold ModelCharacter NilpotentLieGroup)
open LocalUniformity.AtomSpec (IsFixedObservable localUniformity)
open OrdinaryV89 (ArithmeticSequence Multiplicative OneBounded ZeroOnPositive
  characterTwist pretentiousDistanceSq)

namespace ShiftLimits.Analytic.ShortInverseSpec

/-- Proposition 38.1. The thresholds and bounds are uniform in the input function
and the two scales after fixing the geometry, observable and bias. -/
def shortInverseStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ), IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ A C X₀ : ℝ, ∃ H₀ : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
        ∀ (X : ℝ) (H : ℕ) (f : ArithmeticSequence),
          X₀ ≤ X → H₀ ≤ H → (H : ℝ) ≤ Real.log X →
          OneBounded f → (Multiplicative f ∨ ZeroOnPositive f) →
          η * X * (H : ℝ) ≤ localUniformity F f X H →
          ∃ (ξ : ModelCharacter) (τ : ℝ),
            (ξ.character.conductor : ℝ) ≤ C ∧ |τ| ≤ X ^ A ∧
              pretentiousDistanceSq f (characterTwist ξ.character τ) X ≤ C

end ShiftLimits.Analytic.ShortInverseSpec
