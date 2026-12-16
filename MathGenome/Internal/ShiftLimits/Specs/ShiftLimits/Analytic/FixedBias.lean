import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model

namespace ShiftLimits.Analytic.FixedBiasSpec

open LocalUniformity

/-- The bounds of §38.1 at the original scale. The distance bound depends only
on the bias threshold, and all bounds hold for every maximizing choice. -/
def fixedBiasStatement.{u,v} : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable B F →
      ∃ C A X₀ H₀ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
          OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          η / 3 ≤ ‖ModelSpec.coefficient f X a‖ ∧
            roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ K ∧
            η * X * H / 4 ≤ AtomSpec.localUniformity F (ModelSpec.model f X a) X H ∧
            (a.xi.character.conductor : ℝ) ≤ Real.log X ^ C ∧ |a.tau| ≤ X ^ A

end ShiftLimits.Analytic.FixedBiasSpec
