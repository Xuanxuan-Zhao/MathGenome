import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimePowers

namespace LocalUniformity.FixedSpec

/-- The bounds in the equation labeled `eq:fixed` for the original maximizing pair and its model.
The rough distance bound depends only on the bias threshold. -/
def modelBiasStatement.{u,v} : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
    ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable B F →
      ∃ X₀ H₀ : ℝ, ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        η * X * H ≤ AtomSpec.localUniformity F f X H →
        η / 3 ≤ ‖ModelSpec.coefficient f X a‖ ∧
          roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ K ∧
          η * X * H / 4 ≤ AtomSpec.localUniformity F (ModelSpec.model f X a) X H

/-- A bounded dilation of the original intervals detects bias for the
completely multiplicative extension. -/
def extensionBiasStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ (η D₀ : ℝ), 0 < η → 1 ≤ D₀ →
      3 * PrimePowersSpec.correctionBound * D₀ ^ (-(1 / 4 : ℝ)) ≤ η / 2 →
      ∀ (X H : ℝ) (f : ArithmeticSequence), ShortAdmissible X H →
        OneBounded f → CoprimeMultiplicative f →
        η * X * H ≤ AtomSpec.localUniformity F f X H →
        ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ D₀ ∧
          η / (2 * PrimePowersSpec.correctionBound) * (X / d) * (H / d) ≤
            AtomSpec.localUniformity F (completeExtension f) (X / d) (H / d)

/-- The initial conductor and height bounds for the same pair selected at X. -/
def polynomialBoxStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ C A X₀ H₀ : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
          OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C ∧ |a.tau| ≤ X ^ A

end LocalUniformity.FixedSpec
