import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel

open Filter LocalUniformity
open LocalUniformity.SimultaneousModelSpec (meanLocalGowers)

namespace ShiftLimits.Analytic.SimultaneousSpec

/-- Theorem 37.2. There is a selector depending only on the input and the scale.
The bounds are uniform in the input and in every admissible model choice. -/
def simultaneousApproximationStatement.{u,v} : Prop :=
  ModelSpec.choiceRuleStatement ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      ‖ModelSpec.coefficient f X a‖ ≤ 1 + ε) ∧
  (∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ X₀ H₀ : ℝ,
      ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        let b := ModelSpec.remainder f X a
        |AtomSpec.localUniformity F b X H / (X * H) + meanLocalGowers j b X H| < ε) ∧
  (∃ κ : ℝ, 0 < κ ∧ ∀ A C D : ℝ, 1 ≤ A → 1 ≤ C → 1 ≤ D →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (f : ArithmeticSequence) (a : ModelPair),
        OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
        DilSpec.LongTwistBound A C D κ K X (ModelSpec.remainder f X a)) ∧
  (∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (f : ArithmeticSequence) (a : ModelPair),
      OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
      δ ≤ ‖ModelSpec.coefficient f X a‖ →
      roughDistanceSq X (modelCutoff X) f a.xi.character a.tau ≤ K)

end ShiftLimits.Analytic.SimultaneousSpec
