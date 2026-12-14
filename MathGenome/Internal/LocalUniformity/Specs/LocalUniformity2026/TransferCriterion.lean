import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Start

open Filter

namespace LocalUniformity.TransferCriterionSpec

/-- Proposition 9.1 for the fixed filtered nilmanifold and observable.
The three exponents are chosen before the scales, remainder and saving exponent. -/
def transferCriterionStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (basis : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable basis F →
    ∀ η₀ : ℝ, 0 < η₀ →
      ∃ C B A : ℝ, 2 ≤ C ∧ C + 100 < B ∧ 1 < A ∧
        ∀ (X H : ℕ → ℝ) (r : ℕ → ArithmeticSequence),
          DilSpec.TransferAdmissible X H →
          DilSpec.DilationAlong B X r →
          DilSpec.LongCriterion A C X r →
          ∀ᶠ j in atTop, AtomSpec.localUniformity F (r j) (X j) (H j) < η₀ * X j * H j

end LocalUniformity.TransferCriterionSpec
