import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MainProd

namespace LocalUniformity.ConductorSpec

/-- For a fixed observable, filtration and bias, the same chosen primitive
model character has bounded conductor. The bound is independent of the crude
pair exponents and of the relative growth of the two scales. -/
def boundedConductorStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k},
    1 ≤ k →
    ∀ (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable B F →
      ∀ η : ℝ, 0 < η →
        ∃ (Q : ℕ) (H₀ : ℝ), ∀ A C : ℝ, ∃ X₀ : ℝ,
          ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
            X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
            OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
            η * X * H ≤ AtomSpec.localUniformity F f X H →
            (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C → |a.tau| ≤ X ^ A →
            a.xi.character.conductor ≤ Q

end LocalUniformity.ConductorSpec
