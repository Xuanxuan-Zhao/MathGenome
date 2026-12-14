import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MainProd

namespace LocalUniformity.HeightSpec

/-- The height bound for the same maximizing pair, uniformly on the original
short intervals up to and including the full length (H = X). -/
def heightBoundStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k},
    1 ≤ k → ∀ (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ K H₀ : ℝ, 0 < K ∧ ∀ A C : ℝ, ∃ X₀ : ℝ,
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
          OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          (a.xi.character.conductor : ℝ) ≤ modelLog X ^ C → |a.tau| ≤ X ^ A →
          |a.tau| ≤ K * (X / H) ^ (k + 1)

end LocalUniformity.HeightSpec
