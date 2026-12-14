import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MainProd

namespace LocalUniformity.DistanceSpec

/-- The full pretentious distance is uniformly bounded for the original chosen
primitive character and frequency under fixed local bias. -/
def boundedDistanceStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k},
    1 ≤ k →
    ∀ (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable B F →
      ∀ η : ℝ, 0 < η →
        ∃ D X₀ H₀ : ℝ, 0 < D ∧
          ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
            X₀ ≤ X → H₀ ≤ H → ShortAdmissible X H →
            OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
            η * X * H ≤ AtomSpec.localUniformity F f X H →
            pretentiousDistanceSq f (characterTwist a.xi.character a.tau) X ≤ D

end LocalUniformity.DistanceSpec
