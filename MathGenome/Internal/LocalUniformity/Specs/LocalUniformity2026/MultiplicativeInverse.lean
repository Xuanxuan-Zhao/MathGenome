import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

namespace LocalUniformity.MultiplicativeInverseSpec

/-- Theorem 1.2, with a primitive character and a common frequency for all three bounds. -/
def inverseTheoremStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (D C : ℝ),
        0 < X₀ ∧ 0 < H₀ ∧ 0 < Q ∧ 0 < D ∧ 0 < C ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence),
          X₀ ≤ X → H₀ ≤ H → H ≤ X →
          OneBounded f → CoprimeMultiplicative f →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          ∃ (ξ : ModelCharacter) (τ : ℝ),
            ξ.character.conductor ≤ Q ∧
              pretentiousDistanceSq f (characterTwist ξ.character τ) X ≤ D ∧
              |τ| ≤ C * (X / H) ^ (k + 1)

/-- The joint bounds for the original model maximizer, as established at the end of §12. -/
def chosenPairBoundsStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (D C : ℝ),
        0 < X₀ ∧ 0 < H₀ ∧ 0 < Q ∧ 0 < D ∧ 0 < C ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → H ≤ X →
          OneBounded f → CoprimeMultiplicative f → ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          a.xi.character.conductor ≤ Q ∧
            pretentiousDistanceSq f (characterTwist a.xi.character a.tau) X ≤ D ∧
            |a.tau| ≤ C * (X / H) ^ (k + 1)

end LocalUniformity.MultiplicativeInverseSpec
