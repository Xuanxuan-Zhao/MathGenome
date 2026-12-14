import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MultiplicativeInverse
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongProduct

open scoped BigOperators

namespace LocalUniformity.OriginalTwistSpec

/-- Theorem 1.3. The primitive character and frequency in both long sums are
the same ones that satisfy the conductor, distance, and height bounds. -/
def originalTwistStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (D C c : ℝ),
        0 < X₀ ∧ 0 < H₀ ∧ 0 < Q ∧ 0 < D ∧ 0 < C ∧ 0 < c ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence),
          X₀ ≤ X → H₀ ≤ H → H ≤ X →
          OneBounded f → CoprimeMultiplicative f →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          ∃ (ξ : ModelCharacter) (τ : ℝ),
            ξ.character.conductor ≤ Q ∧
            pretentiousDistanceSq f (characterTwist ξ.character τ) X ≤ D ∧
            |τ| ≤ C * (X / H) ^ (k + 1) ∧
            (c ≤ ‖(∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => ¬ 2 ∣ n),
               f n * conjugate (characterSequence ξ.character n) *
                 archimedeanTwist (-τ) n) / (X : ℂ)‖) ∧
            (CompletelyMultiplicative f →
              c ≤ ‖LongProductSpec.dyadicMean
                (fun n => f n * conjugate (characterSequence ξ.character n) *
                  archimedeanTwist (-τ) n) X‖)

end LocalUniformity.OriginalTwistSpec
