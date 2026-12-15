import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.LocalInverse

open LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.LocalInversePeriodicSpec

/-- The periodic extension of Theorem 1.12. The weighted test yields the
conductor, distance, height and long twist bounds for the original function. -/
def periodicTwistStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ w : ArithmeticSequence, BoundedPeriodic w →
    ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (D C c : ℝ),
        0 < X₀ ∧ 0 < H₀ ∧ 0 < Q ∧ 0 < D ∧ 0 < C ∧ 0 < c ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence),
          X₀ ≤ X → H₀ ≤ H → H ≤ X →
          OneBounded f → CoprimeMultiplicative f →
          η * X * H ≤ AtomSpec.localUniformity F (fun n => f n * w n) X H →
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

end OrdinaryV89.LocalInversePeriodicSpec
