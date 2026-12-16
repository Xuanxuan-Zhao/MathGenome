import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.LongProduct
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Model
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs

open LocalUniformity
open scoped BigOperators

namespace ShiftLimits.LocalInverseSpec

/-- The same primitive pair gives the three bounds and both applicable dyadic
lower bounds. The separate zero case follows the convention in §1. -/
def originalTwistStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (D C c : ℝ),
        0 < X₀ ∧ 0 < H₀ ∧ 0 < Q ∧ 0 < D ∧ 0 < C ∧ 0 < c ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence),
          X₀ ≤ X → H₀ ≤ H → H ≤ X →
          OneBounded f → (OrdinaryV89.Multiplicative f ∨ OrdinaryV89.ZeroOnPositive f) →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          ∃ (ξ : ModelCharacter) (τ : ℝ),
            ξ.character.conductor ≤ Q ∧
            pretentiousDistanceSq f (characterTwist ξ.character τ) X ≤ D ∧
            |τ| ≤ C * (X / H) ^ (k + 1) ∧
            c ≤ ‖(∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => ¬ 2 ∣ n),
              f n * conjugate (characterSequence ξ.character n) *
                archimedeanTwist (-τ) n) / (X : ℂ)‖ ∧
            (OrdinaryV89.CompletelyMultiplicative f →
              c ≤ ‖LongProductSpec.dyadicMean
                (fun n => f n * conjugate (characterSequence ξ.character n) *
                  archimedeanTwist (-τ) n) X‖)

/-- With a fixed bounded periodic weight in the local correlation, all
arithmetic estimates concern the original function. -/
def periodicTwistStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ w : ArithmeticSequence, BoundedPeriodic w →
    ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (D C c : ℝ),
        0 < X₀ ∧ 0 < H₀ ∧ 0 < Q ∧ 0 < D ∧ 0 < C ∧ 0 < c ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence),
          X₀ ≤ X → H₀ ≤ H → H ≤ X →
          OneBounded f → (OrdinaryV89.Multiplicative f ∨ OrdinaryV89.ZeroOnPositive f) →
          η * X * H ≤ AtomSpec.localUniformity F (fun n => f n * w n) X H →
          ∃ (ξ : ModelCharacter) (τ : ℝ),
            ξ.character.conductor ≤ Q ∧
            pretentiousDistanceSq f (characterTwist ξ.character τ) X ≤ D ∧
            |τ| ≤ C * (X / H) ^ (k + 1) ∧
            c ≤ ‖(∑ n ∈ (Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter (fun n => ¬ 2 ∣ n),
              f n * conjugate (characterSequence ξ.character n) *
                archimedeanTwist (-τ) n) / (X : ℂ)‖ ∧
            (OrdinaryV89.CompletelyMultiplicative f →
              c ≤ ‖LongProductSpec.dyadicMean
                (fun n => f n * conjugate (characterSequence ξ.character n) *
                  archimedeanTwist (-τ) n) X‖)

/-- The sharp conductor, distance and height bounds hold for every original
model choice at (X), with thresholds independent of that choice. -/
def chosenPairBoundsStatement.{u, v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u, v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    AtomSpec.IsFixedObservable B F →
    ∀ η : ℝ, 0 < η →
      ∃ (X₀ H₀ : ℝ) (Q : ℕ) (D C : ℝ),
        0 < X₀ ∧ 0 < H₀ ∧ 0 < Q ∧ 0 < D ∧ 0 < C ∧
        ∀ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
          X₀ ≤ X → H₀ ≤ H → H ≤ X →
          OneBounded f → (OrdinaryV89.Multiplicative f ∨ OrdinaryV89.ZeroOnPositive f) →
          ModelSpec.IsChoice f X a →
          η * X * H ≤ AtomSpec.localUniformity F f X H →
          a.xi.character.conductor ≤ Q ∧
          pretentiousDistanceSq f (characterTwist a.xi.character a.tau) X ≤ D ∧
          |a.tau| ≤ C * (X / H) ^ (k + 1)

end ShiftLimits.LocalInverseSpec
