import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs

open Filter
open scoped BigOperators

namespace OrdinaryV89.DistanceHeightsSpec

/-- Induction changes the squared distance by at most the reciprocal mass
of the primes dividing the larger modulus. -/
def inductionBoundStatement : Prop :=
  ∀ {d q : ℕ} [NeZero d] [NeZero q] (h : d ∣ q)
    (χ : DirichletCharacter ℂ d) (b : ArithmeticSequence), OneBounded b →
    ∀ t X : ℝ,
      |pretentiousDistanceSq b (characterTwist (DirichletCharacter.changeLevel h χ) t) X -
        pretentiousDistanceSq b (characterTwist χ t) X| ≤
        ∑ p ∈ q.primeFactors, (p : ℝ)⁻¹

/-- The strong aperiodicity test can be restricted to primitive characters. -/
def primitiveTestStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    (D b ↔ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      Tendsto (minimumDistanceSq b χ 1) atTop atTop)

/-- The cost of extending the prime cutoff from X to X ^ A. -/
def cutoffIncrementStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (b : ArithmeticSequence), OneBounded b →
      ∀ A X t : ℝ, 1 ≤ A → 3 ≤ X →
        let increment := pretentiousDistanceSq b (characterTwist χ t) (X ^ A) -
          pretentiousDistanceSq b (characterTwist χ t) X
        0 ≤ increment ∧ increment ≤ 2 * Real.log A + C / Real.log X

/-- Every fixed polynomial frequency height at least one gives the same test. -/
def heightInvariantStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b →
    ∀ A : ℝ, 1 ≤ A → (D b ↔ DAtHeight A b)

end OrdinaryV89.DistanceHeightsSpec
