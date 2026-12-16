import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs

namespace ShiftLimits.Classical.TwistsSpec

open OrdinaryV89

universe u

/-- Strong aperiodicity is equivalent to cancellation of every fixed character
twist uniformly up to each fixed polynomial height. -/
def twistsIffStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b → (D b ↔ T b)

/-- The prime-distance test allows any fixed real height exponent at least one. -/
def heightIffStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b →
    ∀ A : ℝ, 1 ≤ A → (D b ↔ DAtHeight A b)

/-- The increase in squared distance has an absolute error constant, uniform
in the scale, height exponent, character, frequency, and one-bounded function. -/
def cutoffIncrementStatement : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧
    ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
      (b : ArithmeticSequence), OneBounded b →
      ∀ A X t : ℝ, 1 ≤ A → 3 ≤ X →
        let increment := pretentiousDistanceSq b (characterTwist χ t) (X ^ A) -
          pretentiousDistanceSq b (characterTwist χ t) X
        0 ≤ increment ∧ increment ≤ 2 * Real.log A + K / Real.log X

/-- The twist test is equivalent to each of the six tests. -/
def twistTestsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (T b ↔ D b) ∧ (T b ↔ U b) ∧ (T b ↔ C b) ∧
    (T b ↔ O.{u} b) ∧ (T b ↔ M.{u} b) ∧ (T b ↔ E b)

/-- At each fixed polynomial height, the prime-distance test is equivalent
to each of the six tests. -/
def heightTestsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    ∀ A : ℝ, 1 ≤ A →
      (DAtHeight A b ↔ D b) ∧ (DAtHeight A b ↔ U b) ∧ (DAtHeight A b ↔ C b) ∧
      (DAtHeight A b ↔ O.{u} b) ∧ (DAtHeight A b ↔ M.{u} b) ∧ (DAtHeight A b ↔ E b)

/-- A function zero on the positive integers satisfies all the tests,
including both polynomial-height versions. -/
def zeroTestsStatement : Prop :=
  ∀ b : ArithmeticSequence, ZeroOnPositive b →
    D b ∧ U b ∧ C b ∧ O.{u} b ∧ M.{u} b ∧ E b ∧ T b ∧
    (∀ A : ℝ, 1 ≤ A → DAtHeight A b)

end ShiftLimits.Classical.TwistsSpec
