import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs

namespace ShiftLimits.Classical.SixSpec

open OrdinaryV89

universe v

/-- The six tests in Theorem 1.1 for a fixed one-bounded multiplicative function. -/
def sixConditionsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (D b ↔ U b) ∧ (D b ↔ C b) ∧ (D b ↔ O.{v} b) ∧
    (D b ↔ M.{v} b) ∧ (D b ↔ E b)

/-- The three implications relating logarithmic windows, mixed correlations,
and ordinary local uniformity. -/
def ordinaryCycleStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (C b → E b) ∧ (E b → U b) ∧ (U b → C b)

/-- The six tests all hold when the function vanishes at every positive input. -/
def zeroConditionsStatement : Prop :=
  ∀ b : ArithmeticSequence, ZeroOnPositive b →
    D b ∧ U b ∧ C b ∧ O.{v} b ∧ M.{v} b ∧ E b

/-- An identically zero factor at any slot makes the extended affine product zero. -/
def affineProductOfZeroFactorStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ArithmeticSequence)
    (i : Fin k), ZeroOnPositive (f i) → ∀ n : ℤ, affineProduct L f n = 0

end ShiftLimits.Classical.SixSpec
