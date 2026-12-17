import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.AnalyticData

open LocalUniformity MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.Companion.WindowIntegralSpec

/-- Translate a real window to the zero-based block of its integer points. -/
def translateStatement : Prop := CubeWindowsSpec.intervalGowersTranslateStatement

/-- For integer length, each half-open unit cell has the window starting at its right endpoint. -/
def unitCellStatement : Prop :=
  ∀ (s H : ℕ) (b : ArithmeticSequence) (u : ℕ) (x : ℝ),
    0 < u → (u : ℝ) - 1 ≤ x → x < (u : ℝ) →
      CubeWindowsSpec.intervalGowersValue s ⟨x, H⟩ (zeroExtend b) =
        CubeWindowsSpec.aValue s H b u

/-- The unnormalized integral is a sum of length-one cell contributions. -/
def integerIntegralStatement : Prop :=
  ∀ (s H : ℕ) (b : ArithmeticSequence) (X : ℕ),
    (∫ x in Set.Icc (X : ℝ) (2 * (X : ℝ)),
      CubeWindowsSpec.intervalGowersValue s ⟨x, H⟩ (zeroExtend b) ∂volume) =
      ∑ u ∈ Finset.Ioc X (2 * X), CubeWindowsSpec.aValue s H b u

/-- The normalized dyadic integral is the uniform mean of the block norms. -/
def meanLocalGowersStatement : Prop :=
  ∀ (s H : ℕ) (b : ArithmeticSequence) (X : ℕ),
    AnalyticDataSpec.meanLocalGowers s b X H =
      𝔼 u ∈ Finset.Ioc X (2 * X), CubeWindowsSpec.aValue s H b u

end ComplexShiftLimits.Companion.WindowIntegralSpec
