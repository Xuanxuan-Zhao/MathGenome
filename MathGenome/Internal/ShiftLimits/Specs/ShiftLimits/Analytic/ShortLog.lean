import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter OrdinaryV89

namespace ShiftLimits.Analytic.ShortLogSpec

/-- The logarithmic window test in §1, with its three limits in the stated order. -/
def logarithmicWindowTest (b : ArithmeticSequence) : Prop :=
  ∀ s : ℕ, 2 ≤ s →
    liminf (fun m : ℕ =>
      liminf (fun R : ℝ =>
        limsup (fun x : ℝ => logCubeAverage s m b x R) atTop) atTop) atTop = 0

/-- The direct deduction in §38.2 for a fixed normalized multiplicative input. -/
def primeImpliesLogarithmicStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      Tendsto (minimumDistanceSq b χ 1) atTop atTop) →
    logarithmicWindowTest b

/-- The same window test for the zero input allowed by the global convention. -/
def zeroLogarithmicStatement : Prop :=
  ∀ b : ArithmeticSequence, ZeroOnPositive b → logarithmicWindowTest b

end ShiftLimits.Analytic.ShortLogSpec
