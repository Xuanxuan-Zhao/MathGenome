import Mathlib.Data.Real.Sign
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace JointExpansions.AN15

noncomputable def turningCoordinate (q : ℝ → ℝ) (a x : ℝ) : ℝ :=
  Real.sign (x - a) * ((3 / 2 : ℝ) * |(∫ t in a..x, Real.sqrt |q t|)|) ^ (2 / 3 : ℝ)

def TurningChartStatement : Prop :=
  ∀ (q : ℝ → ℝ) (a : ℝ), ContDiffAt ℝ 5 q a → q a = 0 → 0 < deriv q a →
    ∃ l r : ℝ, l < a ∧ a < r ∧ turningCoordinate q a a = 0 ∧
      StrictMonoOn (turningCoordinate q a) (Set.Icc l r) ∧
      ∀ x ∈ Set.Icc l r, ContDiffAt ℝ 4 (turningCoordinate q a) x ∧
        0 < deriv (turningCoordinate q a) x ∧
        turningCoordinate q a x * deriv (turningCoordinate q a) x ^ 2 = q x

end JointExpansions.AN15
