import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.PrimeEstimates
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RealFourier
import Mathlib.Data.Nat.Log

noncomputable section

open MeasureTheory
open LocalUniformity (primesUpTo)

namespace ArithmeticShiftLaws.EulerMeansSpec

/-- A complex power of a positive natural number, using its real logarithm. -/
def positivePower (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((Real.log (n : ℝ) : ℂ) * z)

/-- The Euler product retaining precisely the positive prime powers up to the cutoff. -/
def eulerProduct (N : ℕ) (v : CoreSpec.Phase) (s : ℂ) : ℂ :=
  ∏ p ∈ primesUpTo (N : ℝ),
    (1 + ∑ k ∈ Finset.Icc 1 (Nat.log p N), (v (p ^ k) : ℂ) * positivePower p (-(k : ℂ) * s))

def IsWindow (δ : ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 w ∧
  (∀ x, 0 ≤ w x ∧ w x ≤ 1) ∧
  Function.support w ⊆ Set.Icc (δ / 2) (1 + δ) ∧
  Set.EqOn w (fun _ => 1) (Set.Icc δ 1)

def logWindow (w : ℝ → ℝ) (u : ℝ) : ℂ :=
  (Real.exp u * w (Real.exp u) : ℝ)

def truncatedMean (N : ℕ) (v : CoreSpec.Phase) (w : ℝ → ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∫ t in Set.Icc (-(Real.log (2 * (N : ℝ)) ^ 2)) (Real.log (2 * (N : ℝ)) ^ 2),
      Specs.ArithmeticShiftLaws.RealFourier.transformNeg (logWindow w) t *
        positivePower N (-Complex.I * t) * eulerProduct N v (1 - Complex.I * t)

def exists_windowStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → ∃ w, IsWindow δ w

def euler_meanStatement : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧
    ∀ w : ℝ → ℝ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / 4 → IsWindow δ w →
        ∀ (N : ℕ) (v : CoreSpec.Phase), 0 < N → CoreSpec.IsMultiplicative v →
          ‖CoreSpec.prefixAverage N (fun n => (v n : ℂ)) - truncatedMean N v w‖ ≤
            A * (δ + (N : ℝ)⁻¹) + B / Real.log (2 * (N : ℝ))

abbrev positivePowerType := type_of% @positivePower
abbrev eulerProductType := type_of% @eulerProduct
abbrev IsWindowType := type_of% @IsWindow
abbrev logWindowType := type_of% @logWindow
abbrev truncatedMeanType := type_of% @truncatedMean

end ArithmeticShiftLaws.EulerMeansSpec
