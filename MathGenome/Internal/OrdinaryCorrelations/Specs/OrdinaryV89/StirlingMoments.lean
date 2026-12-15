import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.Basic

namespace OrdinaryV89.Specs.StirlingMoments

/-- The logarithmic factorial estimate used in the localized prime sum and in Appendix B. -/
def LogFactorialBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    |Real.log (m.factorial : ℝ) - (((m : ℝ) + 1 / 2) * Real.log m - m)| ≤ C

/-- The moment kernel on the closed nonnegative half-line, with (0^0 = 1)
given by natural exponentiation. -/
def MomentKernelBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    (∀ z : ℝ, 0 ≤ z →
      Real.exp (-z) * z ^ (m - 1) / (m.factorial : ℝ) ≤ C * (m : ℝ) ^ (-(3 / 2) : ℝ)) ∧
    sSup ((fun z : ℝ => Real.exp (-z) * z ^ (m - 1) / (m.factorial : ℝ)) '' Set.Ici 0)
      ≤ C * (m : ℝ) ^ (-(3 / 2) : ℝ)

/-- The upper bound for the localization factor (A). -/
def LocalizationFactorBound : Prop :=
  ∃ C P₀ : ℝ, 0 < C ∧ Real.exp 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
    let m := ⌊Real.log P⌋₊
    P ^ 2 * (m.factorial : ℝ) * (Real.log P) ^ (1 - (m : ℝ))
      ≤ C * P * (m : ℝ) ^ (3 / 2 : ℝ)

/-- The lower bound for the (a=1) coefficient in the positive form.
The estimate holds on the entire real interval, including the prime inputs. -/
def PrimeWeightBound : Prop :=
  ∃ c P₀ : ℝ, 0 < c ∧ Real.exp 1 ≤ P₀ ∧ ∀ P : ℝ, P₀ ≤ P →
    let m := ⌊Real.log P⌋₊
    ∀ p : ℝ, P ≤ p → p ≤ 2 * P →
      c / (P * Real.sqrt m) ≤ (Real.log p) ^ m / ((m.factorial : ℝ) * p ^ 2)

end OrdinaryV89.Specs.StirlingMoments
