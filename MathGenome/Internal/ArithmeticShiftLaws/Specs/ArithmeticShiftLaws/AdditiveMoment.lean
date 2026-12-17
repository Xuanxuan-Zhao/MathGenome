import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.Core
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped BigOperators

namespace ArithmeticShiftLaws.AdditiveMomentSpec

open CoreSpec

def logSecondMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    prefixAverage N (fun n => Real.log ((n : ℝ) / N) ^ 2) ≤ C

def repeatedPrimeSecondMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ p : ℕ, p.Prime →
    prefixAverage N (fun n => ((primeExponent p n - 1 : ℕ) : ℝ) ^ 2) ≤
      C / (p : ℝ) ^ 2

def distinctRepeatedPrimeMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    prefixAverage N (fun n => ((primeExponent p n - 1 : ℕ) : ℝ) *
      ((primeExponent q n - 1 : ℕ) : ℝ)) ≤ C / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)

def centeredValuationSecondMomentStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → ∀ e : ℕ → ℝ,
    (∑ p ∈ N.primesLE, e p ^ 2 / (p : ℝ)) ≤ 1 →
    prefixAverage N (fun n =>
      (∑ p ∈ N.primesLE, e p * ((primeExponent p n : ℝ) - 1 / ((p : ℝ) - 1))) ^ 2) ≤ C

end ArithmeticShiftLaws.AdditiveMomentSpec
