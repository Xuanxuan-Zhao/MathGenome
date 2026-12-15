import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import Mathlib.NumberTheory.EulerProduct.Basic

namespace OrdinaryV89.AffineEulerSumSpec

/-- Local absolute sums at each prime control the absolute sum over positive integers.
The indices `j + 1` and `d + 1` range over positive exponents and integers, respectively. -/
def summableNormDivStatement : Prop :=
  ∀ (w : ArithmeticSequence), Multiplicative w →
    (∀ p : Nat.Primes, Summable (fun j : ℕ ↦ ‖w ((p : ℕ) ^ (j + 1))‖ /
      ((p : ℕ) : ℝ) ^ (j + 1))) →
    Summable (fun p : Nat.Primes ↦ ∑' j : ℕ, ‖w ((p : ℕ) ^ (j + 1))‖ /
      ((p : ℕ) : ℝ) ^ (j + 1)) →
    Summable (fun d : ℕ ↦ ‖w (d + 1)‖ / (d + 1 : ℝ)) ∧
      (∑' d : ℕ, ‖w (d + 1)‖ / (d + 1 : ℝ)) ≤
        Real.exp (∑' p : Nat.Primes, ∑' j : ℕ, ‖w ((p : ℕ) ^ (j + 1))‖ /
          ((p : ℕ) : ℝ) ^ (j + 1))

end OrdinaryV89.AffineEulerSumSpec
