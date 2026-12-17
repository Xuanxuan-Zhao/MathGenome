import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TestStability
import Mathlib.Topology.Compactification.OnePoint.Basic

open scoped BigOperators

namespace ArithmeticShiftLaws.ExpPolySpec

open CoreSpec MaxDetScaleSpec WideAnnulusSpec TestStabilitySpec

/-- A grid phase has the valuation-character form with bounded slope and squared
error. Products of grid characters are again of this form. The mark phase only
uses prime powers at the common marked primes. The last factor is a signed
power of the optional input phase. -/
def IsExpPolyPhase (N B : ℕ) (Q : Finset ℕ) (v w : Phase) : Prop :=
  IsMultiplicative w ∧
  ∃ (t : ℝ) (e : ℕ → ℝ) (u : Phase) (k : ℤ),
    |t| + (∑ p ∈ N.primesLE, (e p)^2 / (p : ℝ)) ≤ B ∧
    (∀ p, p ∉ N.primesLE → e p = 0) ∧
    IsMultiplicative u ∧ (∀ n, Avoids n Q → u n = 1) ∧
    k.natAbs ≤ B ∧
    ∀ n : ℕ, 0 < n →
      w n = Circle.exp (t * Real.log n + ∑ p ∈ N.primesLE, e p * (primeExponent p n : ℝ))
        * u n * v n ^ k

/-- Uniform phase approximation on the ordinary positive prefix. Taking the
input phase identically one gives the unmodulated assertion. All estimates
hold row by row beyond a common cutoff, so they apply to arbitrary varying
data and arbitrary cutoff sequences tending to infinity. -/
def expPolyStatement : Prop :=
  ∀ (m D : ℕ) (φ : C(OnePoint ℂ, ℂ)),
    ∃ C : ℝ, 0 ≤ C ∧ (∀ z, ‖φ z‖ ≤ C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ B N₀ : ℕ, 0 < N₀ ∧
      ∀ N ≥ N₀, ∀ (A : ℕ → Row m) (p : Polynomial m) (t : Row m) (v : Phase),
        IsAdditive A → p.totalDegree ≤ D → IsMultiplicative v →
        ∃ (Q : Finset ℕ) (c : Fin B → ℂ) (w : Fin B → Phase),
          Q ⊆ N.primesLE ∧ (∑ q ∈ Q, (q : ℝ)⁻¹) ≤ B ∧
          (∀ j, ‖c j‖ ≤ B ∧ IsExpPolyPhase N B Q v (w j)) ∧
          prefixAverage N (fun n =>
            ‖φ (((v n : ℂ) * expPolyValue t p (A n)) : OnePoint ℂ) -
              ∑ j, c j * (w j n : ℂ)‖) ≤ ε / 2

end ArithmeticShiftLaws.ExpPolySpec
