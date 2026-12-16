import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApSeries

open Filter Finset

namespace Specs.ShiftLimits.Classical.Series

/-- On an open complex domain, ordered partial sums may be differentiated termwise.
The limit is holomorphic, and the convergence of each derivative is locally uniform. -/
def termwiseDifferentiation : Prop :=
  ∀ (U : Set ℂ) (u : ℕ → ℂ → ℂ) (f : ℂ → ℂ),
    IsOpen U →
    (∀ j, DifferentiableOn ℂ (u j) U) →
    TendstoLocallyUniformlyOn (fun n z => ∑ j ∈ range n, u j z) f atTop U →
    DifferentiableOn ℂ f U ∧
      ∀ k : ℕ,
        TendstoLocallyUniformlyOn (fun n z => ∑ j ∈ range n, iteratedDeriv k (u j) z)
          (iteratedDeriv k f) atTop U

/-- The principal logarithm has a quadratic remainder on the closed half-unit disc. -/
def logOneAddEstimate : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2

/-- Each compact set admits one cutoff for all the tail products on that set. -/
def tailProducts : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] (U : Set X) (u : ℕ → X → ℂ),
    Specs.OrdinaryV89.ApSeries.CompactAbsoluteConvergence U u →
    ∀ K ⊆ U, IsCompact K → ∃ N : ℕ, ∀ m ≥ N,
      TendstoUniformlyOn (fun n z => ∏ j ∈ range n, (1 + u (j + m) z))
        (fun z => Complex.exp (∑' j, Complex.log (1 + u (j + m) z))) atTop K ∧
      ∀ z ∈ K,
        (∀ j, ‖u (j + m) z‖ ≤ 1 / 2) ∧
        Summable (fun j => ‖Complex.log (1 + u (j + m) z)‖) ∧
        HasProd (fun j => 1 + u (j + m) z)
          (Complex.exp (∑' j, Complex.log (1 + u (j + m) z))) ∧
        Complex.exp (∑' j, Complex.log (1 + u (j + m) z)) ≠ 0 ∧
        ‖Complex.exp (∑' j, Complex.log (1 + u (j + m) z)) - 1‖ ≤
          3 * ∑' j, ‖u (j + m) z‖

/-- The Euler product for absolutely summable multiplicative coefficients.
The natural-number index uses the zero extension of the positive-integer coefficients. -/
def eulerProduct : Prop :=
  ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative →
    Summable (fun n : ℕ => ‖f n‖) →
    f 0 = 0 ∧
    HasSum (fun n : ℕ => f n) (∑' n : ℕ, f n) ∧
    (∀ p : Nat.Primes, f (p.val ^ (0 : ℕ)) = 1 ∧
      Summable (fun k : ℕ => ‖f (p.val ^ k)‖)) ∧
    Summable (fun p : Nat.Primes => ‖(∑' k : ℕ, f (p.val ^ k)) - 1‖) ∧
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, f (p.val ^ k)) (∑' n : ℕ, f n)

end Specs.ShiftLimits.Classical.Series
