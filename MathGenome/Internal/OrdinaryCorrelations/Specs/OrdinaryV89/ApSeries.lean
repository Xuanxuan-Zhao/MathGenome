import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApComplexLimits
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.Basic

open Filter Finset

namespace Specs.OrdinaryV89.ApSeries

def logOneAddEstimate : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ‖Complex.log (1 + z) - z‖ ≤ ‖z‖ ^ 2

/-- Uniform convergence of the series of absolute values on each compact
subset, with no continuity or majorant assumption on the summands. -/
def CompactAbsoluteConvergence {X : Type*} [TopologicalSpace X]
    (U : Set X) (u : ℕ → X → ℂ) : Prop :=
  (∀ z ∈ U, Summable (fun j => ‖u j z‖)) ∧
    ∀ K ⊆ U, IsCompact K →
      TendstoUniformlyOn (fun n z => ∑ j ∈ range n, ‖u j z‖)
        (fun z => ∑' j, ‖u j z‖) atTop K

def tailProducts : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] (U : Set X) (u : ℕ → X → ℂ),
    CompactAbsoluteConvergence U u →
    ∀ K ⊆ U, IsCompact K → ∃ N : ℕ, ∀ m ≥ N,
      TendstoUniformlyOn (fun n z => ∏ j ∈ range n, (1 + u (j + m) z))
        (fun z => Complex.exp (∑' j, Complex.log (1 + u (j + m) z))) atTop K ∧
      ∀ z ∈ K,
        (∀ j, ‖u (j + m) z‖ ≤ 1 / 2) ∧
        HasProd (fun j => 1 + u (j + m) z)
          (Complex.exp (∑' j, Complex.log (1 + u (j + m) z))) ∧
        Complex.exp (∑' j, Complex.log (1 + u (j + m) z)) ≠ 0 ∧
        ‖Complex.exp (∑' j, Complex.log (1 + u (j + m) z)) - 1‖ ≤
          3 * ∑' j, ‖u (j + m) z‖

/-- With continuous factors the full product also converges uniformly on
compact subsets. Its zeros are exactly the zeros of the individual factors. -/
def fullProducts : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] (U : Set X) (u : ℕ → X → ℂ),
    CompactAbsoluteConvergence U u →
    (∀ j, ContinuousOn (u j) U) →
    (∀ K ⊆ U, IsCompact K →
      TendstoUniformlyOn (fun n z => ∏ j ∈ range n, (1 + u j z))
        (fun z => ∏' j, (1 + u j z)) atTop K) ∧
    ∀ z ∈ U, (∏' j, (1 + u j z)) = 0 ↔ ∃ j, 1 + u j z = 0

abbrev termwiseDifferentiation : Prop :=
  Specs.OrdinaryV89.ApComplexLimits.termwiseDifferentiation

/-- Arithmetic functions on positive integers are represented by their zero
extensions to the naturals. The exponent zero contributes the local unit. -/
def eulerProduct : Prop :=
  ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative →
    Summable (fun n : ℕ => ‖f n‖) →
    HasSum (fun n : ℕ => f n) (∑' n : ℕ, f n) ∧
    (∀ p : Nat.Primes, Summable (fun k : ℕ => ‖f (p.val ^ k)‖)) ∧
    Summable (fun p : Nat.Primes => ‖(∑' k : ℕ, f (p.val ^ k)) - 1‖) ∧
    HasProd (fun p : Nat.Primes => ∑' k : ℕ, f (p.val ^ k)) (∑' n : ℕ, f n)

/-- Absolute summability over all nonconstant prime-power terms implies
absolute summability over the positive integers. -/
def summableOfPrimePowers : Prop :=
  ∀ f : ArithmeticFunction ℂ, f.IsMultiplicative →
    Summable (fun pk : Nat.Primes × ℕ => ‖f (pk.1.val ^ (pk.2 + 1))‖) →
    Summable (fun n : ℕ => ‖f n‖)

def geometricEulerProduct : Prop :=
  ∀ f : ℕ →*₀ ℂ, Summable (fun n : ℕ => ‖f n‖) →
    (∀ p : Nat.Primes,
      ‖f p.val‖ < 1 ∧ HasSum (fun k : ℕ => f (p.val ^ k)) (1 - f p.val)⁻¹) ∧
    HasProd (fun p : Nat.Primes => (1 - f p.val)⁻¹) (∑' n : ℕ, f n)

end Specs.OrdinaryV89.ApSeries
