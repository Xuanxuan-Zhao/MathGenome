import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BinomialPhases
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.LiveModulus
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.GroupTheory.OrderOfElement

open scoped BigOperators

namespace ComplexShiftLimits.MaskExtremalSpec

open Polynomial TopCoordinatesSpec

/-- The positive integers prime to (p), listed in increasing order from index zero. -/
def primeUnitIndex (p : Nat.Primes) (i : ℕ) : ℕ :=
  p.val * (i / (p.val - 1)) + i % (p.val - 1) + 1

/-- The sum of the counts of complete unit periods. Index (j) represents (s=j+1)
in the source. Terms with (j>k) vanish. -/
def maskPrimeWeight (p : Nat.Primes) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (k + 1), k / (p.val ^ j * (p.val - 1))

/-- The source's extremal integer-valued polynomial (R_p). -/
noncomputable def maskExtremalPolynomial (p : Nat.Primes) (k : ℕ) : ℝ[X] :=
  C (((p.val : ℝ) ^ maskPrimeWeight p k)⁻¹) *
    ∏ i ∈ Finset.range k, (X - C (primeUnitIndex p i : ℝ))

/-- The integer-indexed circle phase obtained by exponentiating (2pi R_p). -/
noncomputable def maskExtremalPhase (p : Nat.Primes) (k : ℕ) : ShiftSpec.Path Circle :=
  fun x => Circle.exp (2 * Real.pi * (maskExtremalPolynomial p k).eval (x : ℝ))

abbrev primeUnitIndexType := type_of% @primeUnitIndex
abbrev maskPrimeWeightType := type_of% @maskPrimeWeight
abbrev maskExtremalPolynomialType := type_of% @maskExtremalPolynomial
abbrev maskExtremalPhaseType := type_of% @maskExtremalPhase

def maskExtremalIntegralStatement : Prop :=
  ∀ (p : Nat.Primes) (k : ℕ) (x : ℤ), ¬ (p.val : ℤ) ∣ x →
    ∃ z : ℤ, (maskExtremalPolynomial p k).eval (x : ℝ) = (z : ℝ)

def maskExtremalOrderStatement : Prop :=
  ∀ (p : Nat.Primes) (k : ℕ),
    (maskExtremalPolynomial p k).natDegree = k ∧
    IsPhasePolynomial k (maskExtremalPhase p k) ∧
    orderOf (leadingDifference k (maskExtremalPhase p k)) =
      p.val ^ (maskPrimeWeight p k - k.factorial.factorization p.val)

def maskExtremalLiveStatement : Prop :=
  ∀ (B : Set Nat.Primes) (k : ℕ) (q : ℕ+) (p : Nat.Primes),
    p.val ∣ (LiveModulusSpec.liveModulus B k q : ℕ) →
    ∀ x : ℤ, (x : ZMod (LiveModulusSpec.liveModulus B k q : ℕ)) ∈
      LiveModulusSpec.liveResidues B k q →
      maskExtremalPhase p k x = 1

end ComplexShiftLimits.MaskExtremalSpec
