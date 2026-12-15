import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.PNat.Defs

open MeasureTheory

namespace OrdinaryV89.CodingWeightSpec

noncomputable section

/-- A finite real probability mass function on the positive integers. -/
structure DivisorLaw where
  mass : ℕ+ →₀ ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a ∈ mass.support, mass a = 1

/-- The valuation at a prime, with value infinity at a zero coordinate. -/
def valuation (p : Nat.Primes) (z : ProfiniteInt) : WithTop ℤ :=
  LocalUniformity.Compatible.valuation p.val (z p)

/-- A bounded measurable cutoff depending only on the valuations at the indicated primes. -/
structure Cutoff (primes : Finset Nat.Primes) where
  toFun : ProfiniteInt → ℝ
  measurable : Measurable toFun
  bounds : ∀ z, toFun z ∈ Set.Icc (0 : ℝ) 1
  dependsOn : ∀ z t, (∀ p ∈ primes, valuation p z = valuation p t) → toFun z = toFun t

/-- All prime factors of divisors of positive mass lie in the indicated prime set. -/
def DivisorLaw.usesPrimes (π : DivisorLaw) (primes : Finset Nat.Primes) : Prop :=
  ∀ a ∈ π.mass.support, ∀ p : Nat.Primes, p.val ∣ (a : ℕ) → p ∈ primes

/-- A strict lower bound on the primes, including the vacuous bound for the empty set. -/
def primesAbove (primes : Finset Nat.Primes) (bound : ℕ) : Prop :=
  ∀ p ∈ primes, bound < p.val

/-- A total extension of division by a positive integer from its image. -/
def quotient (a : ℕ+) : ProfiniteInt → ProfiniteInt :=
  Function.invFun fun z => ((a : ℕ) : ProfiniteInt) * z

/-- The shared formula for the initial, intermediate and final coding weights.
The application hypotheses use `π.usesPrimes primes`. -/
def weight {primes : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff primes)
    (z : ProfiniteInt) : ℝ := by
  classical
  exact ∑ a ∈ π.mass.support,
    if ProfiniteInt.Divides (a : ℕ) z then ((a : ℕ) : ℝ) * π.mass a * w.toFun (quotient a z)
    else 0

def divisorLawType := Type
def divisorLawValue : divisorLawType := DivisorLaw
def valuationType := Nat.Primes → ProfiniteInt → WithTop ℤ
def cutoffType := Finset Nat.Primes → Type
def cutoffValue : cutoffType := Cutoff
def usesPrimesType := DivisorLaw → Finset Nat.Primes → Prop
def primesAboveType := Finset Nat.Primes → ℕ → Prop
def quotientType := ℕ+ → ProfiniteInt → ProfiniteInt
def weightType :=
  ∀ {primes : Finset Nat.Primes}, DivisorLaw → Cutoff primes → ProfiniteInt → ℝ

def dividesIffStatement : Prop :=
  ∀ (a : ℕ+) (z : ProfiniteInt), ProfiniteInt.Divides (a : ℕ) z ↔
    ∃ x : ProfiniteInt, ((a : ℕ) : ProfiniteInt) * x = z

def quotientMulStatement : Prop :=
  ∀ (a : ℕ+) (z : ProfiniteInt), quotient a (((a : ℕ) : ProfiniteInt) * z) = z

def mulQuotientStatement : Prop :=
  ∀ (a : ℕ+) (z : ProfiniteInt), ProfiniteInt.Divides (a : ℕ) z →
    ((a : ℕ) : ProfiniteInt) * quotient a z = z

def measurableQuotientStatement : Prop :=
  ∀ a : ℕ+, Measurable (quotient a)

def measurableWeightStatement : Prop :=
  ∀ {primes : Finset Nat.Primes} (π : DivisorLaw) (w : Cutoff primes), Measurable (weight π w)

def emptyPrimesStatement : Prop :=
  (∀ bound, primesAbove ∅ bound) ∧
    ∃ (π : DivisorLaw) (w : Cutoff ∅),
      π.mass = Finsupp.single 1 1 ∧ π.usesPrimes ∅ ∧
      (∀ z, w.toFun z = 1) ∧ ∀ z, weight π w z = 1

end

end OrdinaryV89.CodingWeightSpec
