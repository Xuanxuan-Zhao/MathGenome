import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingWeight
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter MeasureTheory OrdinaryV89
open CodingWeightSpec (DivisorLaw Cutoff valuation)

namespace ComplexShiftLimits.Companion.DivisorWeightsSpec

noncomputable section

def divisorLawType := Type
def divisorLawValue : divisorLawType := DivisorLaw

def valuationType := Nat.Primes → ProfiniteInt → WithTop ℤ
def valuationValue : valuationType :=
  fun p z => LocalUniformity.Compatible.valuation p.val (z p)

def cutoffType := Finset Nat.Primes → Type
def cutoffValue : cutoffType := Cutoff

def usesPrimesType := DivisorLaw → Finset Nat.Primes → Prop
def usesPrimesValue : usesPrimesType :=
  fun π P => ∀ a ∈ π.mass.support, ∀ p : Nat.Primes, p.val ∣ (a : ℕ) → p ∈ P

def primesAboveType := Finset Nat.Primes → ℕ → Prop
def primesAboveValue : primesAboveType :=
  fun P R => ∀ p ∈ P, R < p.val

def primesEscapeType := (ℕ → Finset Nat.Primes) → Prop
def primesEscapeValue : primesEscapeType :=
  fun P => ∀ R : ℕ, ∀ᶠ j in atTop, ∀ p ∈ P j, R < p.val

def quotientType := ℕ+ → ProfiniteInt → ProfiniteInt
def quotientValue : quotientType :=
  fun a => Function.invFun (fun z => ((a : ℕ) : ProfiniteInt) * z)

def weightType :=
  ∀ {P : Finset Nat.Primes}, DivisorLaw → Cutoff P → ProfiniteInt → ℝ

def weightValue : weightType := by
  classical
  exact fun {_} π w z => ∑ a ∈ π.mass.support,
    if ProfiniteInt.Divides (a : ℕ) z then
      ((a : ℕ) : ℝ) * π.mass a * w.toFun (quotientValue a z)
    else 0

def dividesIffStatement : Prop :=
  ∀ (a : ℕ+) (z : ProfiniteInt), ProfiniteInt.Divides (a : ℕ) z ↔
    ∃ x : ProfiniteInt, ((a : ℕ) : ProfiniteInt) * x = z

def quotientMulStatement : Prop :=
  ∀ (a : ℕ+) (x : ProfiniteInt), quotientValue a (((a : ℕ) : ProfiniteInt) * x) = x

def mulQuotientStatement : Prop :=
  ∀ (a : ℕ+) (z : ProfiniteInt), ProfiniteInt.Divides (a : ℕ) z →
    ((a : ℕ) : ProfiniteInt) * quotientValue a z = z

def measurableQuotientStatement : Prop :=
  ∀ a : ℕ+, Measurable (quotientValue a)

def emptyPrimesStatement : Prop :=
  primesEscapeValue (fun _ => ∅) ∧
    ∃ (π : DivisorLaw) (w : Cutoff ∅),
      π.mass = Finsupp.single 1 1 ∧ usesPrimesValue π ∅ ∧
        (∀ z, w.toFun z = 1) ∧ ∀ z, weightValue π w z = 1

end

end ComplexShiftLimits.Companion.DivisorWeightsSpec
