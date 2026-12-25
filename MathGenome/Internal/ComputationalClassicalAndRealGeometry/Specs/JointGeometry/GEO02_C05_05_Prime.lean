import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Logic.Encodable.Basic
import Mathlib.RingTheory.Polynomial.Content

namespace Specs.GEO02.GoodPrime

open Polynomial

noncomputable abbrev reduction (f : Polynomial ℤ) (p : ℕ) : Polynomial (ZMod p) :=
  f.map (Int.castRingHom (ZMod p))

def Good (f : Polynomial ℤ) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ (p : ℤ) ∣ f.leadingCoeff ∧
    (reduction f p).degree = f.degree ∧ Squarefree (reduction f p)

/-- Integer coefficients of two Bézout multipliers, in ascending degree order,
and the proposed nonzero constant on the right of the identity. -/
abbrev Certificate := List ℤ × List ℤ × ℤ

def toPolynomial (a : List ℤ) : Polynomial ℤ :=
  Polynomial.ofFn a.length fun i => a.getD i 0

/-- One more than every potentially nonzero coefficient index on either side
of the proposed identity. -/
def testLength (f : Polynomial ℤ) (w : Certificate) : ℕ :=
  f.natDegree + max w.1.length w.2.1.length + 1

def productCoeff (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ ij ∈ Finset.antidiagonal n, a ij.1 * b ij.2

def test (f : Polynomial ℤ) (w : Certificate) : Bool :=
  decide (w.2.2 ≠ 0 ∧ ∀ i : Fin (testLength f w),
    productCoeff (fun j => w.1.getD j 0) f.coeff i +
    productCoeff (fun j => w.2.1.getD j 0)
      (fun j => f.coeff (j + 1) * (j + 1 : ℕ)) i =
    if i.val = 0 then w.2.2 else 0)

def candidate (f : Polynomial ℤ) (n : ℕ) : Option Certificate :=
  (Encodable.decode n).filter (test f)

def HasCertificate (f : Polynomial ℤ) : Prop :=
  ∃ n, (candidate f n).isSome = true

/-- Search the finite codes for an integer Bézout identity, then take a prime
factor of one plus the absolute value of the product to be avoided. -/
def search (f : Polynomial ℤ) (h : HasCertificate f) : ℕ :=
  let n := Nat.find (show ∃ n, (candidate f n).isSome = true from h)
  let w := (candidate f n).get (Nat.find_spec h)
  Nat.minFac ((f.leadingCoeff * w.2.2).natAbs + 1)

def searchType := ∀ f : Polynomial ℤ, HasCertificate f → ℕ

def integerBezout : Prop :=
  ∀ f : Polynomial ℤ, Squarefree (f.map (Int.castRingHom ℚ)) →
    ∃ u v : Polynomial ℤ, ∃ c : ℤ, c ≠ 0 ∧ u * f + v * f.derivative = C c

def avoidingGood : Prop :=
  ∀ (f u v : Polynomial ℤ) (c : ℤ) (p : ℕ),
    u * f + v * f.derivative = C c → p.Prime →
    ¬ (p : ℤ) ∣ f.leadingCoeff * c → Good f p

def terminates : Prop :=
  ∀ f : Polynomial ℤ, 0 < f.natDegree → f.IsPrimitive →
    0 < f.leadingCoeff → Squarefree (f.map (Int.castRingHom ℚ)) →
    HasCertificate f

def searchExact : Prop :=
  ∀ (f : Polynomial ℤ) (h : HasCertificate f),
    f.leadingCoeff ≠ 0 → Good f (search f h)

end Specs.GEO02.GoodPrime
