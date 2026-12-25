import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SignCertDefs
import Mathlib.Data.Fintype.Pi

/-! The bounded certificate data and coefficient templates of GEO13-D03-01. -/

namespace Specs.JointGeometry.GEO13_D03_Templates

open MvPolynomial
open scoped BigOperators

universe u v

/-- The GEO-13 bound controls the monoid exponents and the degrees of the
constituent polynomials. The GEO-02 bound on displayed term degrees is
`GEO02.SignCertificateData.TermDegreesLE`. -/
def SizeLE {R : Type v} [CommSemiring R] {n ng nh nu nf : ℕ}
    (c : GEO02.SignCertificateData R n ng nh nu nf)
    (B : ℕ) : Prop :=
  (∀ j, c.strictExponent j ≤ B) ∧
  (∀ k, c.nonzeroExponent k ≤ B) ∧
  (∀ s t, (c.square s t).totalDegree ≤ B) ∧
  (∀ l, (c.multiplier l).totalDegree ≤ B)

def HasBoundedCertificate {A : Type u} {R : Type v} [CommRing A] [CommRing R]
    {n ng nh nu nf : ℕ}
    (S : GEO02.SignSystem A n ng nh nu nf) (φ : A →+* R) (B : ℕ) : Prop :=
  ∃ c : GEO02.SignCertificateData R n ng nh nu nf, c.IsCertificate S φ ∧ SizeLE c B

/-- Exponent tuples of total degree at most `B`. Each coordinate is at most
`B`, so enumeration can filter a finite product. -/
abbrev BoundedMonomial (n B : ℕ) :=
  {e : Fin n → Fin (B + 1) // (∑ i, (e i : ℕ)) ≤ B}

instance (n B : ℕ) : Fintype (BoundedMonomial n B) :=
  Fintype.subtype (Finset.univ.filter fun e : Fin n → Fin (B + 1) =>
    (∑ i, (e i : ℕ)) ≤ B) (by intro e; simp)

/-- Convert a bounded monomial to the exponent representation of `MvPolynomial`. -/
def exponent {n B : ℕ} (e : BoundedMonomial n B) : Fin n →₀ ℕ where
  support := Finset.univ.filter fun i => (e.val i : ℕ) ≠ 0
  toFun i := e.val i
  mem_support_toFun i := by simp

/-- One slot per monomial, with zero coefficients allowed. -/
abbrev CoefficientArray (A : Type u) (n B : ℕ) :=
  BoundedMonomial n B → A

/-- Interpret an array as a polynomial in the original variables. -/
noncomputable def polynomialOfCoefficients {A : Type u} [CommSemiring A] {n B : ℕ}
    (a : CoefficientArray A n B) : MvPolynomial (Fin n) A :=
  ∑ e, monomial (exponent e) (a e)

/-- Read off the coefficients at the bounded monomials. -/
noncomputable def coefficientsOfPolynomial {A : Type u} [CommSemiring A] {n : ℕ}
    (p : MvPolynomial (Fin n) A) (B : ℕ) : CoefficientArray A n B :=
  fun e => p.coeff (exponent e)

/-- Evaluate the coefficient polynomials in the parameter variables,
leaving the original variables formal. -/
noncomputable def specializePolynomial {A : Type u} {R : Type v} [CommSemiring A] [CommSemiring R]
    {m n B : ℕ}
    (φ : A →+* R) (x : Fin m → R)
    (a : CoefficientArray (MvPolynomial (Fin m) A) n B) : MvPolynomial (Fin n) R :=
  polynomialOfCoefficients (fun e => eval₂ φ x (a e))

def totalDegree_polynomialOfCoefficients_le : Prop :=
  ∀ {A : Type u} [CommSemiring A] {n B : ℕ} (a : CoefficientArray A n B),
    (polynomialOfCoefficients a).totalDegree ≤ B

def coefficientsOfPolynomial_polynomialOfCoefficients : Prop :=
  ∀ {A : Type u} [CommSemiring A] {n B : ℕ} (a : CoefficientArray A n B),
    coefficientsOfPolynomial (polynomialOfCoefficients a) B = a

def polynomialOfCoefficients_coefficientsOfPolynomial : Prop :=
  ∀ {A : Type u} [CommSemiring A] {n B : ℕ} (p : MvPolynomial (Fin n) A),
    p.totalDegree ≤ B → polynomialOfCoefficients (coefficientsOfPolynomial p B) = p

def polynomialOfCoefficients_zero : Prop :=
  ∀ {A : Type u} [CommSemiring A] {n B : ℕ},
    polynomialOfCoefficients (0 : CoefficientArray A n B) = 0

def map_polynomialOfCoefficients : Prop :=
  ∀ {A : Type u} {R : Type v} [CommSemiring A] [CommSemiring R] {n B : ℕ}
    (φ : A →+* R) (a : CoefficientArray A n B),
    MvPolynomial.map φ (polynomialOfCoefficients a) =
      polynomialOfCoefficients (fun e => φ (a e))

def map_eval₂Hom_polynomialOfCoefficients : Prop :=
  ∀ {A : Type u} {R : Type v} [CommSemiring A] [CommSemiring R] {m n B : ℕ}
    (φ : A →+* R) (x : Fin m → R)
    (a : CoefficientArray (MvPolynomial (Fin m) A) n B),
    MvPolynomial.map (eval₂Hom φ x) (polynomialOfCoefficients a) = specializePolynomial φ x a

def SizeLEType :=
  ∀ {R : Type v} [CommSemiring R] {n ng nh nu nf : ℕ},
    GEO02.SignCertificateData R n ng nh nu nf → ℕ → Prop

def HasBoundedCertificateType :=
  ∀ {A : Type u} {R : Type v} [CommRing A] [CommRing R] {n ng nh nu nf : ℕ},
    GEO02.SignSystem A n ng nh nu nf → (A →+* R) → ℕ → Prop

def BoundedMonomialType :=
  ℕ → ℕ → Type

def exponentType :=
  ∀ {n B : ℕ}, BoundedMonomial n B → (Fin n →₀ ℕ)

def CoefficientArrayType :=
  Type u → ℕ → ℕ → Type u

def polynomialOfCoefficientsType :=
  ∀ {A : Type u} [CommSemiring A] {n B : ℕ}, CoefficientArray A n B → MvPolynomial (Fin n) A

def coefficientsOfPolynomialType :=
  ∀ {A : Type u} [CommSemiring A] {n : ℕ}, MvPolynomial (Fin n) A → (B : ℕ) → CoefficientArray A n B

def specializePolynomialType :=
  ∀ {A : Type u} {R : Type v} [CommSemiring A] [CommSemiring R] {m n B : ℕ},
    (A →+* R) → (Fin m → R) → CoefficientArray (MvPolynomial (Fin m) A) n B → MvPolynomial (Fin n) R

end Specs.JointGeometry.GEO13_D03_Templates
