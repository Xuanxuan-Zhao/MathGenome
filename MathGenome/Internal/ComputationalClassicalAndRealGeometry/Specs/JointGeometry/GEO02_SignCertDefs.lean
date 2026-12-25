import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Cones
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite sign systems and the displayed certificates of GEO-02 (6.3). -/

namespace Specs.JointGeometry.GEO02

open MvPolynomial
open scoped BigOperators

noncomputable section

universe u v

/-- The four lists of polynomials in a finite sign system. -/
structure SignSystem (K : Type u) [CommSemiring K] (n ng nh nu nf : ℕ) where
  weak : Fin ng → MvPolynomial (Fin n) K
  strict : Fin nh → MvPolynomial (Fin n) K
  nonzero : Fin nu → MvPolynomial (Fin n) K
  equalities : Fin nf → MvPolynomial (Fin n) K

def SignSystemType := ∀ (K : Type u) [CommSemiring K], ℕ → ℕ → ℕ → ℕ → ℕ → Type u

def SignSystemValue : SignSystemType := @SignSystem

variable {K : Type u} {L : Type v}

def SignSystem.mapType :=
  ∀ {K : Type u} {L : Type v} [CommRing K] [CommRing L] {n ng nh nu nf : ℕ},
    (K →+* L) → SignSystem K n ng nh nu nf → SignSystem L n ng nh nu nf

/-- Extend the coefficients in each input list. -/
def SignSystem.map [CommRing K] [CommRing L] {n ng nh nu nf : ℕ} (φ : K →+* L)
    (S : SignSystem K n ng nh nu nf) : SignSystem L n ng nh nu nf where
  weak i := MvPolynomial.map φ (S.weak i)
  strict j := MvPolynomial.map φ (S.strict j)
  nonzero k := MvPolynomial.map φ (S.nonzero k)
  equalities l := MvPolynomial.map φ (S.equalities l)

def SignSystem.IsSolutionType :=
  ∀ {K : Type u} {L : Type v} [CommRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    {n ng nh nu nf : ℕ}, SignSystem K n ng nh nu nf → (K →+* L) → (Fin n → L) → Prop

/-- The input signs hold at a point after applying the coefficient map. -/
def SignSystem.IsSolution [CommRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L] {n ng nh nu nf : ℕ}
    (S : SignSystem K n ng nh nu nf) (φ : K →+* L) (x : Fin n → L) : Prop :=
  (∀ i, 0 ≤ eval₂ φ x (S.weak i)) ∧
  (∀ j, 0 < eval₂ φ x (S.strict j)) ∧
  (∀ k, eval₂ φ x (S.nonzero k) ≠ 0) ∧
  (∀ l, eval₂ φ x (S.equalities l) = 0)

def SignSystem.FeasibleType :=
  ∀ {K : Type u} {L : Type v} [CommRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    {n ng nh nu nf : ℕ}, SignSystem K n ng nh nu nf → (K →+* L) → Prop

/-- Feasibility in the ordered target field for the indicated coefficient map. -/
def SignSystem.Feasible [CommRing K] [Field L] [LinearOrder L] [IsStrictOrderedRing L] {n ng nh nu nf : ℕ}
    (S : SignSystem K n ng nh nu nf) (φ : K →+* L) : Prop :=
  ∃ x : Fin n → L, S.IsSolution φ x

def SignSystem.preorderingGeneratorsType :=
  ∀ {K : Type u} [CommSemiring K] {n ng nh nu nf : ℕ},
    SignSystem K n ng nh nu nf → (Fin (ng + nh) → MvPolynomial (Fin n) K)

/-- Concatenate the weak and strict generator lists in that order. -/
def SignSystem.preorderingGenerators [CommSemiring K] {n ng nh nu nf : ℕ} (S : SignSystem K n ng nh nu nf) :
    Fin (ng + nh) → MvPolynomial (Fin n) K :=
  Fin.append S.weak S.strict

def SignSystem.squarefreeProductType :=
  ∀ {K : Type u} [CommRing K] {n ng nh nu nf : ℕ},
    SignSystem K n ng nh nu nf → Finset (Fin (ng + nh)) → MvPolynomial (Fin n) K

/-- The generator exponents are the indicator of the given subset. -/
def SignSystem.squarefreeProduct [CommRing K] {n ng nh nu nf : ℕ} (S : SignSystem K n ng nh nu nf)
    (s : Finset (Fin (ng + nh))) : MvPolynomial (Fin n) K :=
  ∏ i ∈ s, S.preorderingGenerators i

/-- The displayed data, with a finite indexed list of squared polynomials per subset. -/
structure SignCertificateData (L : Type v) [CommSemiring L] (n ng nh nu nf : ℕ) where
  strictExponent : Fin nh → ℕ
  nonzeroExponent : Fin nu → ℕ
  squareCount : Finset (Fin (ng + nh)) → ℕ
  square : (s : Finset (Fin (ng + nh))) → Fin (squareCount s) → MvPolynomial (Fin n) L
  multiplier : Fin nf → MvPolynomial (Fin n) L

def SignCertificateDataType := ∀ (L : Type v) [CommSemiring L], ℕ → ℕ → ℕ → ℕ → ℕ → Type v

def SignCertificateDataValue : SignCertificateDataType := @SignCertificateData

def SignCertificateData.monoidProductType :=
  ∀ {L : Type v} [CommRing L] {n ng nh nu nf : ℕ},
    SignCertificateData L n ng nh nu nf → SignSystem L n ng nh nu nf →
      MvPolynomial (Fin n) L

/-- The first term of (6.3), with the even powers of the strict and nonzero generators. -/
def SignCertificateData.monoidProduct [CommRing L] {n ng nh nu nf : ℕ} (c : SignCertificateData L n ng nh nu nf)
    (S : SignSystem L n ng nh nu nf) : MvPolynomial (Fin n) L :=
  (∏ j, S.strict j ^ (2 * c.strictExponent j)) *
    (∏ k, S.nonzero k ^ (2 * c.nonzeroExponent k))

def SignCertificateData.preorderingTermType :=
  ∀ {L : Type v} [CommRing L] {n ng nh nu nf : ℕ},
    SignCertificateData L n ng nh nu nf → SignSystem L n ng nh nu nf →
      MvPolynomial (Fin n) L

/-- The displayed preordering term of (6.3). -/
def SignCertificateData.preorderingTerm [CommRing L] {n ng nh nu nf : ℕ} (c : SignCertificateData L n ng nh nu nf)
    (S : SignSystem L n ng nh nu nf) : MvPolynomial (Fin n) L :=
  ∑ s : Finset (Fin (ng + nh)), (∑ t : Fin (c.squareCount s), c.square s t ^ 2) *
    S.squarefreeProduct s

def SignCertificateData.equalitySummandType :=
  ∀ {L : Type v} [CommRing L] {n ng nh nu nf : ℕ},
    SignCertificateData L n ng nh nu nf → SignSystem L n ng nh nu nf →
      Fin nf → MvPolynomial (Fin n) L

/-- An individual equality summand of (6.3). -/
def SignCertificateData.equalitySummand [CommRing L] {n ng nh nu nf : ℕ} (c : SignCertificateData L n ng nh nu nf)
    (S : SignSystem L n ng nh nu nf) (l : Fin nf) : MvPolynomial (Fin n) L :=
  c.multiplier l * S.equalities l

def SignCertificateData.IsCertificateType :=
  ∀ {K : Type u} {L : Type v} [CommRing K] [CommRing L] {n ng nh nu nf : ℕ},
    SignCertificateData L n ng nh nu nf → SignSystem K n ng nh nu nf → (K →+* L) → Prop

/-- The coefficient identity (6.3) over the certificate coefficients. -/
def SignCertificateData.IsCertificate [CommRing K] [CommRing L] {n ng nh nu nf : ℕ}
    (c : SignCertificateData L n ng nh nu nf) (S : SignSystem K n ng nh nu nf)
    (φ : K →+* L) : Prop :=
  let S' := S.map φ
  c.monoidProduct S' + c.preorderingTerm S' + (∑ l, c.equalitySummand S' l) = 0

def SignCertificateType :=
  ∀ {K : Type u} {L : Type v} [CommRing K] [CommRing L] {n ng nh nu nf : ℕ},
    SignSystem K n ng nh nu nf → (K →+* L) → Type v

/-- Displayed data together with the polynomial identity they certify. -/
def SignCertificate [CommRing K] [CommRing L] {n ng nh nu nf : ℕ} (S : SignSystem K n ng nh nu nf)
    (φ : K →+* L) : Type v :=
  {c : SignCertificateData L n ng nh nu nf // c.IsCertificate S φ}

def SignCertificateData.TermDegreesLEType :=
  ∀ {K : Type u} {L : Type v} [CommRing K] [CommRing L] {n ng nh nu nf : ℕ},
    SignCertificateData L n ng nh nu nf → SignSystem K n ng nh nu nf →
      (K →+* L) → ℕ → Prop

/-- Bound each displayed term individually, with zero polynomials allowed at any bound. -/
def SignCertificateData.TermDegreesLE [CommRing K] [CommRing L] {n ng nh nu nf : ℕ}
    (c : SignCertificateData L n ng nh nu nf) (S : SignSystem K n ng nh nu nf)
    (φ : K →+* L) (B : ℕ) : Prop :=
  let S' := S.map φ
  (c.monoidProduct S').totalDegree ≤ B ∧
  (∀ (s : Finset (Fin (ng + nh))) (t : Fin (c.squareCount s)),
    (c.square s t ^ 2 * S'.squarefreeProduct s).totalDegree ≤ B) ∧
  (∀ l, (c.equalitySummand S' l).totalDegree ≤ B)

def SignCertificateData.preorderingTerm_mem_generatedPreordering : Prop :=
  ∀ {L : Type v} [CommRing L] {n ng nh nu nf : ℕ}
    (c : SignCertificateData L n ng nh nu nf) (S : SignSystem L n ng nh nu nf),
    c.preorderingTerm S ∈ GEO13.generatedPreordering S.preorderingGenerators

end

end Specs.JointGeometry.GEO02
