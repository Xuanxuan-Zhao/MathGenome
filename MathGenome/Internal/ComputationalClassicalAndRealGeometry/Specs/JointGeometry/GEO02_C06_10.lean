import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SignCertDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_06

namespace Specs.JointGeometry.GEO02_C06_10

open _root_.JointGeometry (Exponent)
open _root_.JointGeometry.Specs (RealAlgebraic IsolatesRoot)
open Specs.JointGeometry.GEO02 (SignSystem SignCertificateData)
open scoped BigOperators

/-- A finite list of monomials. Repeated exponents are added in the denotation. -/
abbrev PolynomialCode (A : Type) (n : ℕ) := List (Exponent n × A)

structure SystemCode (n ng nh nu nf : ℕ) where
  weak : Fin ng → PolynomialCode ℚ n
  strict : Fin nh → PolynomialCode ℚ n
  nonzero : Fin nu → PolynomialCode ℚ n
  equalities : Fin nf → PolynomialCode ℚ n

/-- Natural numbers and subsets enforce the exponent and generator restrictions.
Omitted summands are represented by empty lists of squares. -/
structure CertificateCode (A : Type) (n ng nh nu nf : ℕ) where
  strictExponent : Fin nh → ℕ
  nonzeroExponent : Fin nu → ℕ
  squares : Finset (Fin (ng + nh)) → List (PolynomialCode A n)
  multiplier : Fin nf → PolynomialCode A n

/-- Coefficients of a univariate rational polynomial, in ascending degree, and
the two rational endpoints of its open isolating interval. -/
abbrev AlgebraicCoefficientCode := List ℚ × (ℚ × ℚ)

noncomputable def algebraicPolynomial (a : AlgebraicCoefficientCode) : Polynomial ℚ :=
  _root_.JointGeometry.GEO02_C05_06_Candidates.Specs.decode a.1

def AlgebraicRepresents (a : AlgebraicCoefficientCode) (x : RealAlgebraic) : Prop :=
  let p := algebraicPolynomial a
  let r := p.map (Rat.castHom ℝ)
  Squarefree p ∧ 0 < p.natDegree ∧ IsolatesRoot r a.2.1 a.2.2 ∧
    (a.2.1 : ℝ) < (x : ℝ) ∧ (x : ℝ) < (a.2.2 : ℝ) ∧ r.eval (x : ℝ) = 0

noncomputable def algebraicDecode (a : AlgebraicCoefficientCode) : Option RealAlgebraic := by
  classical
  exact if h : ∃ x, AlgebraicRepresents a x then some h.choose else none

noncomputable def PolynomialCode.denote {A L : Type} [CommRing L] {n : ℕ}
    (decode : A → Option L) (p : PolynomialCode A n) : MvPolynomial (Fin n) L :=
  (p.map fun (e, a) => MvPolynomial.monomial (Exponent.toFinsupp e) ((decode a).getD 0)).sum

noncomputable def SystemCode.denote {n ng nh nu nf : ℕ}
    (s : SystemCode n ng nh nu nf) : SignSystem ℚ n ng nh nu nf :=
  ⟨fun i => PolynomialCode.denote some (s.weak i),
   fun j => PolynomialCode.denote some (s.strict j),
   fun k => PolynomialCode.denote some (s.nonzero k),
   fun l => PolynomialCode.denote some (s.equalities l)⟩

def PolynomialCode.Valid {A L : Type} {n : ℕ} (decode : A → Option L) (p : PolynomialCode A n) : Prop :=
  ∀ t ∈ p, (decode t.2).isSome

def CertificateCode.Valid {A L : Type} {n ng nh nu nf : ℕ} (decode : A → Option L)
    (c : CertificateCode A n ng nh nu nf) : Prop :=
  (∀ s, ∀ p ∈ c.squares s, PolynomialCode.Valid decode p) ∧
  (∀ l, PolynomialCode.Valid decode (c.multiplier l))

noncomputable def CertificateCode.denote {A L : Type} [CommRing L] {n ng nh nu nf : ℕ}
    (decode : A → Option L) (c : CertificateCode A n ng nh nu nf) :
    SignCertificateData L n ng nh nu nf where
  strictExponent := c.strictExponent
  nonzeroExponent := c.nonzeroExponent
  squareCount s := (c.squares s).length
  square s t := PolynomialCode.denote decode ((c.squares s).get t)
  multiplier l := PolynomialCode.denote decode (c.multiplier l)

def CertificateCode.Correct {A L : Type} [CommRing L] {n ng nh nu nf : ℕ}
    (decode : A → Option L) (φ : ℚ →+* L) (c : CertificateCode A n ng nh nu nf)
    (s : SystemCode n ng nh nu nf) : Prop :=
  c.Valid decode ∧ (c.denote decode).IsCertificate s.denote φ

def RationalChecker :=
  ∀ {n ng nh nu nf : ℕ}, SystemCode n ng nh nu nf → CertificateCode ℚ n ng nh nu nf → Bool

def AlgebraicChecker :=
  ∀ {n ng nh nu nf : ℕ}, SystemCode n ng nh nu nf →
    CertificateCode AlgebraicCoefficientCode n ng nh nu nf → Bool

def RationalVerification (check : RationalChecker) : Prop :=
  ∀ {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf) (c : CertificateCode ℚ n ng nh nu nf),
    (check s c = true ↔ c.Correct some (RingHom.id ℚ) s) ∧
    (check s c = true → ¬ s.denote.Feasible (Rat.castHom ℝ))

def AlgebraicVerification (check : AlgebraicChecker) : Prop :=
  ∀ {n ng nh nu nf : ℕ} (s : SystemCode n ng nh nu nf)
    (c : CertificateCode AlgebraicCoefficientCode n ng nh nu nf),
    (check s c = true ↔ c.Correct algebraicDecode (Rat.castHom RealAlgebraic) s) ∧
    (check s c = true → ¬ s.denote.Feasible (Rat.castHom ℝ))

def AlgebraicCodeCoverage : Prop :=
  ∀ x : RealAlgebraic, ∃ a : AlgebraicCoefficientCode, algebraicDecode a = some x

def RationalAlgorithm : Prop := ∃ check : RationalChecker, RationalVerification check

def AlgebraicAlgorithm : Prop := (∃ check : AlgebraicChecker, AlgebraicVerification check) ∧
  AlgebraicCodeCoverage

end Specs.JointGeometry.GEO02_C06_10
