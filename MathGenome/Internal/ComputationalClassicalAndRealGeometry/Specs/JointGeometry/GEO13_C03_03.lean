import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Mixed

namespace Specs.JointGeometry.GEO13_C03_03

open Specs.JointGeometry.GEO13 (basicClosedSet generatedPreordering)

universe u

/-- Strict positivity on the basic closed set is equivalent to a certificate
with constant term one. -/
def StrictPositivityIffCertificate : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R),
    (∀ x ∈ basicClosedSet g, 0 < MvPolynomial.eval x f) ↔
      ∃ p ∈ generatedPreordering g, ∃ q ∈ generatedPreordering g, p * f = 1 + q

/-- Nonnegativity on the basic closed set is equivalent to a certificate
with a positive even exponent. -/
def NonnegativityIffCertificate : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R),
    (∀ x ∈ basicClosedSet g, 0 ≤ MvPolynomial.eval x f) ↔
      ∃ p ∈ generatedPreordering g, ∃ q ∈ generatedPreordering g,
        ∃ m : ℕ, 1 ≤ m ∧ p * f = f ^ (2 * m) + q

/-- Vanishing on the basic closed set is equivalent to a certificate
with a positive even exponent. -/
def VanishingIffCertificate : Prop :=
  ∀ {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    {n k : ℕ} (g : Fin k → MvPolynomial (Fin n) R) (f : MvPolynomial (Fin n) R),
    (∀ x ∈ basicClosedSet g, MvPolynomial.eval x f = 0) ↔
      ∃ q ∈ generatedPreordering g, ∃ m : ℕ, 1 ≤ m ∧ f ^ (2 * m) + q = 0

end Specs.JointGeometry.GEO13_C03_03
