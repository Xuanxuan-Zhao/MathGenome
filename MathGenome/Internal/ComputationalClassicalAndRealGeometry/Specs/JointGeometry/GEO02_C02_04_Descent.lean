import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs

namespace Specs.JointGeometry.Groebner

open MvPolynomial
open scoped BigOperators

universe u v

/-- A sum of monomial multiples whose top exponent exceeds the leader of the
sum can be replaced by one using only exponents below that top exponent.
The new summands are indexed by the supports of the new multipliers. -/
def monomialRepresentationDescentType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (G : List (MvPolynomial (Fin n) K)),
    (∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1) →
    (∀ i j : Fin G.length, i ≠ j → ∃ q, isBoundedPairRepresentationValue m G (G.get i) (G.get j) q) →
    ∀ (k : ℕ) (g : Fin k → Fin G.length) (a : Fin k → Fin n →₀ ℕ) (c : Fin k → K)
      (f : MvPolynomial (Fin n) K) (T : Fin n →₀ ℕ),
      f ≠ 0 →
      f = ∑ i, monomial (a i) (c i) * G.get (g i) →
      (∀ i, m.toSyn (a i + m.degree (G.get (g i))) ≤ m.toSyn T) →
      m.toSyn (m.degree f) < m.toSyn T →
      ∃ q : Fin G.length → MvPolynomial (Fin n) K,
        f = ∑ i, q i * G.get i ∧
        f = ∑ i, ∑ b ∈ (q i).support, monomial b ((q i).coeff b) * G.get i ∧
        ∀ i, ∀ b ∈ (q i).support, m.toSyn (b + m.degree (G.get i)) < m.toSyn T

end Specs.JointGeometry.Groebner
