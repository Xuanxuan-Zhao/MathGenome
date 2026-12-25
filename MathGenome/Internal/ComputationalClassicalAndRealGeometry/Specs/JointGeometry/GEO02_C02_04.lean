import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs

/-! # Buchberger's criterion -/

universe u v

namespace Specs.JointGeometry.Groebner

open _root_.JointGeometry.Groebner (DivisionState)



/-- A finite monic list is a Gröbner basis of its span exactly when every
critical polynomial has a representation strictly below the pair's lcm. -/
def buchbergerIffBoundedPairsType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K)),
    (∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1) →
      (isGroebnerBasisValue m (Ideal.span {g : (MvPolynomial (Fin n) K) | g ∈ G}) G ↔
        ∀ i j : Fin G.length, ∃ q, isBoundedPairRepresentationValue m G (G.get i) (G.get j) q)

/-- Equivalently, every complete ordered division of a critical polynomial
by the list gives remainder zero. -/
def buchbergerIffZeroRemaindersType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n)) (G : List (MvPolynomial (Fin n) K)),
    (∀ i : Fin G.length, m.leadingCoeff (G.get i) = 1) →
      (isGroebnerBasisValue m (Ideal.span {g : (MvPolynomial (Fin n) K) | g ∈ G}) G ↔
        ∀ (i j : Fin G.length) (states : List (DivisionState (MvPolynomial (Fin n) K) G.length))
          (q : Fin G.length → (MvPolynomial (Fin n) K)) (r : (MvPolynomial (Fin n) K)),
          isDivisionTraceValue m G (criticalPolynomialValue m (G.get i) (G.get j))
            states q r → r = 0)

end Specs.JointGeometry.Groebner
