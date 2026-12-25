import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.RingTheory.Ideal.Quotient.Defs

/-! # Leading ideals, standard representations, and normal forms -/

universe u v

namespace Specs.JointGeometry.Groebner

open _root_.JointGeometry.Groebner (DivisionState)



/-- The leading-ideal criterion is equivalent to vanishing in every complete
ordered division trace of every element of the ideal. -/
def isGroebnerBasisIffZeroRemainderType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (G : List (MvPolynomial (Fin n) K)), (∀ g ∈ G, g ≠ 0 ∧ g ∈ I) →
    (isGroebnerBasisValue m I G ↔
      ∀ f ∈ I, ∀ (states : List (DivisionState (MvPolynomial (Fin n) K) G.length))
        (q : Fin G.length → (MvPolynomial (Fin n) K)) (r : (MvPolynomial (Fin n) K)),
        isDivisionTraceValue m G f states q r → r = 0)

/-- The leading-ideal criterion is equivalent to bounded representations
of all nonzero elements of the ideal. -/
def isGroebnerBasisIffStandardRepresentationType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (G : List (MvPolynomial (Fin n) K)), (∀ g ∈ G, g ≠ 0 ∧ g ∈ I) →
    (isGroebnerBasisValue m I G ↔
      ∀ f ∈ I, f ≠ 0 → ∃ q, isStandardRepresentationValue m G f q)

/-- Each quotient class has exactly one representative with indivisible support. -/
def existsUniqueNormalFormType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (G : List (MvPolynomial (Fin n) K)), isGroebnerBasisValue m I G →
    ∀ c : (MvPolynomial (Fin n) K) ⧸ I, ∃! r : (MvPolynomial (Fin n) K), Ideal.Quotient.mk I r = c ∧ hasIndivisibleSupportValue m G r

/-- A list that generates the initial ideal by its leaders generates the ideal itself. -/
def spanEqOfIsGroebnerBasisType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (G : List (MvPolynomial (Fin n) K)), isGroebnerBasisValue m I G →
    Ideal.span {g | g ∈ G} = I

end Specs.JointGeometry.Groebner
