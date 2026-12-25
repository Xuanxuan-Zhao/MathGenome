import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The graded complement by standard monomials -/

universe u v

namespace Specs.JointGeometry.Groebner

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The vector space spanned by the monic monomials outside the initial ideal. -/
def standardMonomialSpanType :=
  ∀ {n : ℕ} {K : Type u} [Field K], MonomialOrder.{0, v} (Fin n) →
    Ideal (MvPolynomial (Fin n) K) → Submodule K (MvPolynomial (Fin n) K)

noncomputable def standardMonomialSpanValue {n : ℕ} {K : Type u} [Field K]
    (m : MonomialOrder.{0, v} (Fin n)) (I : Ideal (MvPolynomial (Fin n) K)) :
    Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K ((fun a : Fin n →₀ ℕ => monomial a (1 : K)) ''
    {a | monomial a (1 : K) ∉ initialIdealValue m I})

/-- The ideal and the standard monomial span are complementary, and their
intersections with each homogeneous component sum to that component. -/
def standardMonomialSpanGradedComplementType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)),
    I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
    IsCompl (I.restrictScalars K) (standardMonomialSpanValue m I) ∧
      ∀ d : ℕ,
        (I.restrictScalars K ⊓ homogeneousSubmodule (Fin n) K d) ⊔
          (standardMonomialSpanValue m I ⊓ homogeneousSubmodule (Fin n) K d) =
          homogeneousSubmodule (Fin n) K d

/-- Every reduced basis polynomial is homogeneous of the total degree of
its leading monomial, and the leading monomials are exactly the minimal
generators of the initial ideal. -/
def reducedGroebnerBasisHomogeneousLiftsType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)),
    I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
    ∀ G : List (MvPolynomial (Fin n) K), isReducedGroebnerBasisValue m I G →
      (∀ g ∈ G, g.IsHomogeneous (m.degree g).degree ∧ g.totalDegree = (m.degree g).degree) ∧
      ∀ a : Fin n →₀ ℕ, (∃ g ∈ G, m.degree g = a) ↔
        Minimal (fun b : Fin n →₀ ℕ => monomial b (1 : K) ∈ initialIdealValue m I) a

end Specs.JointGeometry.Groebner
