import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_GroebnerDefs
import Mathlib.Algebra.MvPolynomial.Degrees

/-! The degree-one case of GEO02-D03-04, for an arbitrary monomial order. -/

universe u v

namespace Specs.JointGeometry.Groebner

open MvPolynomial

def linearGroebnerBasisExistsType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (F : List (MvPolynomial (Fin n) K)),
    (∀ f ∈ F, f.totalDegree ≤ 1) →
    ∃ G : List (MvPolynomial (Fin n) K),
      isGroebnerBasisValue m (Ideal.span {f | f ∈ F}) G ∧
      ∀ g ∈ G, g.totalDegree ≤ 1

end Specs.JointGeometry.Groebner
