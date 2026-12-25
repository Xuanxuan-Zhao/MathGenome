import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Normal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A07_Recurrence

namespace Specs.JointGeometry.Groebner

open MvPolynomial

universe u v

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The recursive degree bound for the reduced Gröbner basis of a proper
homogeneous ideal for an arbitrary monomial order. The maximum generator degree
is attained, and recurrence position `n - 2` represents `A_(n-3)`. -/
def homogeneousReducedGroebnerDegreeBoundType : Prop :=
  ∀ {n : ℕ} {K : Type u} [Field K] (m : MonomialOrder.{0, v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K)) (S : Set (MvPolynomial (Fin n) K)) (e : ℕ),
    3 ≤ n → 2 ≤ e → I ≠ ⊤ →
    I.IsHomogeneous (homogeneousSubmodule (Fin n) K) →
    Ideal.span S = I →
    (∀ f ∈ S, f ≠ 0 ∧ f.IsHomogeneous f.totalDegree ∧ f.totalDegree ≤ e) →
    (∃ f ∈ S, f.totalDegree = e) →
    ∀ G : List (MvPolynomial (Fin n) K), isReducedGroebnerBasisValue m I G →
      ∀ g ∈ G, g.totalDegree ≤ Specs.JointGeometry.homogeneousDegreeBound e (n - 2)

end Specs.JointGeometry.Groebner
