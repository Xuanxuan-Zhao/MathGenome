import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.LocalPolynomials
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.CompleteLattice
import Mathlib.Order.Hom.Lattice

/-! Independent specification for TC04, congruence restriction to a polynomial retract. -/

universe s u

namespace TopicsUA.Tame.RetractCongruencesSpec

open UniversalAlgebra

def CongruenceRestrictionToRetractType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A]
    (M : Algebra S A) (e : A → A), IsUnaryPolynomial M e →
    (∀ a : A, e (e a) = e a) →
    ∃ ρ : LatticeHom (Congruence M)
        (Congruence (LocalPolynomialsSpec.inducedAlgebraValue M (Set.range e))),
      (∀ (θ : Congruence M) (a b : Set.range e), ρ θ a b ↔ θ a.val b.val) ∧
        Function.Surjective ρ

end TopicsUA.Tame.RetractCongruencesSpec
