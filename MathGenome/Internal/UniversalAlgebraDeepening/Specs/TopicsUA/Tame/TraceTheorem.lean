import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TraceTransport
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.TraceQuotient

/-! Independent specification for TC06, polynomial transport and trace quotients. -/

set_option linter.checkUnivs false

universe s u

namespace TopicsUA.Tame.TraceTheoremSpec

open UniversalAlgebra LocalPolynomialsSpec MinimalImagesSpec MinimalTransportSpec
  TracesSpec TraceQuotientSpec

/-- All traces of a prime interval are polynomially isomorphic in the ambient
algebra. Each trace quotient is nontrivial and simple, and its nonconstant
unary polynomials are permutations. -/
def TraceTheoremType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M}, isPrimeIntervalValue α β →
    (∀ {U V N P : Set A},
      isMinimalSetValue α β U → isMinimalSetValue α β V →
      isTraceValue α β U N → isTraceValue α β V P →
      ∃ (e : N ≃ P) (f r : A → A),
        areInversePolynomialRestrictionsValue M e f r ∧
        polynomiallyEquivalentValue (inducedAlgebraValue M N) (inducedAlgebraValue M P) e ∧
        ∀ (θ : Congruence M) (x y : N), θ (e x : A) (e y : A) ↔ θ (x : A) (y : A)) ∧
    (∀ {U N : Set A}, isMinimalSetValue α β U → isTraceValue α β U N →
      Nontrivial (traceQuotientValue α N) ∧
      (∀ θ : Congruence (traceQuotientAlgebraValue α N), θ = ⊥ ∨ θ = ⊤) ∧
      ∀ g : traceQuotientValue α N → traceQuotientValue α N,
        IsUnaryPolynomial (traceQuotientAlgebraValue α N) g →
        (∃ x y, g x ≠ g y) → Function.Bijective g)

end TopicsUA.Tame.TraceTheoremSpec
