import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.MinimalTransport
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Tame.Traces

/-! Independent specification for the polynomial transport clause of TC06. -/

set_option linter.checkUnivs false

universe s u

namespace TopicsUA.Tame.TraceTransportSpec

open UniversalAlgebra LocalPolynomialsSpec MinimalImagesSpec MinimalTransportSpec TracesSpec

/-- Traces in any two minimal sets for one prime interval admit inverse ambient
polynomial maps, which identify their induced clones and restricted congruences. -/
def ExistsPolynomialTransportType : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] [Nonempty A] {M : Algebra S A}
    {α β : Congruence M} {U V N P : Set A},
    isPrimeIntervalValue α β →
    isMinimalSetValue α β U → isMinimalSetValue α β V →
    isTraceValue α β U N → isTraceValue α β V P →
    ∃ (e : N ≃ P) (f r : A → A),
      areInversePolynomialRestrictionsValue M e f r ∧
      polynomiallyEquivalentValue (inducedAlgebraValue M N) (inducedAlgebraValue M P) e ∧
      ∀ (θ : Congruence M) (x y : N), θ (e x : A) (e y : A) ↔ θ (x : A) (y : A)

end TopicsUA.Tame.TraceTransportSpec
