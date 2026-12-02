import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ExplicitCSPTables

namespace TopicsUA.CSP.PolynomialTimeWnuCSPSpec

/-- The encoded CSP of a fixed finite template with a weak near-unanimity
polymorphism of arity at least three is in P. -/
def PolynomialTime.{u, v} : Prop :=
  ∀ {L : Signature.{v}} (B : Template.{v, u} L)
    {n : ℕ} (f : (Fin n → B.Carrier) → B.Carrier),
    3 ≤ n → OperationIdentitiesSpec.wnu f → ExplicitCSPTablesSpec.preserves B f →
    ∀ e : TimeModelSpec.SymbolEnumeration L,
      TimeModelSpec.inP (TimeModelSpec.cspLanguage e B)

end TopicsUA.CSP.PolynomialTimeWnuCSPSpec
