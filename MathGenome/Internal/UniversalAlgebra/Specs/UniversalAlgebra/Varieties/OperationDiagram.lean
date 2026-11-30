import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.TermSyntax

universe s u

namespace UniversalAlgebra.OperationDiagramSpec

def DiagramType :=
  ∀ {S : Signature.{s}} (A : NonemptyAlg.{s, u} S),
    Set (Term S A.val.Carrier × Term S A.val.Carrier)

def diagramValue : DiagramType.{s, u} := fun {S} A =>
  {e | ∃ (σ : S.Symbol) (c : Fin (S.arity σ) → A.val.Carrier),
    e = (Term.app σ (fun i => Term.var (c i)), Term.var (A.val.algebra.op σ c))}

end UniversalAlgebra.OperationDiagramSpec
