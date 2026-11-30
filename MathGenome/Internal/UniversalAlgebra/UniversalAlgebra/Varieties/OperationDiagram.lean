import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Varieties.OperationDiagram

universe s u

namespace UniversalAlgebra

/-- The positive operation diagram of `A`, with one variable for each element of its carrier.
For a nullary symbol the equation identifies the constant term with the name of its value. -/
def operationDiagram {S : Signature.{s}} (A : NonemptyAlg.{s, u} S) :
    Set (Term S A.val.Carrier × Term S A.val.Carrier) :=
  OperationDiagramSpec.diagramValue A

end UniversalAlgebra
