import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.BooleanSignature
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification

universe u

namespace UniversalAlgebra.BooleanFactorsSpec

/-- A directly indecomposable Boolean algebra is isomorphic to the two-element
Boolean algebra in the signature with meet, join, complement, bottom, and top. -/
def DirectlyIndecomposableIsoBool : Prop :=
  ∀ {A : Type u} [BooleanAlgebra A],
    SubdirectClassificationSpec.directlyIndecomposableValue
        (BooleanSignatureSpec.algebraValue A) →
      Nonempty (AlgIso (BooleanSignatureSpec.algebraValue A) BooleanSignatureSpec.boolAlgebraValue)

end UniversalAlgebra.BooleanFactorsSpec
