import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.BooleanSignature
import Mathlib.Basic.Finite.Defs

universe u

namespace UniversalAlgebra.FiniteBooleanRepresentationSpec

/-- A finite Boolean algebra is isomorphic in the Boolean signature to a finite
coordinatewise power of the two-element algebra. A singleton uses the empty power. -/
def ExistsFinitePowerOfBool : Prop :=
  ∀ {A : Type u} [BooleanAlgebra A] [Finite A],
    ∃ n : ℕ, Nonempty (AlgIso (BooleanSignatureSpec.algebraValue A)
      (ProductSpec.algebraValue (fun _ : Fin n => BooleanSignatureSpec.boolAlgebraValue))) ∧
      (n = 0 ↔ Subsingleton A)

end UniversalAlgebra.FiniteBooleanRepresentationSpec
