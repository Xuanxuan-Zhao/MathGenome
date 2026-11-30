import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.HomomorphismImages
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.BooleanSignature

universe u

namespace UniversalAlgebra.BooleanRepresentationSpec

open BooleanSignatureSpec HomomorphismImageSpec HomomorphismSpec

/-- Every Boolean algebra embeds into a set-indexed power of the two-element
Boolean algebra and is isomorphic to its image. A singleton uses the empty
power, and the embedding is then an isomorphism onto the whole power. -/
def ExistsEmbeddingIntoBoolPower : Prop :=
  ∀ {A : Type u} [BooleanAlgebra A],
    ∃ (I : Type u) (f : Hom (algebraValue A)
        (ProductSpec.algebraValue (fun _ : I => boolAlgebraValue))),
      Function.Injective f.toFun ∧
      (∃ e : AlgIso (algebraValue A) (rangeAlgebraValue f), isoHomValue e = toRangeValue f) ∧
      (Subsingleton A → IsEmpty I ∧
        ∃ e : AlgIso (algebraValue A)
            (ProductSpec.algebraValue (fun _ : I => boolAlgebraValue)), isoHomValue e = f)

end UniversalAlgebra.BooleanRepresentationSpec
