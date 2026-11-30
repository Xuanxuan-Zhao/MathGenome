import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.QuotientCoordinates

universe s u

namespace UniversalAlgebra.SubdirectRepresentationSpec

open HomomorphismSpec HomomorphismImageSpec ProductSpec QuotientAlgebraSpec
  QuotientCoordinatesSpec SubdirectClassificationSpec SubdirectCoordinatesSpec

/-- Every nonempty algebra is isomorphic to its subdirect image in a product of
nontrivial subdirectly irreducible quotients. For a singleton the family is empty
and the same map is an isomorphism onto the entire product. -/
def Representation : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} (M : Algebra S A) [Nonempty A],
    ∃ (I : Type u) (θ : I → Congruence M),
      (∀ i,
        letI : Nonempty (Quotient (θ i).toSetoid) :=
          (inferInstance : Nonempty A).map (quotientMapValue (θ i))
        subdirectlyIrreducibleValue (quotientAlgebraValue (θ i))) ∧
      let f := quotientProductMapValue θ
      isSubdirectEmbeddingValue f ∧
      isSubdirectProductValue (rangeSubalgebraValue f) ∧
      (∃ e : AlgIso M (rangeAlgebraValue f), isoHomValue e = toRangeValue f) ∧
      (Subsingleton A → IsEmpty I ∧
        ∃ e : AlgIso M (algebraValue (fun i => quotientAlgebraValue (θ i))),
          isoHomValue e = f)

end UniversalAlgebra.SubdirectRepresentationSpec
