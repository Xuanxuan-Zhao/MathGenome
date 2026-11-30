import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.QuotientCoordinates
import Mathlib.SetTheory.Cardinal.Finite

universe s u

namespace UniversalAlgebra.FiniteRepresentationSpec

open HomomorphismSpec HomomorphismImageSpec ProductSpec QuotientAlgebraSpec
  QuotientCoordinatesSpec SubdirectClassificationSpec SubdirectCoordinatesSpec

/-- A finite nonempty algebra has a subdirect representation by at most
`(Nat.card A).choose 2` finite subdirectly irreducible quotients. -/
def FiniteSubdirectRepresentation : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Nonempty A] [Finite A] (M : Algebra S A),
    ∃ (I : Type u) (θ : I → Congruence M),
      Finite I ∧ Nat.card I ≤ (Nat.card A).choose 2 ∧
      (∀ i,
        letI : Nonempty (Quotient (θ i).toSetoid) :=
          (inferInstance : Nonempty A).map (quotientMapValue (θ i))
        Finite (Quotient (θ i).toSetoid) ∧
          subdirectlyIrreducibleValue (quotientAlgebraValue (θ i))) ∧
      let f := quotientProductMapValue θ
      isSubdirectEmbeddingValue f ∧
      isSubdirectProductValue (rangeSubalgebraValue f) ∧
      (∃ e : AlgIso M (rangeAlgebraValue f), isoHomValue e = toRangeValue f) ∧
      (Nat.card A = 1 → IsEmpty I ∧
        ∃ e : AlgIso M (algebraValue (fun i => quotientAlgebraValue (θ i))),
          isoHomValue e = f)

end UniversalAlgebra.FiniteRepresentationSpec
