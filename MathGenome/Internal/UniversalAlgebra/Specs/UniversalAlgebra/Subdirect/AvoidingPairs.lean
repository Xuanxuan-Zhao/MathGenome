import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Classification
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.QuotientAlgebra

universe s u

namespace UniversalAlgebra.AvoidingPairsSpec

attribute [local instance] CongruenceLatticeSpec.latticeValue

def ExistsMaximalAvoidingPair : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} {M : Algebra S A} [Nonempty A]
    (η : Congruence M) (a b : A), ¬ η a b →
    ∃ θ : Congruence M,
      Maximal (fun φ : Congruence M => η ≤ φ ∧ ¬ φ a b) θ ∧
      IsLeast (Set.Ioi θ)
        (θ ⊔ GeneratedCongruencesSpec.generatedValue M
          (fun x y => (x, y) ∈ ({(a, b)} : Set (A × A)))) ∧
      (letI : Nonempty (Quotient θ.toSetoid) :=
        (inferInstance : Nonempty A).map (QuotientAlgebraSpec.quotientMapValue θ)
       SubdirectClassificationSpec.subdirectlyIrreducibleValue
         (QuotientAlgebraSpec.quotientAlgebraValue θ)) ∧
      QuotientAlgebraSpec.quotientMapValue θ a ≠ QuotientAlgebraSpec.quotientMapValue θ b

end UniversalAlgebra.AvoidingPairsSpec
