import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specification of the local criterion in SA10. -/

namespace TopicsUA.CSP.LocalBinaryAbsorptionSpec

open UniversalAlgebra

universe s u

def centerBinaryAbsorberOfLocal : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {w : S.Symbol} {C : Set A},
      CentersSpec.center M w C → C.Nonempty →
      (∀ b ∉ C, ∀ c ∈ C,
        ∃ K : Set (generatedSubuniverse M ({b, c} : Set A)),
          CentersSpec.binaryAbsorber (generatedSubuniverse_isSubuniverse M {b, c}).algebra K ∧
            K ≠ Set.univ) →
      CentersSpec.binaryAbsorber M C

end TopicsUA.CSP.LocalBinaryAbsorptionSpec
