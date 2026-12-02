import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specification for the intersection assertion of SA02. -/

namespace TopicsUA.CSP.CenterIntersectionSpec

open UniversalAlgebra

universe s u

def binaryAbsorberInterNonemptyOfIsCenter : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {w : S.Symbol} {D C : Set A},
      CentersSpec.binaryAbsorber M D → CentersSpec.center M w C →
        C.Nonempty → (D ∩ C).Nonempty

end TopicsUA.CSP.CenterIntersectionSpec
