import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.GeneratedSubuniverseValues
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Centers

/-! Independent specifications for the diagonal exclusions used in BR04 and SA02. -/

namespace TopicsUA.CSP.CenterDiagonalSpec

open UniversalAlgebra

universe s u

def diagonalNotMemGenerated : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {w : S.Symbol} {C : Set A} {a : A},
      CentersSpec.center M w C → C.Nonempty → a ∉ C →
        (a, a) ∉ generatedSubuniverse (M.prod M)
          (C ×ˢ C ∪ ({a} ×ˢ C) ∪ (C ×ˢ {a}))

def diagonalNotMemGeneratedCross : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A]
    {M : Algebra S A} {w : S.Symbol} {C : Set A} {a : A},
      CentersSpec.center M w C → C.Nonempty → a ∉ C →
        (a, a) ∉ generatedSubuniverse (M.prod M) (({a} ×ˢ C) ∪ (C ×ˢ {a}))

end TopicsUA.CSP.CenterDiagonalSpec
