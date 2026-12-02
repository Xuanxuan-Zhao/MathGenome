import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The simultaneous-witness intersection statement used in SA04. -/

namespace TopicsUA.CSP.Strong.SimultaneousWitnessSpec

open UniversalAlgebra

universe s u

def interNonemptyOfIsStrongIn : Prop :=
  ∀ {S : Signature.{s}} {A : Type u} [Finite A] {M : Algebra S A}
    {w : S.Symbol} {E C G : Set A} {hE : IsSubuniverse M E},
    StepsSpec.simultaneous w hE G →
      StepsSpec.isStrongIn M w C E → (G ∩ C).Nonempty

end TopicsUA.CSP.Strong.SimultaneousWitnessSpec
