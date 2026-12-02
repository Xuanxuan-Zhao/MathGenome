import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.ChainSaturation

/-! The separation by the full meet in the first stage of SA09. -/

namespace TopicsUA.CSP.Strong.SeparatorMeetSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u

/-- The meet of all irreducible congruences of type `t` whose covers
contain the square of `B`. Type `.D` allows either dividing type. -/
def separatorCongruence {n : ℕ} {A : Type u} {M : Algebra (signature n) A}
    (t : DividingType) (B : Set A) : Congruence M :=
  sInf {σ | dividingType t σ ∧ B ×ˢ B ⊆ leastExtension σ}

/-- Saturation of the multiple restriction by the full meet still separates
it from every strong set disjoint from it and meeting its parent. -/
def separatorMeet : Prop :=
  ∀ {n : ℕ} {A : Type u} [Finite A] {M : Algebra (signature n) A}
    {t : DividingType} {B C D : Set A},
    isStrong M () B → isStrong M () D → multipleStep (M := M) () t C B →
    Disjoint C D → (B ∩ D).Nonempty →
    Disjoint (saturation (separatorCongruence (M := M) t B) C) D

end TopicsUA.CSP.Strong.SeparatorMeetSpec
