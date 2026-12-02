import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Strong.Steps

/-! The chain and multiple-step assertions of SA03. -/

namespace TopicsUA.CSP.Strong.ImagesSpec

open UniversalAlgebra StepsSpec
open OperationIdentitiesSpec (signature)

universe u v

/-- Surjective images preserve ambient strong chains whose top is strong. -/
def strongChainImage : Prop :=
  ∀ {n : ℕ} {A : Type u} {A' : Type v} [Finite A] [Finite A']
    {M : Algebra (signature n) A} {N : Algebra (signature n) A'}
    (f : Hom M N), Function.Surjective f →
    ∀ {B C : Set A}, isStrong M () B → isStrongIn M () C B →
      isStrongIn N () (f '' C) (f '' B)

/-- With an S-free image of the parent, the image of a multiple dividing
restriction satisfies the same weak multiple step, for each dividing type. -/
def multipleStepImage : Prop :=
  ∀ {n : ℕ} {A : Type u} {A' : Type v} [Finite A] [Finite A']
    {M : Algebra (signature n) A} {N : Algebra (signature n) A'}
    (f : Hom M N), Function.Surjective f →
    ∀ {B C : Set A} {t : DividingType}, isStrong M () B →
      (∀ hB' : IsSubuniverse N (f '' B), sFree () hB') →
      isWeakStep (M := M) () (.multiple t) C B →
      isWeakStep (M := N) () (.multiple t) (f '' C) (f '' B)

end TopicsUA.CSP.Strong.ImagesSpec
