import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.CategoryTheory.Adjunction.Opposites

open CategoryTheory
namespace Specs.JointFoundations.FND08
universe u v w z

def monad_component_laws : Prop :=
  ∀ {A : Type u} [Category.{v} A] (T : CategoryTheory.Monad A) (X : A),
    T.map (T.η.app X) ≫ T.μ.app X = 𝟙 (T.obj X) ∧
    T.η.app (T.obj X) ≫ T.μ.app X = 𝟙 (T.obj X) ∧
    T.map (T.μ.app X) ≫ T.μ.app X = T.μ.app (T.obj X) ≫ T.μ.app X

def induced_monad_comonad : Prop :=
  ∀ {A : Type u} [Category.{v} A] {B : Type w} [Category.{z} B]
    {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
    a.toMonad.toFunctor = F ⋙ U ∧
    (∀ X, a.toMonad.η.app X = a.unit.app X) ∧
    (∀ X, a.toMonad.μ.app X = U.map (a.counit.app (F.obj X))) ∧
    a.toComonad.toFunctor = U ⋙ F ∧
    (∀ Y, a.toComonad.ε.app Y = a.counit.app Y) ∧
    (∀ Y, a.toComonad.δ.app Y = F.map (a.unit.app (U.obj Y)))

def comonad_opposite_monad : Prop :=
  ∀ (B : Type w) [Category.{z} B],
    ∃ e : Comonad B ≃ CategoryTheory.Monad Bᵒᵖ,
      (∀ G, (e G).toFunctor = G.toFunctor.op ∧
        HEq (e G).η (NatTrans.op G.ε) ∧ HEq (e G).μ (NatTrans.op G.δ)) ∧
      (∀ {A : Type u} [Category.{v} A] {F : A ⥤ B} {U : B ⥤ A} (a : F ⊣ U),
        e a.toComonad = a.op.toMonad)

end Specs.JointFoundations.FND08
