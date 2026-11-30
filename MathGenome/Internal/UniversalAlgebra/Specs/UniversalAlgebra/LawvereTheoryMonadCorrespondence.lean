import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitaryMonadModelEquivalence
import Mathlib.CategoryTheory.Monad.Adjunction

/-! The correspondence between Lawvere theories and finitary monads, with its action on models. -/

universe u

open CategoryTheory

namespace UniversalAlgebra.LawvereTheoryMonadCorrespondenceSpec

open Specs.UniversalAlgebra.LawvereTheory (model underlying toFunctor category)
open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (ofMonad)
open Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms (theoryFunctor toTheoryHom)
open Specs.UniversalAlgebra.FinitaryMonadModelEquivalence (IsComparison)

local instance : Category.{u} LawvereTheory.{u} := category

/-- The equivalence has the finite Kleisli construction as its forward functor.
The inverse recovers the monad of every free-model adjunction for the theory. -/
def TheoryEquivalence : Prop :=
  ∃ e : FinitarySetMonad.{u} ≌ LawvereTheory.{u},
    e.functor = theoryFunctor ∧
    ∀ L : LawvereTheory.{u},
      (∃ F : Type u ⥤ model.{u, u} L, Nonempty (F ⊣ underlying L)) ∧
      ∀ (F : Type u ⥤ model.{u, u} L) (a : F ⊣ underlying L),
        ∃ h : finitarySetMonadProperty a.toMonad,
          Nonempty (e.inverse.obj L ≅ (⟨a.toMonad, h⟩ : FinitarySetMonad.{u}))

/-- A free-model adjunction for the finite Kleisli theory induces the original monad. -/
def FreeModelMonad : Prop :=
  ∀ (T : FinitarySetMonad.{u}) (F : Type u ⥤ model.{u, u} (ofMonad T.obj))
    (a : F ⊣ underlying (ofMonad T.obj)), Nonempty (a.toMonad ≅ T.obj)

/-- Ordinary precomposition on the ambient functor categories. -/
def precompose {L K : LawvereTheory.{u}} (Q : L.Morphism K) :
    (K.Obj ⥤ Type u) ⥤ (L.Obj ⥤ Type u) :=
  (Functor.whiskeringLeft L.Obj K.Obj (Type u)).obj (toFunctor Q)

/-- The finite-operation comparisons are over Set and intertwine restriction of
algebras with precomposition of models, by a natural isomorphism over Set. -/
def ModelCompatibility : Prop :=
  ∃ e : ∀ T : FinitarySetMonad.{u}, T.obj.Algebra ≌ model.{u, u} (ofMonad T.obj),
    (∀ T, IsComparison (e T)) ∧
    ∀ {T U : FinitarySetMonad.{u}} (p : T.obj ⟶ U.obj),
      let L := ofMonad T.obj
      let K := ofMonad U.obj
      ∃ R : model.{u, u} K ⥤ model.{u, u} L,
        R ⋙ (L.modelProperty.{u, u}).ι =
          (K.modelProperty.{u, u}).ι ⋙ precompose (toTheoryHom p) ∧
        R ⋙ underlying L = underlying K ∧
        ∃ c : Monad.algebraFunctorOfMonadHom p ⋙ (e T).functor ≅ (e U).functor ⋙ R,
          ∀ A : U.obj.Algebra,
            HEq ((underlying L).map (c.hom.app A)) (𝟙 A.A)

end UniversalAlgebra.LawvereTheoryMonadCorrespondenceSpec
