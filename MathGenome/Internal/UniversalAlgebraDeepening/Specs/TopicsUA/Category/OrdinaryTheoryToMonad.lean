import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryArityNerveImage
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryPresheafMonad
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryTheoryDefinitions
import Mathlib.CategoryTheory.Limits.Yoneda

open CategoryTheory CategoryTheory.Limits Opposite
open TopicsUA.OrdinaryPresheaf

universe w v u

namespace Specs.TopicsUA.OrdinaryTheoryToMonad

open _root_.TopicsUA (AritySkeleton)
open _root_.TopicsUA.AritySkeleton (inclusion)

variable (E : Type u) [Category.{v} E]
  (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable E κ]

abbrev Arities := AritySkeleton E κ
abbrev Theory := OrdinaryTheory.{w, w} (Arities E κ) κ
noncomputable abbrev nerve := arityNerve E κ

variable {E κ} (T : Theory E κ)

noncomputable abbrev S := presheafMonad.{w, w, w, w, w} T.j

/-- The diagram of restricted representables indexed by the maps from arities into X. -/
noncomputable abbrev diagram (X : E) :=
  CostructuredArrow.proj (inclusion E κ) X ⋙ T.j ⋙ yoneda ⋙
    OrdinaryTheory.restriction T.j

/-- Arrow from a strict triangle, given by applying the triangle functor to the arrow factor. -/
noncomputable def triangleMap {U : Theory E κ} (f : T ⟶ U) :
    (S T).toFunctor ⟶ (S U).toFunctor :=
  triangleNatTrans T.j f.functor ≫ eqToHom (congrArg
    (fun j : AritySkeleton E κ ⥤ U.target => (presheafMonad.{w, w, w, w, w} j).toFunctor)
    f.comm)

def representablesPreserve : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (T : Theory E κ) (b : AritySkeleton E κ),
    OrdinaryTheory.isModel κ T.j (yoneda.obj (T.j.obj b))

def presheafColimit : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (T : Theory E κ) (X : E),
    ∃ c : Cocone (diagram T X), ∃ e : c.pt ≅ (S T).obj ((nerve E κ).obj X),
      Nonempty (IsColimit c) ∧
      ∀ (b : CostructuredArrow (inclusion E κ) X) (a : AritySkeleton E κ)
        (h : T.j.obj a ⟶ T.j.obj b.left),
        ((c.ι.app b ≫ e.hom).app (op a)) h =
          ofPair T.j (W := (nerve E κ).obj X)
            ((shrinkYonedaObjObjEquiv (X := X) (Y := op ((inclusion E κ).obj b.left))).symm b.hom) h

def preservesNerveImage : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ] (T : Theory E κ) (X : E),
    (nerve E κ).essImage ((S T).obj ((nerve E κ).obj X))

/-- The monad comparison over the nerve, in the direction from the restricted monad. -/
structure Compatible (P : Monad E) (α : P.toFunctor ⋙ nerve E κ ≅ nerve E κ ⋙ (S T).toFunctor)
    : Prop where
  unit (X : E) :
    (nerve E κ).map (P.η.app X) ≫ α.hom.app X = (S T).η.app ((nerve E κ).obj X)
  mul (X : E) :
    (nerve E κ).map (P.μ.app X) ≫ α.hom.app X =
      α.hom.app (P.obj X) ≫ (S T).map (α.hom.app X) ≫ (S T).μ.app ((nerve E κ).obj X)

noncomputable abbrev underlying (T : Theory E κ) :
    OrdinaryTheory.ConcreteModels T (nerve E κ) ⥤ E :=
  OrdinaryTheory.carrier T (nerve E κ)

/-- Theory to accessible monad, with comparison on maps and concrete semantics. -/
def construction : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ],
    ∃ F : Theory E κ ⥤ AccessibleMonads E κ,
    ∃ α : ∀ T, (F.obj T).obj.toFunctor ⋙ nerve E κ ≅ nerve E κ ⋙ (S T).toFunctor,
    ∃ K : ∀ T, OrdinaryTheory.ConcreteModels T (nerve E κ) ⥤ (F.obj T).obj.Algebra,
      (∀ T, Compatible T (F.obj T).obj (α T)) ∧
      (∀ {T U : Theory E κ} (f : T ⟶ U) (X : E),
        (nerve E κ).map ((F.map f).hom.app X) ≫ (α U).hom.app X =
          (α T).hom.app X ≫ (triangleMap T f).app ((nerve E κ).obj X)) ∧
      (∀ T, (K T).IsEquivalence) ∧
      (∃ hK : ∀ T, K T ⋙ (F.obj T).obj.forget = underlying T,
        ∀ T (M : OrdinaryTheory.ConcreteModels T (nerve E κ)),
          let e : ((K T).obj M).A = M.obj.right :=
            congrArg (fun H : OrdinaryTheory.ConcreteModels T (nerve E κ) ⥤ E => H.obj M) (hK T)
          letI : IsIso M.obj.hom := M.property
          (nerve E κ).map ((F.obj T).obj.map (eqToHom e.symm) ≫
              ((K T).obj M).a ≫ eqToHom e) =
            (α T).hom.app M.obj.right ≫ (S T).map (inv M.obj.hom) ≫
              ((comparison.{w, w, w, w, w} T.j).obj M.obj.left).a ≫ M.obj.hom) ∧
      (∀ {T U : Theory E κ} (f : T ⟶ U),
        Nonempty (K U ⋙ Monad.algebraFunctorOfMonadHom (F.map f).hom ≅
          OrdinaryTheory.pullConcreteModels f.functor f.comm ⋙ K T)) ∧
      (∀ T : Theory E κ,
        Nonempty (OrdinaryTheory.Models T ≌ OrdinaryTheory.ConcreteModels T (nerve E κ)))

end Specs.TopicsUA.OrdinaryTheoryToMonad
