import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryTheoryToMonad
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.FinitaryPowerPresentation
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.LawvereTheoryMonadCorrespondence

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u v₁ u₁ v₂ u₂

namespace Specs.TopicsUA.OrdinaryTheoryMonadEquivalence

open _root_.TopicsUA (AritySkeleton)
open _root_.TopicsUA.AritySkeleton (inclusion)
open _root_.TopicsUA.OrdinaryMonadTheory (FreeArity pureArity homEquiv)
open _root_.TopicsUA.OrdinaryPresheaf (ofPair)
open OrdinaryTheoryToMonad (Theory Compatible S triangleMap)
open OrdinaryMonadTheory (ComparisonFormula ComparisonLaws ChangeFormula nerveEquiv AlgebraModelFormula)

variable (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable E κ]

local notation "I" => inclusion E κ
local notation "A" => AritySkeleton E κ
local notation "N" => arityNerve E κ

/-- The free algebras with the arity labels form the theory of a monad. -/
noncomputable def freeTheory (P : Monad E) (hp : PreservesArityColimits κ (pureArity I P)) :
    Theory E κ :=
  ⟨Cat.of (FreeArity I P), pureArity I P, Function.bijective_id, hp⟩

/-- The two constructions give inverse functors, with the natural recoveries
specified in the coend and free-adjunction coordinates. -/
def IsOrdinaryCorrespondence (e : Theory E κ ≌ AccessibleMonads E κ) : Prop :=
  ∃ (hp : ∀ T : AccessibleMonads E κ, PreservesArityColimits κ (pureArity I T.obj))
    (hG : ∀ T, e.inverse.obj T = freeTheory E κ T.obj (hp T))
    (α : ∀ T, (e.functor.obj T).obj.toFunctor ⋙ N ≅ N ⋙ (S T).toFunctor),
    (∀ T, Compatible T (e.functor.obj T).obj (α T)) ∧
    (∀ {T U} (f : T ⟶ U) (X : E),
      (N).map ((e.functor.map f).hom.app X) ≫ (α U).hom.app X =
        (α T).hom.app X ≫ (triangleMap T f).app ((N).obj X)) ∧
    (∀ {T U} (p : T ⟶ U),
      let h := eqToHom (hG T).symm ≫ e.inverse.map p ≫ eqToHom (hG U)
      ChangeFormula (E := E) (κ := κ) p.hom h.functor h.comm) ∧
    (∃ δ : e.functor ⋙ e.inverse ≅ 𝟭 _,
      ∀ (T : Theory E κ) {a b : A}
        (h : (pureArity I (e.functor.obj T).obj).obj a ⟶
          (pureArity I (e.functor.obj T).obj).obj b),
        let d := eqToHom (hG (e.functor.obj T)).symm ≫ δ.hom.app T
        let h' := eqToHom (CategoryTheory.Functor.congr_obj d.comm a).symm ≫
          d.functor.map h ≫ eqToHom (CategoryTheory.Functor.congr_obj d.comm b)
        let z := (nerveEquiv E κ ((I).obj b) b).symm (𝟙 ((I).obj b))
        let f := homEquiv I (e.functor.obj T).obj _ _ h
        ((α T).hom.app ((I).obj b)).app (op a)
            ((nerveEquiv E κ ((e.functor.obj T).obj.obj ((I).obj b)) a).symm f) =
          ofPair T.j z h') ∧
    (∃ β : ∀ T, N ⋙ (S (e.inverse.obj T)).toFunctor ≅ T.obj.toFunctor ⋙ N,
      (∀ T, let β' := eqToIso (congrArg (fun j => N ⋙ (S j).toFunctor) (hG T).symm) ≪≫ β T
        ComparisonFormula (E := E) (κ := κ) β'.hom ∧ ComparisonLaws (E := E) (κ := κ) β'.hom) ∧
      ∀ T X, (N).map ((e.counitIso.hom.app T).hom.app X) =
        (α (e.inverse.obj T)).hom.app X ≫ (β T).hom.app X) ∧
    (∃ K : ∀ T, OrdinaryTheory.ConcreteModels T N ⥤ (e.functor.obj T).obj.Algebra,
      (∀ T, (K T).IsEquivalence) ∧
      (∀ T, K T ⋙ (e.functor.obj T).obj.forget = OrdinaryTheory.carrier T N) ∧
      (∀ T : Theory E κ, Nonempty (OrdinaryTheory.Models T ≌ OrdinaryTheory.ConcreteModels T N)) ∧
      (∀ {T U} (f : T ⟶ U),
        ∃ s : K U ⋙ Monad.algebraFunctorOfMonadHom (e.functor.map f).hom ≅
          OrdinaryTheory.pullConcreteModels f.functor f.comm ⋙ K T,
          ∀ M, HEq ((e.functor.obj T).obj.forget.map (s.hom.app M)) (𝟙 M.obj.right)))

def ordinaryCorrespondenceAt : Prop :=
  ∃ e : Theory E κ ≌ AccessibleMonads E κ, IsOrdinaryCorrespondence E κ e

def ordinaryCorrespondence : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], ordinaryCorrespondenceAt E κ


/-- The represented free-arity model of an algebra realizes the equivalence
over the ambient category. Forgetting the carrier gives the ordinary model. -/
def algebraModelsAt : Prop :=
  ∀ T : AccessibleMonads E κ,
    ∃ (hp : PreservesArityColimits κ (pureArity I T.obj))
      (M : T.obj.Algebra ⥤ (FreeArity I T.obj)ᵒᵖ ⥤ Type w)
      (ρ : M ⋙ OrdinaryTheory.restriction (pureArity I T.obj) ≅ T.obj.forget ⋙ N)
      (H : T.obj.Algebra ⥤ OrdinaryTheory.ConcreteModels (freeTheory E κ T.obj hp) N)
      (K : T.obj.Algebra ⥤ OrdinaryTheory.Models (freeTheory E κ T.obj hp)),
      AlgebraModelFormula M ρ ∧ H.IsEquivalence ∧ K.IsEquivalence ∧
      H ⋙ OrdinaryTheory.carrier (freeTheory E κ T.obj hp) N = T.obj.forget ∧
      H ⋙ (OrdinaryTheory.isConcreteModel (pureArity I T.obj) N).ι ⋙
        Comma.fst (OrdinaryTheory.restriction (pureArity I T.obj)) N = M ∧
      K ⋙ (OrdinaryTheory.isModel κ (pureArity I T.obj)).ι = M

def algebraModelCorrespondence : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], algebraModelsAt E κ

end Specs.TopicsUA.OrdinaryTheoryMonadEquivalence

namespace Specs.TopicsUA.OrdinaryTheoryMonadEquivalence

open _root_.UniversalAlgebra (LawvereTheory FinitarySetMonad FinSetSkeleton)
open _root_.TopicsUA (AritySkeleton)
open _root_.TopicsUA.AritySkeleton (inclusion)
open _root_.TopicsUA.OrdinaryMonadTheory (FreeArity pureArity)
open OrdinaryTheoryToMonad (Theory)
open OrdinaryMonadTheory (AlgebraModelFormula ChangeFormula)
open FinitaryPowerPresentation (FreeArityComparison finiteSets)
open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (ofMonad)
open Specs.UniversalAlgebra.FinitaryMonadModelEquivalence (IsComparison)
open Specs.UniversalAlgebra.ReconstructFinitaryMonadAction (MonadModel)
open Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms (toTheoryHom)

set_option quotPrecheck false

attribute [local instance] Cardinal.fact_isRegular_aleph0
local instance : Category.{w} LawvereTheory.{w} := Specs.UniversalAlgebra.LawvereTheory.category

set_option hygiene false in
local notation "κ₀" => Cardinal.aleph0.{w}
set_option hygiene false in
local notation "I₀" => inclusion (Type w) κ₀
set_option hygiene false in
local notation "N₀" => arityNerve (Type w) κ₀

abbrev AlgebraPresheaves (T : FinitarySetMonad.{w}) :=
  T.obj.Algebra ⥤ (FreeArity I₀ T.obj)ᵒᵖ ⥤ Type w

abbrev prepull {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (f : C ⥤ D) : (D ⥤ Type w) ⥤ (C ⥤ Type w) :=
  (Functor.whiskeringLeft C D (Type w)).obj f

abbrev FiniteChange :=
  ∀ {T U : FinitarySetMonad.{w}}, (T.obj ⟶ U.obj) →
    (FreeArity I₀ T.obj ⥤ FreeArity I₀ U.obj)

/-- Specialization of the ordinary forward construction to finite sets.
The labelled comparisons identify the theory on objects, the change-of-theory
functors, and the evaluation of each algebra as a model. -/
def FiniteForwardFor (M : ∀ T : FinitarySetMonad.{w}, AlgebraPresheaves T)
    (ρ : ∀ T, M T ⋙ OrdinaryTheory.restriction (pureArity I₀ T.obj) ≅ T.obj.forget ⋙ N₀)
    (D : FiniteChange.{w}) : Prop :=
    ∃ (a : FinSetSkeleton ≌ AritySkeleton (Type w) κ₀)
      (α : a.functor ⋙ I₀ ≅ finiteSets.{w})
      (c : ∀ T : FinitarySetMonad.{w}, FreeArityComparison a α T.obj)
      (e : ∀ T : FinitarySetMonad.{w}, T.obj.Algebra ≌ MonadModel T.obj)
      (he : ∀ T, IsComparison (e T))
      (β : ∀ T, M T ⋙ prepull (c T).theory.functor ≅
        (e T).functor ⋙ (ofMonad T.obj).modelProperty.ι),
      Function.Bijective a.functor.obj ∧
      (∀ (T : FinitarySetMonad.{w}) (X : T.obj.Algebra) (n : Nat)
          (z : ((M T).obj X).obj ((c T).theory.functor.obj ((ofMonad T.obj).obj n))),
          (((β T).hom.app X).app ((ofMonad T.obj).obj n) ≫ eqToHom ((he T).powers X n)) z =
            Specs.UniversalAlgebra.LawvereModelCoordinates.chosenPowerEquiv X.A n
              (_root_.UniversalAlgebra.FiniteKleisliLawvereTheory.componentsEquiv.symm
                (α.inv.app (FinSetSkeleton.mk n) ≫
                  OrdinaryMonadTheory.nerveEquiv (Type w) κ₀ X.A (a.functor.obj (FinSetSkeleton.mk n))
                    (((ρ T).hom.app X).app (op (a.functor.obj (FinSetSkeleton.mk n)))
                      (((M T).obj X).map (eqToHom ((c T).label n)) z))))) ∧
      ∀ {T U : FinitarySetMonad.{w}} (p : T.obj ⟶ U.obj),
        (c T).theory.functor ⋙ (D p).op =
          Specs.UniversalAlgebra.LawvereTheory.toFunctor (toTheoryHom p) ⋙ (c U).theory.functor ∧
        (∃ R : MonadModel U.obj ⥤ MonadModel T.obj,
          R ⋙ (ofMonad T.obj).modelProperty.ι =
            (ofMonad U.obj).modelProperty.ι ⋙
              prepull (Specs.UniversalAlgebra.LawvereTheory.toFunctor (toTheoryHom p)) ∧
          R ⋙ Specs.UniversalAlgebra.LawvereTheory.underlying (ofMonad T.obj) =
            Specs.UniversalAlgebra.LawvereTheory.underlying (ofMonad U.obj) ∧
          ∃ s : Monad.algebraFunctorOfMonadHom p ⋙ (e T).functor ≅ (e U).functor ⋙ R,
            ∀ X, HEq ((Specs.UniversalAlgebra.LawvereTheory.underlying (ofMonad T.obj)).map
              (s.hom.app X)) (𝟙 X.A)) ∧
        Nonempty (Monad.algebraFunctorOfMonadHom p ⋙
          (M T ⋙ prepull (c T).theory.functor) ≅ M U ⋙ prepull (D p).op ⋙ prepull (c T).theory.functor)

def finiteForward : Prop :=
  ∃ (M : ∀ T : FinitarySetMonad.{w}, AlgebraPresheaves T)
    (ρ : ∀ T, M T ⋙ OrdinaryTheory.restriction (pureArity I₀ T.obj) ≅ T.obj.forget ⋙ N₀)
    (D : FiniteChange.{w})
    (h : ∀ {T U : FinitarySetMonad.{w}} (p : T.obj ⟶ U.obj), pureArity I₀ T.obj ⋙ D p = pureArity I₀ U.obj),
    (∀ T, AlgebraModelFormula (E := Type w) (κ := κ₀) (M T) (ρ T)) ∧
    (∀ {T U : FinitarySetMonad.{w}} (p : T.obj ⟶ U.obj),
        ChangeFormula (E := Type w) (κ := κ₀) p (D p) (h p)) ∧
    FiniteForwardFor M ρ (@D)

/-- Transport of the inverse equivalence along the finite comparison. The
reindexing between the two finitary-monad categories retains each monad and map. -/
def finiteInverse : Prop :=
  ∃ (d : Theory (Type w) κ₀ ≌ AccessibleMonads (Type w) κ₀)
    (r : AccessibleMonads (Type w) κ₀ ≌ FinitarySetMonad.{w})
    (l : FinitarySetMonad.{w} ≌ LawvereTheory.{w})
    (e : Theory (Type w) κ₀ ≌ LawvereTheory.{w})
    (a : FinSetSkeleton ≌ AritySkeleton (Type w) κ₀)
    (b : ∀ X, IsoCat (e.functor.obj X).Obj X.targetᵒᵖ),
      IsOrdinaryCorrespondence (Type w) κ₀ d ∧
      Function.Bijective a.functor.obj ∧
      Nonempty (a.functor ⋙ I₀ ≅ finiteSets.{w}) ∧
      (∀ X, (e.functor.obj X).J ⋙ (b X).functor = a.functor.op ⋙ X.j.op) ∧
      (∀ {X Y} (f : X ⟶ Y),
        Specs.UniversalAlgebra.LawvereTheory.toFunctor (e.functor.map f) ⋙ (b Y).functor =
          (b X).functor ⋙ f.functor.op) ∧
      (∀ T, (r.functor.obj T).obj = T.obj) ∧
      (∀ {T U} (p : T ⟶ U), HEq (r.functor.map p).hom p.hom) ∧
      l.functor = Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms.theoryFunctor ∧
      e.functor = d.functor ⋙ r.functor ⋙ l.functor ∧
      Nonempty (e.inverse ⋙ d.functor ⋙ r.functor ≅ l.inverse)

def finitarySpecialization : Prop :=
  FinitaryPowerPresentation.chosenTheoryPresentation.{w,v} ∧
    FinitaryPowerPresentation.lawvereModels.{w,v,u} ∧ finiteForward.{w} ∧ finiteInverse.{w}

end Specs.TopicsUA.OrdinaryTheoryMonadEquivalence
