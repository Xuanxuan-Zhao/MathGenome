import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryMonadToTheory
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.FinitaryMonadModelEquivalence
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory CategoryTheory.Limits Opposite UniversalAlgebra
open UniversalAlgebra.FiniteKleisliLawvereTheory

universe w v u

namespace Specs.TopicsUA.FinitaryPowerPresentation

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The inclusion of the finite-set skeleton uses the same arities and maps as
the finite Kleisli construction. -/
def finiteSets : FinSetSkeleton ⥤ Type w where
  obj n := Arity n.arity
  map f := liftMap f

/-- The chosen CA03 arities are the finite-set skeleton, compatibly with inclusion. -/
def finiteAritySkeleton : Prop :=
  ∃ e : FinSetSkeleton ≌ _root_.TopicsUA.AritySkeleton (Type w) Cardinal.aleph0,
    Function.Bijective e.functor.obj ∧
      Nonempty (e.functor ⋙ _root_.TopicsUA.AritySkeleton.inclusion
        (Type w) Cardinal.aleph0 ≅ finiteSets.{w})

/-- The specified powers include the nullary power. -/
def PreservesPowers {C : Type u} [Category.{v} C] (F : FinSetSkeletonᵒᵖ ⥤ C) : Prop :=
  ∀ n : Nat, Nonempty (IsLimit (F.mapCone (FinSetSkeleton.powerFan n)))

/-- The presheaf of tuples, with its action given by reindexing. -/
def setPower (X : Type w) : FinSetSkeletonᵒᵖ ⥤ Type w where
  obj n := Fin n.unop.arity → X
  map f := ↾fun x i => x (f.unop i)

def coordinatePreservesLimits : Prop :=
  ∀ (F : FinSetSkeletonᵒᵖ ⥤ Type w), PreservesPowers F ↔
    PreservesArityLimits Cardinal.aleph0.{w} F

/-- The tuple comparison is induced by the specified projections, also at arity zero. -/
def coordinateComparison : Prop :=
  ∀ (F : FinSetSkeletonᵒᵖ ⥤ Type w), PreservesPowers F →
    ∃ e : F ≅ setPower (F.obj (op (FinSetSkeleton.mk 1))),
      ∀ (n : FinSetSkeletonᵒᵖ) (x : F.obj n),
        e.hom.app n x = (fun k => F.map ((FinSetSkeleton.powerFan n.unop.arity).π.app
          (Discrete.mk k)) x)

def colimitCriterion : Prop :=
  ∀ {B : Type u} [Category.{v} B] (j : FinSetSkeleton ⥤ B),
    PreservesArityColimits Cardinal.aleph0.{w} j ↔ PreservesPowers j.op

def modelCriterion : Prop :=
  ∀ {B : Type u} [Category.{v} B] (j : FinSetSkeleton ⥤ B),
    Function.Bijective j.obj → PreservesArityColimits Cardinal.aleph0.{w} j →
    ∀ (M : Bᵒᵖ ⥤ Type w),
      (PreservesArityLimits Cardinal.aleph0.{w} (j.op ⋙ M) ↔
        ∀ n : Nat, Nonempty (IsLimit (M.mapCone (j.op.mapCone (FinSetSkeleton.powerFan n))))) ∧
      (PreservesArityLimits Cardinal.aleph0.{w} (j.op ⋙ M) ↔ PreservesFiniteProducts M)

def lawverePresentation : Prop :=
  ∀ {B : Type u} [Category.{v} B] (j : FinSetSkeleton ⥤ B),
    Function.Bijective j.obj → PreservesArityColimits Cardinal.aleph0.{w} j →
    ∃ (L : LawvereTheory.{v}) (e : IsoCat L.Obj Bᵒᵖ),
      L.J ⋙ e.functor = j.op

/-- Apply the comparison directly to a CA06 theory on the chosen CA03 arities. -/
def chosenTheoryPresentation : Prop :=
  ∀ T : OrdinaryTheory.{w, v} (_root_.TopicsUA.AritySkeleton (Type w) Cardinal.aleph0)
      Cardinal.aleph0,
    ∃ (a : FinSetSkeleton ≌ _root_.TopicsUA.AritySkeleton (Type w) Cardinal.aleph0)
      (L : LawvereTheory.{v}) (e : IsoCat L.Obj T.targetᵒᵖ),
      Function.Bijective a.functor.obj ∧
        Nonempty (a.functor ⋙ _root_.TopicsUA.AritySkeleton.inclusion
          (Type w) Cardinal.aleph0 ≅ finiteSets.{w}) ∧
        L.J ⋙ e.functor = a.functor.op ⋙ T.j.op

def lawvereColimitCriterion : Prop :=
  ∀ L : LawvereTheory.{v},
    Function.Bijective L.J.rightOp.obj ∧
      PreservesArityColimits Cardinal.aleph0.{w} L.J.rightOp

def lawvereZero : Prop :=
  ∀ {B : Type u} [Category.{v} B] (j : FinSetSkeleton ⥤ B),
    PreservesArityColimits Cardinal.aleph0.{w} j →
      Nonempty (IsTerminal (op (j.obj (FinSetSkeleton.mk 0))))

/-- Strict triangles correspond to the usual arity-fixing morphisms. -/
def lawvereMorphisms : Prop :=
  ∀ {B₁ : Type u} [Category.{v} B₁] {B₂ : Type u} [Category.{v} B₂]
    (j : FinSetSkeleton ⥤ B₁) (k : FinSetSkeleton ⥤ B₂)
    (L K : LawvereTheory.{v}) (e : IsoCat L.Obj B₁ᵒᵖ) (d : IsoCat K.Obj B₂ᵒᵖ)
    (_he : L.J ⋙ e.functor = j.op) (_hd : K.J ⋙ d.functor = k.op) (H : B₁ ⥤ B₂),
      j ⋙ H = k ↔
        ∃! Q : L.Morphism K, Specs.UniversalAlgebra.LawvereTheory.toFunctor Q = e.functor ⋙ H.op ⋙ d.inverse

/-- Model transport is precomposition with the underlying labelled isomorphism. -/
def lawvereModels : Prop :=
  ∀ {A : Type w} [SmallCategory A] (a : FinSetSkeleton ≌ A)
    {B : Type u} [Category.{v} B] (j : A ⥤ B)
    (L : LawvereTheory.{v}) (e : IsoCat L.Obj Bᵒᵖ) (_he : L.J ⋙ e.functor = a.functor.op ⋙ j.op),
    ∃ E : OrdinaryTheory.ModelCategory Cardinal.aleph0.{w} j ≌
        (L.modelProperty.{v, w}).FullSubcategory,
      E.functor ⋙ (L.modelProperty.{v, w}).ι =
        (OrdinaryTheory.isModel Cardinal.aleph0.{w} j).ι ⋙
          (Functor.whiskeringLeft L.Obj Bᵒᵖ (Type w)).obj e.functor

/-- The two monad predicates select the same objects and retain all monad morphisms. -/
def finitaryMonadCriterion : Prop :=
  ∀ T : Monad (Type w),
    T.toFunctor.IsCardinalAccessible Cardinal.aleph0.{w} ↔ finitarySetMonadProperty T

abbrev ofMonad := @Specs.UniversalAlgebra.FiniteKleisliLawvereTheory.ofMonad

open Specs.UniversalAlgebra.FiniteKleisliLawvereTheory (kleisliHomEquiv)

/-- The usual theory of a monad has precisely the reversed finite Kleisli arrows
and its pure functor is the finite-set inclusion followed by the Kleisli functor. -/
def finiteKleisliPresentation : Prop :=
  ∀ T : Monad (Type w),
    ∃ e : IsoCat (ofMonad T).Obj (FiniteKleisli T)ᵒᵖ,
      ((ofMonad T).J ⋙ e.functor ⋙ (inducedFunctor (kleisliObj T)).op) =
        (finiteSets ⋙ Kleisli.Adjunction.toKleisli T).op ∧
      (∀ X : (ofMonad T).Obj, e.functor.obj X = op X.arity) ∧
      (∀ {n m : Nat} (f : (ofMonad T).Hom n m),
        HEq (e.functor.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f).unop.hom
          (kleisliHomEquiv T f))

open Specs.UniversalAlgebra.FinitaryMonadModelEquivalence (IsComparison)
open Specs.UniversalAlgebra.ReconstructFinitaryMonadAction (MonadModel)
open Specs.UniversalAlgebra.LawvereModelCoordinates (chosenPower chosenPowerEquiv)
open Specs.UniversalAlgebra.FiniteTheoryMonadMorphisms (toTheoryHom)

/-- In the finite Kleisli coordinates the CA06 action on an algebra is the
MathGenome comparison, including its action on algebra maps and restriction. -/
def finiteKleisliSemantics : Prop :=
  ∀ (T : Monad (Type w)) (e : T.Algebra ≌ MonadModel T) (_he : IsComparison e),
    e.functor ⋙ Specs.UniversalAlgebra.LawvereTheory.underlying (ofMonad T) = T.forget ∧
    (∀ (A : T.Algebra) (n m : Nat) (f : (ofMonad T).Hom n m),
      HEq ((e.functor.obj A).obj.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f)
        (↾fun y : chosenPower A.A n => chosenPowerEquiv A.A m
          (componentsEquiv.symm ((kleisliHomEquiv T f).of ≫
            T.map (componentsEquiv ((chosenPowerEquiv A.A n).symm y)) ≫ A.a)))) ∧
    (∀ {A B : T.Algebra} (g : A ⟶ B) (n : Nat),
      HEq ((e.functor.map g).hom.app ((ofMonad T).obj n))
        (↾fun y : chosenPower A.A n => chosenPowerEquiv B.A n
          (componentsEquiv.symm (componentsEquiv ((chosenPowerEquiv A.A n).symm y) ≫ g.f)))) ∧
    (∀ (U : Monad (Type w)) (p : T ⟶ U) (A : U.Algebra) (n m : Nat)
      (f : (ofMonad T).Hom n m) (x : Arity n ⟶ A.A),
        (kleisliHomEquiv T f).of ≫ T.map x ≫ ((Monad.algebraFunctorOfMonadHom p).obj A).a =
          (kleisliHomEquiv U ((toTheoryHom p).map f)).of ≫ U.map x ≫ A.a)

section FreeArities

open _root_.TopicsUA.OrdinaryMonadTheory (FreeArity pureArity homEquiv)
open _root_.TopicsUA.AritySkeleton (inclusion)
open Specs.TopicsUA.OrdinaryMonadTheory (AlgebraModelFormula ChangeFormula nerveEquiv)

private abbrev SetArities := _root_.TopicsUA.AritySkeleton (Type w) Cardinal.aleph0
private noncomputable abbrev setInclusion := inclusion (Type w) Cardinal.aleph0
private noncomputable abbrev setNerve :=
  Specs.TopicsUA.AritySkeleton.nerveValue (Type w) Cardinal.aleph0
private abbrev SetMonad := Monad (Type w)

variable (a : FinSetSkeleton ≌ SetArities.{w})
  (α : a.functor ⋙ setInclusion ≅ finiteSets.{w}) (T : SetMonad.{w})

/-- Compare the two labelled free-algebra theories using the chosen arity isomorphism. -/
structure FreeArityComparison where
  theory : IsoCat (ofMonad T).Obj (FreeArity setInclusion T)ᵒᵖ
  label (n : Nat) : theory.functor.obj ((ofMonad T).obj n) =
    op (a.functor.obj (FinSetSkeleton.mk n))
  pure : (ofMonad T).J ⋙ theory.functor = a.functor.op ⋙ (pureArity setInclusion T).op
  arrow {n m : Nat} (f : (ofMonad T).Hom n m) :
    homEquiv setInclusion T
      (a.functor.obj (FinSetSkeleton.mk m)) (a.functor.obj (FinSetSkeleton.mk n))
      (eqToHom (congrArg unop (label m)).symm ≫
        (theory.functor.map (X := (ofMonad T).obj n) (Y := (ofMonad T).obj m) f).unop ≫
        eqToHom (congrArg unop (label n))) =
      α.hom.app (FinSetSkeleton.mk m) ≫ (kleisliHomEquiv T f).of ≫
        T.map (α.inv.app (FinSetSkeleton.mk n))

def finiteFreeArityComparison : Prop :=
  ∀ (a : FinSetSkeleton ≌ SetArities.{w}) (α : a.functor ⋙ setInclusion ≅ finiteSets.{w}),
    Function.Bijective a.functor.obj →
    ∀ T : SetMonad.{w}, Nonempty (FreeArityComparison a α T)

variable {a α T}

private abbrev AlgebraPresheaves (T : SetMonad.{w}) :=
  T.Algebra ⥤ (FreeArity setInclusion T)ᵒᵖ ⥤ Type w

private abbrev RestrictsToNerve (M : AlgebraPresheaves T) :=
  M ⋙ OrdinaryTheory.restriction (pureArity setInclusion T) ≅ T.forget ⋙ setNerve

private noncomputable def transportModel (c : FreeArityComparison a α T)
    (M : AlgebraPresheaves T) :=
  M ⋙ (Functor.whiskeringLeft _ _ (Type w)).obj c.theory.functor

/-- The transported CA06 model is MathGenome's evaluated model, naturally in
algebras and at every labelled power. At arity one the coordinate is the carrier. -/
def finiteFreeArityModels : Prop :=
  ∀ {a : FinSetSkeleton ≌ SetArities.{w}} {α : a.functor ⋙ setInclusion ≅ finiteSets.{w}}
    {T : SetMonad.{w}} (c : FreeArityComparison a α T)
    (M : AlgebraPresheaves T) (ρ : RestrictsToNerve M),
    AlgebraModelFormula M ρ →
    ∀ (e : T.Algebra ≌ MonadModel T) (he : IsComparison e),
      ∃ β : transportModel c M ≅ e.functor ⋙ (ofMonad T).modelProperty.ι,
        ∀ (X : T.Algebra) (n : Nat)
          (z : (M.obj X).obj (c.theory.functor.obj ((ofMonad T).obj n))),
          ((β.hom.app X).app ((ofMonad T).obj n) ≫ eqToHom (he.powers X n)) z =
            chosenPowerEquiv X.A n (componentsEquiv.symm
              (α.inv.app (FinSetSkeleton.mk n) ≫
                nerveEquiv (Type w) Cardinal.aleph0 X.A (a.functor.obj (FinSetSkeleton.mk n))
                  (((ρ.hom.app X).app (op (a.functor.obj (FinSetSkeleton.mk n))))
                    ((M.obj X).map (eqToHom (c.label n)) z))))

/-- The theory comparison intertwines the two maps induced by a monad morphism. -/
def finiteFreeArityChange : Prop :=
  ∀ {a : FinSetSkeleton ≌ SetArities.{w}} {α : a.functor ⋙ setInclusion ≅ finiteSets.{w}}
    {T U : SetMonad.{w}} (cT : FreeArityComparison a α T) (cU : FreeArityComparison a α U)
    (p : T ⟶ U) (F : FreeArity setInclusion T ⥤ FreeArity setInclusion U)
    (comm : pureArity setInclusion T ⋙ F = pureArity setInclusion U),
    ChangeFormula p F comm →
    cT.theory.functor ⋙ F.op =
      Specs.UniversalAlgebra.LawvereTheory.toFunctor (toTheoryHom p) ⋙ cU.theory.functor

end FreeArities

end Specs.TopicsUA.FinitaryPowerPresentation

namespace Specs.TopicsUA.FinitaryPowerPresentation

def finiteSetsType := FinSetSkeleton ⥤ Type w
abbrev finiteSetsValue : finiteSetsType.{w} := finiteSets

def setPowerType := Type w → FinSetSkeletonᵒᵖ ⥤ Type w
abbrev setPowerValue : setPowerType.{w} := setPower

end Specs.TopicsUA.FinitaryPowerPresentation
