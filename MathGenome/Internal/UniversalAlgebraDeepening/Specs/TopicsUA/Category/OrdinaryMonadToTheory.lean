import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryArityDensity
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryTheoryDefinitions
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.OrdinaryPresheafMonad
import Mathlib.CategoryTheory.Monad.Algebra

open CategoryTheory CategoryTheory.Limits Opposite

universe w v u

namespace TopicsUA.OrdinaryMonadTheory

section FreeArities

variable {E : Type u} [Category.{v} E] [LocallySmall.{w} E]
  {A : Type w} [SmallCategory A] (i : A ⥤ E) (P : Monad E)

local instance : LocallySmall.{w} P.Algebra := locallySmall_of_faithful P.forget

/-- The free algebras, with one object for each arity label. -/
noncomputable def freeDiagram : @Functor A _ (ShrinkHoms P.Algebra) (ShrinkHoms.instCategory.{w} _) :=
  i ⋙ P.free ⋙ ShrinkHoms.functor.{w} P.Algebra

/-- Labels are retained even if distinct arities induce the same free algebra. -/
abbrev FreeArity : Type w :=
  InducedCategory (ShrinkHoms P.Algebra) (freeDiagram i P).obj

noncomputable instance freeArityCategory : SmallCategory (FreeArity i P) :=
  inferInstanceAs (SmallCategory (InducedCategory (ShrinkHoms P.Algebra) (freeDiagram i P).obj))

/-- The pure arrows between labels are induced by the free algebra functor. -/
noncomputable def pureArity : A ⥤ FreeArity i P where
  obj a := a
  map f := InducedCategory.homMk ((freeDiagram i P).map f)
  map_id a := InducedCategory.hom_ext ((freeDiagram i P).map_id a)
  map_comp f g := InducedCategory.hom_ext ((freeDiagram i P).map_comp f g)

/-- The fully faithful inclusion of the labelled free algebras. -/
noncomputable def intoAlgebras : FreeArity i P ⥤ P.Algebra :=
  inducedFunctor (freeDiagram i P).obj ⋙ ShrinkHoms.inverse.{w} P.Algebra

/-- The free adjunction identifies homs with Kleisli arrows. -/
noncomputable def homEquiv (a b : FreeArity i P) :
    (a ⟶ b) ≃ ((i).obj a ⟶ P.obj ((i).obj b)) :=
  (InducedCategory.homEquiv.trans (equivShrink _).symm).trans
    (P.adj.homEquiv ((i).obj a) (P.free.obj ((i).obj b)))

end FreeArities

end TopicsUA.OrdinaryMonadTheory

namespace Specs.TopicsUA.OrdinaryMonadTheory

open _root_.TopicsUA.AritySkeleton
open _root_.TopicsUA.OrdinaryMonadTheory
open _root_.TopicsUA.OrdinaryPresheaf
open Specs.TopicsUA.OrdinaryTheory (isModel)

variable (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [IsCardinalLocallyPresentable E κ]

local notation "A" => _root_.TopicsUA.AritySkeleton E κ
local notation "i" => inclusion E κ
local notation "N" => Specs.TopicsUA.AritySkeleton.nerveValue E κ

/-- Two presentations of an element of the restricted Yoneda nerve. -/
noncomputable abbrev nerveEquiv (X : E) (a : A) :
    ((N).obj X).obj (op a) ≃ ((i).obj a ⟶ X) := shrinkYonedaObjObjEquiv

def PurePreservesAt : Prop :=
  ∀ P : Monad E, PreservesArityColimits κ (pureArity i P)

def FreeArityFormulasAt : Prop :=
  ∀ (P : Monad E),
    (∀ a : FreeArity i P, homEquiv i P a a (𝟙 a) = P.η.app ((i).obj a)) ∧
    (∀ (a b : A) (f : a ⟶ b),
      homEquiv i P ((pureArity i P).obj a) ((pureArity i P).obj b) ((pureArity i P).map f) =
        (i).map f ≫ P.η.app ((i).obj b)) ∧
    (∀ (a b c : FreeArity i P) (h : a ⟶ b) (k : b ⟶ c),
      homEquiv i P a c (h ≫ k) =
        homEquiv i P a b h ≫ P.map (homEquiv i P b c k) ≫ P.μ.app ((i).obj c)) ∧
    (intoAlgebras i P).Full ∧ (intoAlgebras i P).Faithful ∧
      pureArity i P ⋙ intoAlgebras i P = i ⋙ P.free

variable {E κ}

/-- The value formula determining the comparison out of the balanced quotient. -/
def ComparisonFormula {P : Monad E}
    (c : N ⋙ (presheafMonad.{w, w, w, w, w} (pureArity i P)).toFunctor ⟶ P.toFunctor ⋙ N) : Prop :=
  ∀ (X : E) (a b : A) (z : ((N).obj X).obj (op b))
    (h : (pureArity i P).obj a ⟶ (pureArity i P).obj b),
    nerveEquiv E κ (P.obj X) a ((c.app X).app (op a) (ofPair (pureArity i P) z h)) =
      homEquiv i P _ _ h ≫ P.map (nerveEquiv E κ X b z)

/-- Compatibility with the unit and multiplication before restricting through the nerve. -/
def ComparisonLaws {P : Monad E}
    (c : N ⋙ (presheafMonad.{w, w, w, w, w} (pureArity i P)).toFunctor ⟶ P.toFunctor ⋙ N) : Prop :=
  let S := presheafMonad.{w, w, w, w, w} (pureArity i P)
  ∀ X : E,
    S.η.app ((N).obj X) ≫ c.app X = (N).map (P.η.app X) ∧
    S.μ.app ((N).obj X) ≫ c.app X =
      S.map (c.app X) ≫ c.app (P.obj X) ≫ (N).map (P.μ.app X)

variable (E κ)

def ComparisonExistsAt : Prop :=
  ∀ (P : Monad E) [P.toFunctor.IsCardinalAccessible κ],
    ∃ e : N ⋙ (presheafMonad.{w, w, w, w, w} (pureArity i P)).toFunctor ≅ P.toFunctor ⋙ N,
      ComparisonFormula e.hom ∧ ComparisonLaws e.hom

variable {E κ}

/-- The presheaf associated to each algebra has the specified action on the nose on arities. -/
def AlgebraModelFormula {P : Monad E} (M : P.Algebra ⥤ (FreeArity i P)ᵒᵖ ⥤ Type w)
    (e : M ⋙ restriction (pureArity i P) ≅ P.forget ⋙ N) : Prop :=
  ∀ (X : P.Algebra) (a b : A) (h : (pureArity i P).obj a ⟶ (pureArity i P).obj b)
    (z : (M.obj X).obj (op ((pureArity i P).obj b))),
    nerveEquiv E κ X.A a ((e.hom.app X).app (op a) ((M.obj X).map h.op z)) =
      homEquiv i P _ _ h ≫
        P.map (nerveEquiv E κ X.A b ((e.hom.app X).app (op b) z)) ≫ X.a

variable (E κ)

def AlgebraModelExistsAt : Prop :=
  ∀ (P : Monad E),
    ∃ (M : P.Algebra ⥤ (FreeArity i P)ᵒᵖ ⥤ Type w)
      (e : M ⋙ restriction (pureArity i P) ≅ P.forget ⋙ N),
      AlgebraModelFormula M e ∧ ∀ X : P.Algebra, isModel κ (pureArity i P) (M.obj X)

variable {E κ}

def ChangeFormula {P Q : Monad E} (p : P ⟶ Q)
    (F : FreeArity i P ⥤ FreeArity i Q) (comm : pureArity i P ⋙ F = pureArity i Q) : Prop :=
  ∀ (a b : A) (h : (pureArity i P).obj a ⟶ (pureArity i P).obj b),
    homEquiv i Q _ _ (eqToHom (Functor.congr_obj comm a).symm ≫
        F.map h ≫ eqToHom (Functor.congr_obj comm b)) =
      homEquiv i P _ _ h ≫ p.app ((i).obj b)

variable (E κ)

/-- On strict triangles the comparison sends the changed representative to the same
arrow as the component of the monad morphism. -/
def ChangeExistsAt : Prop :=
  ∀ {P Q : Monad E} (p : P ⟶ Q),
    ∃ (F : FreeArity i P ⥤ FreeArity i Q) (comm : pureArity i P ⋙ F = pureArity i Q),
      ChangeFormula p F comm ∧
      ∀ (cP : N ⋙ (presheafMonad.{w, w, w, w, w} (pureArity i P)).toFunctor ⟶ P.toFunctor ⋙ N)
        (cQ : N ⋙ (presheafMonad.{w, w, w, w, w} (pureArity i Q)).toFunctor ⟶ Q.toFunctor ⋙ N),
        ComparisonFormula cP → ComparisonFormula cQ →
        ∀ X : E,
          (triangleNatTrans.{w, w, w, w, w, w} (pureArity i P) F).app ((N).obj X) ≫
              eqToHom (congrArg (fun j => (presheafMonad.{w, w, w, w, w} j).obj ((N).obj X)) comm) ≫ cQ.app X =
            cP.app X ≫ (N).map (p.app X)

section Expected


def PurePreserves : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], PurePreservesAt E κ

def FreeArityFormulas : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], FreeArityFormulasAt E κ

def ComparisonExists : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], ComparisonExistsAt E κ

def AlgebraModelExists : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], AlgebraModelExistsAt E κ

def ChangeExists : Prop :=
  ∀ (E : Type u) [Category.{v} E] (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [IsCardinalLocallyPresentable E κ], ChangeExistsAt E κ

end Expected

end Specs.TopicsUA.OrdinaryMonadTheory
