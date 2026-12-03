import Mathlib.AlgebraicTopology.DoldKan.Normalized
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Functor
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Functor.Currying

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive AlgebraicTopology Opposite
open scoped Simplicial

namespace KTheoryFoundations.BisimplicialNormalizationSpec

abbrev BisimplicialObject (C : Type*) [Category* C] := SimplicialObject (SimplicialObject C)
abbrev down := ComplexShape.down ℕ
abbrev Bicomplex (C : Type*) [Category* C] [HasZeroMorphisms C] :=
  HomologicalComplex₂ C down down

/-- Bidegrees that contribute to total degree `n`. -/
abbrev Bidegree (n : ℕ) := {i : ℕ × ℕ // i.1 + i.2 = n}

instance (n : ℕ) : Finite (Bidegree n) :=
  Finite.of_injective (fun i => (⟨i.1.1, by have := i.2; omega⟩ : Fin (n + 1))) (by
    intro ⟨⟨p, q⟩, hp⟩ ⟨⟨r, s⟩, hr⟩ h
    have he := congrArg Fin.val h
    simp only at he
    have : q = s := by omega
    subst r
    subst s
    rfl)

variable (C : Type*) [Category* C]

/-- The diagonal evaluates both simplicial variables at the same simplex. -/
abbrev diagonal : BisimplicialObject C ⥤ SimplicialObject C :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ C).obj (Functor.diag SimplexCategoryᵒᵖ)

variable [Abelian C]

instance (K : Bicomplex C) : HomologicalComplex₂.HasTotal K down := fun n =>
  (inferInstance : HasCoproduct (fun i : Bidegree n => (K.X i.1.1).X i.1.2))

abbrev rawDiagonal := diagonal C ⋙ alternatingFaceMapComplex C
abbrev normalizedDiagonal := diagonal C ⋙ normalizedMooreComplex C

abbrev rawDouble : BisimplicialObject C ⥤ Bicomplex C :=
  (SimplicialObject.whiskering _ _).obj (alternatingFaceMapComplex C) ⋙
    alternatingFaceMapComplex (ChainComplex C ℕ)

abbrev normalizedDouble : BisimplicialObject C ⥤ Bicomplex C :=
  (SimplicialObject.whiskering _ _).obj (normalizedMooreComplex C) ⋙
    normalizedMooreComplex (ChainComplex C ℕ)

abbrev total : Bicomplex C ⥤ ChainComplex C ℕ :=
  HomologicalComplex₂.totalFunctor C down down down

abbrev rawTotal := rawDouble C ⋙ total C
abbrev normalizedTotal := normalizedDouble C ⋙ total C

/-- The canonical projection defined by the Dold–Kan idempotent. -/
def mooreProjection : alternatingFaceMapComplex C ⟶ normalizedMooreComplex C where
  app := DoldKan.PInftyToNormalizedMooreComplex
  naturality _ _ f := DoldKan.PInftyToNormalizedMooreComplex_naturality f

abbrev diagonalInclusion : normalizedDiagonal C ⟶ rawDiagonal C :=
  Functor.whiskerLeft (diagonal C) (inclusionOfMooreComplex C)

abbrev diagonalProjection : rawDiagonal C ⟶ normalizedDiagonal C :=
  Functor.whiskerLeft (diagonal C) (mooreProjection C)

abbrev doubleInclusion : normalizedDouble C ⟶ rawDouble C :=
  (SimplicialObject.whiskering _ _).map (inclusionOfMooreComplex C) ◫
    inclusionOfMooreComplex (ChainComplex C ℕ)

abbrev doubleProjection : rawDouble C ⟶ normalizedDouble C :=
  (SimplicialObject.whiskering _ _).map (mooreProjection C) ◫
    mooreProjection (ChainComplex C ℕ)

abbrev totalInclusion : normalizedTotal C ⟶ rawTotal C :=
  Functor.whiskerRight (doubleInclusion C) (total C)

abbrev totalProjection : rawTotal C ⟶ normalizedTotal C :=
  Functor.whiskerRight (doubleProjection C) (total C)

abbrev bidegreeObj (X : BisimplicialObject C) (p q : ℕ) : C :=
  (X.obj (op ⦋p⦌)).obj (op ⦋q⦌)

abbrev rawInjection (X : BisimplicialObject C) (p q n : ℕ) (h : p + q = n) :
    bidegreeObj C X p q ⟶ ((rawTotal C).obj X).X n :=
  HomologicalComplex₂.ιTotal ((rawDouble C).obj X) down p q n h

def splittingsType : Prop :=
  diagonalInclusion C ≫ diagonalProjection C = 𝟙 (normalizedDiagonal C) ∧
  doubleInclusion C ≫ doubleProjection C = 𝟙 (normalizedDouble C) ∧
  totalInclusion C ≫ totalProjection C = 𝟙 (normalizedTotal C)

/-- Both normalizations have no effect at `(0,0)`. For the total, the
identification with the original object uses the `(0,0)` injection. -/
def degreeZeroType : Prop :=
  ∀ X : BisimplicialObject C,
    IsIso (rawInjection C X 0 0 0 rfl) ∧
    IsIso ((diagonalInclusion C).app X |>.f 0) ∧
    ((diagonalProjection C).app X).f 0 ≫ ((diagonalInclusion C).app X).f 0 =
      𝟙 (bidegreeObj C X 0 0) ∧
    IsIso ((totalInclusion C).app X |>.f 0) ∧
    ((totalProjection C).app X).f 0 ≫ ((totalInclusion C).app X).f 0 =
      𝟙 (((rawTotal C).obj X).X 0)

/-- The actual raw total injections form a coproduct cocone. -/
def rawCoproductType : Prop :=
  ∀ (X : BisimplicialObject C) (n : ℕ),
    Nonempty (IsColimit
      (Cofan.mk (((rawTotal C).obj X).X n)
        (fun i : Bidegree n => rawInjection C X i.1.1 i.1.2 n i.2)))

/-- The restriction of the raw total differential to each summand. A
boundary term at outer or inner degree zero vanishes by the chain shape. -/
def signedDifferentialType : Prop :=
  ∀ (X : BisimplicialObject C) (p q n m : ℕ) (h : p + q = n),
    let K := (rawDouble C).obj X
    rawInjection C X p q n h ≫ ((rawTotal C).obj X).d n m =
      ((K.d p (down.next p)).f q ≫ HomologicalComplex₂.ιTotalOrZero K down (down.next p) q m) +
      ((-1 : ℤˣ) ^ p) • ((K.X p).d q (down.next q) ≫ HomologicalComplex₂.ιTotalOrZero K down p (down.next q) m)

variable {C} {D : Type*} [Category* D] [Abelian D]

abbrev postcompose (F : C ⥤ D) : BisimplicialObject C ⥤ BisimplicialObject D :=
  (SimplicialObject.whiskering _ _).obj ((SimplicialObject.whiskering _ _).obj F)

/-- The chain isomorphisms are natural in the bisimplicial object.
Their squares specify the actual inclusion and projection, and their
raw maps identify diagonal objects and total coproduct injections. -/
def changeOfCategoryType (F : C ⥤ D) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteCoproducts F] : Prop :=
  ∃ (rd : rawDiagonal C ⋙ F.mapHomologicalComplex down ≅ postcompose F ⋙ rawDiagonal D)
    (nd : normalizedDiagonal C ⋙ F.mapHomologicalComplex down ≅
      postcompose F ⋙ normalizedDiagonal D)
    (rt : rawTotal C ⋙ F.mapHomologicalComplex down ≅ postcompose F ⋙ rawTotal D)
    (nt : normalizedTotal C ⋙ F.mapHomologicalComplex down ≅ postcompose F ⋙ normalizedTotal D),
    Functor.whiskerRight (diagonalInclusion C) (F.mapHomologicalComplex down) ≫ rd.hom =
      nd.hom ≫ Functor.whiskerLeft (postcompose F) (diagonalInclusion D) ∧
    Functor.whiskerRight (diagonalProjection C) (F.mapHomologicalComplex down) ≫ nd.hom =
      rd.hom ≫ Functor.whiskerLeft (postcompose F) (diagonalProjection D) ∧
    Functor.whiskerRight (totalInclusion C) (F.mapHomologicalComplex down) ≫ rt.hom =
      nt.hom ≫ Functor.whiskerLeft (postcompose F) (totalInclusion D) ∧
    Functor.whiskerRight (totalProjection C) (F.mapHomologicalComplex down) ≫ nt.hom =
      rt.hom ≫ Functor.whiskerLeft (postcompose F) (totalProjection D) ∧
    (∀ (X : BisimplicialObject C) (n : ℕ),
      (rd.hom.app X).f n = 𝟙 (F.obj (bidegreeObj C X n n))) ∧
    ∀ (X : BisimplicialObject C) (p q n : ℕ) (h : p + q = n),
      F.map (rawInjection C X p q n h) ≫ (rt.hom.app X).f n =
        rawInjection D ((postcompose F).obj X) p q n h

/-- The original bisimplicial diagram evaluated at each index, with the
maps given by evaluation of its coefficient diagrams. -/
abbrev evaluatedBisimplicial {J : Type*} [Category* J]
    (X : BisimplicialObject (J ⥤ C)) : J ⥤ BisimplicialObject C :=
  evaluation J C ⋙ SimplicialObject.whiskering _ _ ⋙ SimplicialObject.whiskering _ _ ⋙
    (evaluation _ _).obj X

/-- Naturality also holds in the evaluation index, which can be a product
of the categories of simplicial input and of coefficients. -/
def evaluationType (J C : Type*) [Category* J] [Category* C] [Abelian C] : Prop :=
  ∀ X : BisimplicialObject (J ⥤ C),
    Nonempty ((((rawDiagonal (J ⥤ C)).obj X).asFunctor) ≅
      evaluatedBisimplicial X ⋙ rawDiagonal C) ∧
    Nonempty ((((normalizedDiagonal (J ⥤ C)).obj X).asFunctor) ≅
      evaluatedBisimplicial X ⋙ normalizedDiagonal C) ∧
    Nonempty ((((rawTotal (J ⥤ C)).obj X).asFunctor) ≅
      evaluatedBisimplicial X ⋙ rawTotal C) ∧
    Nonempty ((((normalizedTotal (J ⥤ C)).obj X).asFunctor) ≅
      evaluatedBisimplicial X ⋙ normalizedTotal C)

section BindingStatements

universe v u v' u'

def splittingsStatement : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A], splittingsType A

def degreeZeroStatement : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A], degreeZeroType A

def rawCoproductStatement : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A], rawCoproductType A

def signedDifferentialStatement : Prop :=
  ∀ (A : Type u) [Category.{v} A] [Abelian A], signedDifferentialType A

def changeOfCategoryStatement : Prop :=
  ∀ {A : Type u} [Category.{v} A] [Abelian A]
    {B : Type u'} [Category.{v'} B] [Abelian B] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteCoproducts F] [PreservesFiniteLimits F], changeOfCategoryType F

def evaluationStatement : Prop :=
  ∀ (J : Type u) (A : Type u') [Category.{v} J] [Category.{v'} A] [Abelian A],
    evaluationType J A

end BindingStatements

end KTheoryFoundations.BisimplicialNormalizationSpec
