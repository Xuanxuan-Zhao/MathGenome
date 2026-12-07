import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalSchemeEquivalence
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReducedAffineProducts
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open IsLocalRing (closedPoint)
open Specs.SchemeFoundations.ClassicalPrevarieties
open Specs.SchemeFoundations.ClassicalComparisonMorphisms
open Specs.SchemeFoundations.FiniteTypeMorphisms
open Specs.SchemeFoundations.FiniteTypeClosedPoints

noncomputable section

namespace Specs.SchemeFoundations.ReducedSchemeProducts

universe u

variable {k : Type u} [Field k] [IsAlgClosed k]

abbrev productScheme (X Y : ReducedFiniteType k) : Scheme.{u} :=
  pullback X.obj.hom Y.obj.hom

abbrev productScalar (X Y : ReducedFiniteType k) :
    productScheme X Y ⟶ Spec (CommRingCat.of k) :=
  pullback.fst X.obj.hom Y.obj.hom ≫ X.obj.hom

def productObject (X Y : ReducedFiniteType k)
    (h : IsReduced (productScheme X Y) ∧ isOfFiniteTypeValue (productScalar X Y)) :
    ReducedFiniteType k :=
  ⟨Over.mk (productScalar X Y), h⟩

def productFst (X Y : ReducedFiniteType k) (h) : productObject X Y h ⟶ X :=
  ObjectProperty.homMk (Over.homMk (pullback.fst X.obj.hom Y.obj.hom) rfl)

def productSnd (X Y : ReducedFiniteType k) (h) : productObject X Y h ⟶ Y :=
  ObjectProperty.homMk (Over.homMk (pullback.snd X.obj.hom Y.obj.hom) pullback.condition.symm)

def SchemeProductReducedFinite : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X Y : ReducedFiniteType k),
    IsReduced (productScheme X Y) ∧ isOfFiniteTypeValue (productScalar X Y)

/-- Finite open covers and the product charts, with their actual sheaves of regular
functions and both coordinate projections. -/
structure ProductAtlas {P Q R : Prevariety k} (p : R ⟶ P) (q : R ⟶ Q) where
  leftCount : ℕ
  rightCount : ℕ
  leftChart : Fin leftCount → AffineChart P.space
  rightChart : Fin rightCount → AffineChart Q.space
  leftCover : ∀ x : P.space, ∃ i, x ∈ Set.range (leftChart i).embedding.base
  rightCover : ∀ y : Q.space, ∃ j, y ∈ Set.range (rightChart j).embedding.base
  embedding : ∀ i j,
    affineModel (ReducedAffineProducts.affineProduct (leftChart i).algebraicSet
      (rightChart j).algebraicSet) ⟶ R.space.toPresheafedSpace
  isOpenImmersion : ∀ i j, PresheafedSpace.IsOpenImmersion (embedding i j)
  range_eq : ∀ i j, Set.range (embedding i j).base =
    p.val ⁻¹' Set.range (leftChart i).embedding.base ∩
    q.val ⁻¹' Set.range (rightChart j).embedding.base
  leftProjection : ∀ i j z x, x.val = z.val ∘ Fin.castAdd (rightChart j).dimension →
    p.val ((embedding i j).base z) = (leftChart i).embedding.base x
  rightProjection : ∀ i j z y, y.val = z.val ∘ Fin.natAdd (leftChart i).dimension →
    q.val ((embedding i j).base z) = (rightChart j).embedding.base y

abbrev fieldObject (k : Type u) [Field k] : Over (Spec (CommRingCat.of k)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of k)))

def ClosedPointsAsSections : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (X : ReducedFiniteType k),
    ∃ e : (fieldObject k ⟶ X.obj) ≃ closedPoints X.obj.left,
      ∀ f, (e f).val = f.left (closedPoint k)

def SchemeProductComparison : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (E : ReducedFiniteType k ≌ Prevariety k)
    (α : ∀ X, (E.functor.obj X).space.toPresheafedSpace ≅ closedSpace X),
    (∀ ⦃X Y⦄ (f : X ⟶ Y),
      IsComparisonMap ⟨E.functor.obj X, α X⟩ ⟨E.functor.obj Y, α Y⟩ f (E.functor.map f)) →
    ∀ (X Y : ReducedFiniteType k) (h),
      let Z := productObject X Y h
      let p := E.functor.map (productFst X Y h)
      let q := E.functor.map (productSnd X Y h)
      ∃ A : ProductAtlas p q,
        (∀ i, ∃ U : X.obj.left.Opens, IsAffineOpen U ∧
          Set.range ((A.leftChart i).embedding ≫ (α X).hom).base =
            (Subtype.val ⁻¹' (U : Set X.obj.left))) ∧
        (∀ j, ∃ V : Y.obj.left.Opens, IsAffineOpen V ∧
          Set.range ((A.rightChart j).embedding ≫ (α Y).hom).base =
            (Subtype.val ⁻¹' (V : Set Y.obj.left))) ∧
        Nonempty (IsLimit (BinaryFan.mk (P := E.functor.obj Z) p q))

/-- An algebraic product together with its chart descriptions and projection bijection. -/
structure AlgebraicProduct (P Q : Prevariety k) where
  obj : Prevariety k
  fst : obj ⟶ P
  snd : obj ⟶ Q
  atlas : ProductAtlas fst snd
  isLimit : IsLimit (BinaryFan.mk (P := obj) fst snd)
  points : Function.Bijective (fun z : obj.space => (fst.val z, snd.val z))

def ClassicalProducts : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (P Q : Prevariety k),
    Nonempty (AlgebraicProduct P Q)

open ClassicalAffineSets in
/-- The sheaf map on a classical affine chart pulls back each section by composition. -/
def AffinePointwisePullback {m n : ℕ} {Z : AlgebraicSet k m} {W : AlgebraicSet k n}
    (f : affineModel Z ⟶ affineModel W) : Prop :=
  ∀ (U : Opens W.Points) (a : AlgebraicSet.regularFunctions U)
    (x : (Opens.map f.base).obj U),
    (f.c.app (op U) a).val x = a.val ⟨f.base x.val, x.property⟩

/-- The factor maps on each chart are the coordinate projections, including
their section pullbacks and their agreement with the ambient sheaf maps. -/
def ProductChartProjections : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P Q R : Prevariety k}
    {p : R ⟶ P} {q : R ⟶ Q} (A : ProductAtlas p q),
    ∃ (l : LocalMorphism R P) (r : LocalMorphism R Q), l.val.base = p.val ∧ r.val.base = q.val ∧
      ∀ i j,
        let B := A.leftChart i
        let C := A.rightChart j
        let D := ReducedAffineProducts.affineProduct B.algebraicSet C.algebraicSet
        ∃ (s : affineModel D ⟶ affineModel B.algebraicSet)
          (t : affineModel D ⟶ affineModel C.algebraicSet),
          s ≫ B.embedding = A.embedding i j ≫ l.val ∧
          t ≫ C.embedding = A.embedding i j ≫ r.val ∧
          (∀ z : D.Points, (s.base z).val = z.val ∘ Fin.castAdd C.dimension ∧
            (t.base z).val = z.val ∘ Fin.natAdd B.dimension) ∧
          AffinePointwisePullback s ∧ AffinePointwisePullback t

/-- The gluing topology is tested in every chart with its algebraic Zariski topology. -/
def ProductTopology : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P Q R : Prevariety k}
    {p : R ⟶ P} {q : R ⟶ Q} (A : ProductAtlas p q) (S : Set R.space),
    IsOpen S ↔ ∀ i j, IsOpen ((A.embedding i j).base ⁻¹' S)

/-- The two restrictions of product charts to their common open image
are identified over the product ringed space. -/
def ProductChartOverlap : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P Q R : Prevariety k}
    {p : R ⟶ P} {q : R ⟶ Q} (A : ProductAtlas p q)
    (i i' : Fin A.leftCount) (j j' : Fin A.rightCount),
    let B : AffineChart R.space := ⟨_, _, A.embedding i j, A.isOpenImmersion i j⟩
    let C : AffineChart R.space := ⟨_, _, A.embedding i' j', A.isOpenImmersion i' j'⟩
    ∃! e : (affineModel B.algebraicSet |>.restrict (Opens.isOpenEmbedding (overlap B C))) ≅
        (affineModel C.algebraicSet |>.restrict (Opens.isOpenEmbedding (overlap C B))),
      e.hom ≫ openChartMap C (overlap C B) = openChartMap B (overlap B C)

end Specs.SchemeFoundations.ReducedSchemeProducts
