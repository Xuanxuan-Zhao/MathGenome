import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalRegularSheaf
import Mathlib.Geometry.RingedSpace.OpenImmersion
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Logic.Equiv.Fin.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Specs.SchemeFoundations.ClassicalAffineSets
open Specs.SchemeFoundations.ClassicalRegularSheaf

noncomputable section

namespace Specs.SchemeFoundations.ClassicalPrevarieties

universe u

variable {k : Type u} [Field k] {m n : ℕ}

/-- The classical affine model uses the Zariski topology and local coordinate fractions. -/
def affineModel (Z : AlgebraicSet k n) : PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k) where
  carrier := TopCat.of Z.Points
  presheaf := regularPresheaf Z

/-- An affine chart identifies its affine model with the restriction to its open image. -/
structure AffineChart (X : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)) where
  dimension : ℕ
  algebraicSet : AlgebraicSet k dimension
  embedding : affineModel algebraicSet ⟶ X.toPresheafedSpace
  isOpenImmersion : PresheafedSpace.IsOpenImmersion embedding

/-- A classical prevariety over an algebraically closed field has a finite affine open atlas. -/
structure Prevariety (k : Type u) [Field k] [IsAlgClosed k] where
  space : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)
  chartCount : ℕ
  chart : Fin chartCount → AffineChart space
  covers : ∀ x : space, ∃ (i : Fin chartCount) (y : (chart i).algebraicSet.Points),
    (chart i).embedding.base y = x

private def affineSectionEvaluation {Z : AlgebraicSet k n} (U : Opens Z.Points) (x : U) :
    CommAlgCat.of k (AlgebraicSet.regularFunctions U) ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom {
    toFun := fun s => s.val x
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_zero' := rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }

/-- Evaluation of germs of local fractions at an affine point. -/
def affineEvaluation {Z : AlgebraicSet k n} (x : Z.Points) :
    (affineModel Z).presheaf.stalk x ⟶ CommAlgCat.of k k :=
  colimit.desc ((OpenNhds.inclusion (X := TopCat.of Z.Points) x).op ⋙ (affineModel Z).presheaf) {
    pt := CommAlgCat.of k k
    ι := {
      app := fun U => affineSectionEvaluation U.unop.val ⟨x, U.unop.property⟩
      naturality := by
        intros
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun _ => rfl } }

section Prevariety

variable [IsAlgClosed k]

/-- Point evaluation is computed by transporting affine evaluation along a chart. -/
def Prevariety.stalkEvaluation (X : Prevariety k) (x : X.space) :
    X.space.presheaf.stalk x ⟶ CommAlgCat.of k k := by
  let i := (X.covers x).choose
  let y := (X.covers x).choose_spec.choose
  have h : (X.chart i).embedding.base y = x := (X.covers x).choose_spec.choose_spec
  exact eqToHom (congrArg X.space.presheaf.stalk h.symm) ≫
    (X.chart i).embedding.stalkMap y ≫ affineEvaluation y

/-- The value of a section is the evaluation of its germ. -/
def Prevariety.sectionValues (X : Prevariety k) (U : Opens X.space)
    (s : X.space.presheaf.obj (op U)) (x : U) : k :=
  X.stalkEvaluation x.val (X.space.presheaf.germ U x.val x.property s)

/-- Pointwise pullback of every regular function is again represented by a section. -/
def IsRegularMap {X Y : Prevariety k} (f : (X.space : TopCat) ⟶ (Y.space : TopCat)) : Prop :=
  ∀ (U : Opens Y.space) (s : Y.space.presheaf.obj (op U)),
    ∃ t : X.space.presheaf.obj (op ((Opens.map f).obj U)),
      ∀ x : (Opens.map f).obj U, X.sectionValues _ t x = Y.sectionValues U s ⟨f x.val, x.property⟩

abbrev RegularMap (X Y : Prevariety k) :=
  {f : (X.space : TopCat) ⟶ (Y.space : TopCat) // IsRegularMap f}

/-- Morphisms of the underlying sheafed spaces of k-algebras that are local on stalks. -/
abbrev LocalMorphism (X Y : Prevariety k) :=
  {f : X.space.toPresheafedSpace ⟶ Y.space.toPresheafedSpace //
    ∀ x : X.space, IsLocalHom (f.stalkMap x).hom.toRingHom}

def AffineEvaluationGerm : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} (Z : AlgebraicSet k n)
    (U : Opens Z.Points) (x : U) (s : AlgebraicSet.regularFunctions U),
    affineEvaluation x.val ((affineModel Z).presheaf.germ U x.val x.property s) = s.val x

def AffinePrevariety : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (Z : AlgebraicSet k n),
    ∃ X : Prevariety k, X.space.toPresheafedSpace = affineModel Z

def ChartEvaluation : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Prevariety k) (A : AffineChart X.space)
    (y : A.algebraicSet.Points),
    A.embedding.stalkMap y ≫ affineEvaluation y = X.stalkEvaluation (A.embedding.base y)

def StalkEvaluationIsLocal : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Prevariety k) (x : X.space),
    IsLocalHom (X.stalkEvaluation x).hom.toRingHom

def StalkResidueField : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Prevariety k) (x : X.space),
    ∃ h : IsLocalRing (X.space.presheaf.stalk x),
      letI := h
      ∃ e : IsLocalRing.ResidueField (X.space.presheaf.stalk x) ≃ₐ[k] k,
        ∀ a : X.space.presheaf.stalk x,
          e (IsLocalRing.residue _ a) = X.stalkEvaluation x a

def SectionValuesInjective : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Prevariety k) (U : Opens X.space),
    Function.Injective (X.sectionValues U)

def LocalMorphismPointwise : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Prevariety k} (f : LocalMorphism X Y),
    (∀ x : X.space,
      f.val.stalkMap x ≫ X.stalkEvaluation x = Y.stalkEvaluation (f.val.base x)) ∧
    ∀ (U : Opens Y.space) (s : Y.space.presheaf.obj (op U))
      (x : (Opens.map f.val.base).obj U),
      X.sectionValues _ (f.val.c.app (op U) s) x =
        Y.sectionValues U s ⟨f.val.base x.val, x.property⟩

def RegularMapEquivalence : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (X Y : Prevariety k),
    ∃ e : RegularMap X Y ≃ LocalMorphism X Y, ∀ f, (e f).val.base = f.val

end Prevariety

/-- The preimage of the other chart's open image in an affine chart. -/
def overlap {X : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)} (A B : AffineChart X) :
    Opens A.algebraicSet.Points :=
  letI := B.isOpenImmersion
  (Opens.map A.embedding.base).obj
    ((PresheafedSpace.IsOpenImmersion.opensFunctor B.embedding).obj ⊤)

/-- The map to the ambient space from the restriction of a chart to an open. -/
def openChartMap {X : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)} (A : AffineChart X)
    (U : Opens A.algebraicSet.Points) :
    (affineModel A.algebraicSet |>.restrict (Opens.isOpenEmbedding U)) ⟶ X.toPresheafedSpace :=
  (affineModel A.algebraicSet).ofRestrict (Opens.isOpenEmbedding U) ≫ A.embedding

/-- The two restrictions to the chart intersection have a unique isomorphism over X. -/
def OverlapTransition : Prop :=
  ∀ {k : Type u} [Field k] (X : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)) (A B : AffineChart X),
    ∃! e : (affineModel A.algebraicSet |>.restrict (Opens.isOpenEmbedding (overlap A B))) ≅
        (affineModel B.algebraicSet |>.restrict (Opens.isOpenEmbedding (overlap B A))),
      e.hom ≫ openChartMap B (overlap B A) = openChartMap A (overlap A B)

/-- The product in the combined affine embedding, cut out by the equations in each block. -/
def affineProduct (Z : AlgebraicSet k m) (W : AlgebraicSet k n) : AlgebraicSet k (m + n) :=
  AlgebraicSet.ofIdeal
    ((MvPolynomial.vanishingIdeal k Z.carrier).map (MvPolynomial.rename (Fin.castAdd n)).toRingHom ⊔
     (MvPolynomial.vanishingIdeal k W.carrier).map (MvPolynomial.rename (Fin.natAdd m)).toRingHom)

def AffineProductCarrier : Prop :=
  ∀ {k : Type u} [Field k] {m n : ℕ} (Z : AlgebraicSet k m) (W : AlgebraicSet k n)
    (x : Point k (m + n)),
    x ∈ (affineProduct Z W).carrier ↔ x ∘ Fin.castAdd n ∈ Z.carrier ∧ x ∘ Fin.natAdd m ∈ W.carrier

def AffineModelType := ∀ {k : Type u} [Field k] {n : ℕ}, AlgebraicSet k n →
  PresheafedSpace.{u,u+1,u} (CommAlgCat.{u} k)
def AffineChartType := ∀ {k : Type u} [Field k], SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k) → Type u
def PrevarietyType := ∀ (k : Type u) [Field k] [IsAlgClosed k], Type (u + 1)

abbrev AffineChartValue : AffineChartType.{u} := @AffineChart
abbrev PrevarietyValue : PrevarietyType.{u} := @Prevariety
def AffineEvaluationType := ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n}
    (x : Z.Points), (affineModel Z).presheaf.stalk x ⟶ CommAlgCat.of k k
def StalkEvaluationType := ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Prevariety k) (x : X.space),
    X.space.presheaf.stalk x ⟶ CommAlgCat.of k k
def SectionValuesType := ∀ {k : Type u} [Field k] [IsAlgClosed k] (X : Prevariety k) (U : Opens X.space),
    X.space.presheaf.obj (op U) → U → k
def IsRegularMapType := ∀ {k : Type u} [Field k] [IsAlgClosed k] {X Y : Prevariety k},
    ((X.space : TopCat) ⟶ (Y.space : TopCat)) → Prop
def RegularMapType := ∀ {k : Type u} [Field k] [IsAlgClosed k], Prevariety k → Prevariety k → Type u
def LocalMorphismType := ∀ {k : Type u} [Field k] [IsAlgClosed k], Prevariety k → Prevariety k → Type u
def OverlapType := ∀ {k : Type u} [Field k] {X : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)}
    (A _B : AffineChart X), Opens A.algebraicSet.Points
def OpenChartMapType := ∀ {k : Type u} [Field k] {X : SheafedSpace.{u+1,u,u} (CommAlgCat.{u} k)}
    (A : AffineChart X) (U : Opens A.algebraicSet.Points),
    (affineModel A.algebraicSet |>.restrict (Opens.isOpenEmbedding U)) ⟶ X.toPresheafedSpace
def AffineProductType := ∀ {k : Type u} [Field k] {m n : ℕ},
    AlgebraicSet k m → AlgebraicSet k n → AlgebraicSet k (m + n)

end Specs.SchemeFoundations.ClassicalPrevarieties
