import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Cohomology.OrderedCechComparison

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HomologicalComplex LinearAlgebraicGroups.Specs.OrderedCechComparison
open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.DerivedSchemeSections
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.AffineCoverCohomology

attribute [local instance] HasDerivedCategory.standard

variable {A : CommRingCat.{u}} {X : Scheme.{u}} {J : Type u}

/-- The nonempty finite intersections, including those equal to the empty open. -/
def AffineIntersections [LinearOrder J] (U : J → X.Opens) : Prop :=
  ∀ (n : ℕ) (e : Fin (n + 1) ↪o J), IsAffineOpen (tupleOpen U e)

def affineIntersectionsType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) [IsSeparated p]
    {J : Type u} [LinearOrder J] (U : J → X.Opens),
    (∀ i, IsAffineOpen (U i)) → AffineIntersections U

def orderedCechType :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (_p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J], (J → X.Opens) →
      X.Modules ⥤ CochainComplex (ModuleCat.{u} A) ℕ

/-- In degree n this is the product over increasing (n+1)-tuples.
The differential uses signed deletion and restriction. -/
def orderedCechValue : orderedCechType.{u} :=
  fun {_ _} p {_} _ U => sheafCechFunctor (X := Over.mk p) U

/-- Extend the bounded ordered complex by zero to integer degrees. -/
abbrev cechModel [LinearOrder J] (p : X ⟶ Spec A) (U : J → X.Opens) (F : X.Modules) :=
  ((orderedCechValue p U).obj F).extend intEmbedding

def cechBoundedType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens)
    (F : X.Modules) (n : ℤ),
    (n < 0 ∨ (Fintype.card J : ℤ) ≤ n) → IsZero ((cechModel p U F).X n)

/-- The two descriptions of restriction along the structural map of the base. -/
theorem groundRingHomOpen_eq (p : X ⟶ Spec A) (W : X.Opens) :
    groundRingHomOpen (Over.mk p) W = ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ W le_top).hom := by
  change (X.presheaf.map W.leTop.op).hom.comp
    (((Scheme.ΓSpecIso A).inv ≫ p.appTop).hom) = _
  rw [← CommRingCat.hom_comp, Category.assoc]
  rfl

theorem sectionsFunctor_eq (p : X ⟶ Spec A) :
    sectionsFunctor (Over.mk p) = sections (⊤ : X.Opens) ⋙ baseScalars p ⊤ := by
  have h := (groundRingHomOpen_top (Over.mk p)).symm.trans (groundRingHomOpen_eq p ⊤)
  change SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
    ModuleCat.restrictScalars (groundRingHom (Over.mk p)) =
    SheafOfModules.evaluation X.ringCatSheaf (op ⊤) ⋙
    ModuleCat.restrictScalars (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top).hom)
  rw [h]

/-- Canonical change from derived global sections after restriction of scalars
to the specified cohomology with its base-ring action. -/
def sectionCohomologyIso (p : X ⟶ Spec A) (q : ℕ) :
    cohomology (Over.mk p) q ≅ baseCohomologyValue p ⊤ q :=
  rightDerivedIso (eqToIso (sectionsFunctor_eq p)) q ≪≫
    rightDerivedPostcompose (sections (⊤ : X.Opens)) (baseScalars p ⊤) q

abbrev sectionModel (p : X ⟶ Spec A) {F : X.Modules} (I : InjectiveResolution F) :=
  (((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extend
    intEmbedding

abbrev totalModel [LinearOrder J] (p : X ⟶ Spec A) (U : J → X.Opens)
    {F : X.Modules} (I : InjectiveResolution F) :=
  (extendDouble (resolutionDouble (X := Over.mk p) U I.cocomplex)).total (.up ℤ)

abbrev derivedGlobalSections (p : X ⟶ Spec A) (F : X.Modules) :=
  DerivedCategory.Plus.ι.obj
    ((derivedBaseSectionsValue p ⊤).obj ((DerivedCategory.Plus.singleFunctor X.Modules 0).obj F))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 650000 in
/-- The two quasi-isomorphisms into the actual total complex, with their
components on the axes and their induced comparison on cohomology. -/
def IsResolutionComparison [LinearOrder J] (p : X ⟶ Spec A) (U : J → X.Opens)
    {F : X.Modules} (I : InjectiveResolution F)
    (e : ∀ q : ℕ, (baseCohomologyValue p ⊤ q).obj F ≅ ((orderedCechValue p U).obj F).homology q) :
    Prop :=
  let C := (orderedCechValue p U).obj F
  let G := ((sectionsFunctor (Over.mk p)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex
  let K := resolutionDouble (X := Over.mk p) U I.cocomplex
  let D := extendDouble K
  ∃ (a : sectionModel p I ⟶ totalModel p U I) (b : cechModel p U F ⟶ totalModel p U I),
    QuasiIso a ∧ QuasiIso b ∧
    (∀ q : ℕ, a.f (q : ℤ) =
      (G.extendXIso intEmbedding (by simp [intEmbedding])).hom ≫
        sectionAugmentation (X := Over.mk p) U (I.cocomplex.X q) ≫
        (doubleComponentIso K 0 q).inv ≫
        D.ιTotal (.up ℤ) 0 (q : ℤ) (q : ℤ) (by change 0 + (q : ℤ) = q; simp)) ∧
    (∀ k : ℕ, b.f (k : ℤ) =
      (C.extendXIso intEmbedding (by simp [intEmbedding])).hom ≫
        ((orderedCechValue p U).map (I.ι.f 0)).f k ≫
        (doubleComponentIso K k 0).inv ≫
        D.ιTotal (.up ℤ) (k : ℤ) 0 (k : ℤ) (by change (k : ℤ) + 0 = k; simp)) ∧
    (∀ q : ℕ, (e q).hom ≫
        (C.extendHomologyIso intEmbedding (by simp [intEmbedding] : intEmbedding.f q = (q : ℤ))).inv ≫ homologyMap b (q : ℤ) =
      (sectionCohomologyIso p q).inv.app F ≫
        (InjectiveResolution.isoRightDerivedObj (C := (Over.mk p).left.Modules)
          I (sectionsFunctor (Over.mk p)) q).hom ≫
        (G.extendHomologyIso intEmbedding (by simp [intEmbedding] : intEmbedding.f q = (q : ℤ))).inv ≫ homologyMap a (q : ℤ)) ∧
    ∃ (s : DerivedCategory.Q.obj (sectionModel p I) ≅ derivedGlobalSections p F)
      (r : DerivedCategory.Q.obj (cechModel p U F) ≅ derivedGlobalSections p F),
      r.hom ≫ s.inv ≫ DerivedCategory.Q.map a = DerivedCategory.Q.map b

/-- The comparison for an ordered cover is natural on quasi-coherent modules. -/
def HasComparison [LinearOrder J] (p : X ⟶ Spec A) (U : J → X.Opens) : Prop :=
  ∃ e : ∀ (F : X.Modules), F.IsQuasicoherent → ∀ q : ℕ,
      (baseCohomologyValue p ⊤ q).obj F ≅ ((orderedCechValue p U).obj F).homology q,
    (∀ {F G : X.Modules} (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent)
      (f : F ⟶ G) (q : ℕ),
      (baseCohomologyValue p ⊤ q).map f ≫ (e G hG q).hom =
        (e F hF q).hom ≫ homologyMap ((orderedCechValue p U).map f) q) ∧
    ∀ (F : X.Modules) (hF : F.IsQuasicoherent) (I : InjectiveResolution F),
      IsResolutionComparison p U I (e F hF)

def affineCoverComparisonType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens),
    (⨆ i, U i) = ⊤ → AffineIntersections U → HasComparison p U

def separatedCoverComparisonType : Prop :=
  ∀ {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) [IsSeparated p]
    {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.Opens),
    (⨆ i, U i) = ⊤ → (∀ i, IsAffineOpen (U i)) → HasComparison p U

end Specs.SchemeFoundations.AffineCoverCohomology
