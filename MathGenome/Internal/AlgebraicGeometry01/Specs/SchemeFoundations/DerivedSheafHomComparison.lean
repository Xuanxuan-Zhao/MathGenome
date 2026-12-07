import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomLocalization
import Mathlib.Algebra.Homology.DerivedCategory.Linear

noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory Opposite
open CochainComplex.HomComplex
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

universe u

namespace Specs.SchemeFoundations.DerivedSheafHomComparison

open DerivedSheafHomCochains DerivedSheafHomLocalization
open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open _root_.Specs.SchemeFoundations.DerivedSchemeSections (derivedSectionsValue
  derivedBaseSectionsValue)

attribute [local instance] HasDerivedCategory.standard

/-- The local action of a section-ring element on a sheaf morphism. -/
def ScalarOnMaps (X : Scheme.{u}) (L : Linear Γ(X, ⊤) X.Modules) : Prop :=
  letI := L
  ∀ {A B : X.Modules} (f : A ⟶ B) (r : Γ(X, ⊤)) (V : X.Opens) (s : Γ(A, V)),
    (r • f).app V s =
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op r • f.app V s

abbrev moduleSections {X : Scheme.{u}} (U : X.Opens) :=
  (sections U).mapHomologicalComplex (.up ℤ)

abbrev hypercohomology {X : Scheme.{u}} (U : X.Opens) (r : ℤ) :=
  derivedSectionsValue U ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r

abbrev derivedMorphisms {X : Scheme.{u}} (U : X.Opens) (G : DerivedCategory.Bounded X.Modules)
    (M : DerivedCategory.Plus X.Modules) (r : ℤ) :=
  (onOpenDerived U).obj (DerivedCategory.Bounded.ι.obj G) ⟶
    ((onOpenDerived U).obj (DerivedCategory.Plus.ι.obj M))⟦r⟧

/-- The standard map from the section complex of the signed model to derived
sections of its represented object. -/
def modelSectionMap {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S)
    {X : Scheme.{u}} (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X) (r : ℤ) :
    ((moduleSections U).obj (totalObj S A.obj I.obj)).homology r ⟶
      (hypercohomology U r).obj ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I)) :=
  let K := (modelPlus S X).obj (op A, I)
  let L := (sections U).mapCochainComplexPlus.obj K
  let F := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r
  ((DerivedCategory.homologyFunctorFactors _ r).app L.obj).inv ≫
    (DerivedCategory.homologyFunctor _ r).map ((DerivedCategory.Plus.QCompιIso _).inv.app L) ≫
    F.map ((sections U).rightDerivedFunctorPlusUnit.app K) ≫
    F.map ((derivedSectionsValue U).map ((D.model X).inv.app (op A, I)))

/-- The map represented by a local cochain cocycle, with the canonical
localization and shift identifications. -/
def cocycleMorphism {X : Scheme.{u}} (U : X.Opens) (A : BoundedComplex X)
    (I : InjectiveComplex X) (r : ℤ)
    (z : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r) :
    derivedMorphisms U ((boundedQ X).obj A) ((injectiveQ X).obj I) r :=
  let B : CochainComplex.Plus X.Modules := ⟨I.obj, I.property.1⟩
  let eA := (onOpen U).mapDerivedCategoryFactors.app A.obj
  let eI := (onOpenDerived U).mapIso ((DerivedCategory.Plus.QCompιIso _).app B) ≪≫
    (onOpen U).mapDerivedCategoryFactors.app I.obj
  eA.hom ≫ DerivedCategory.Q.map (Cocycle.equivHomShift.symm z) ≫
    (DerivedCategory.Q.commShiftIso r).hom.app _ ≫ (shiftFunctor _ r).map eI.inv

def modelAbelianHomology {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (U : X.Opens) (A B : Complex X) (r : ℤ) :
    AddCommGrpCat.of ((moduleSections U).obj (totalObj S A B) |>.homology r) ≅
      (CochainComplex.HomComplex ((onOpenComplex U).obj A) ((onOpenComplex U).obj B)).homology r :=
  ((((moduleSections U).obj (totalObj S A B)).sc r).mapHomologyIso
      (forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u})).symm ≪≫
    (HomologicalComplex.homologyFunctor _ (.up ℤ) r).mapIso (S.sectionIso U A B)

abbrev baseHypercohomology {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (U : X.Opens) (r : ℤ) :=
  derivedBaseSectionsValue p U ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} A) r

/-- Shift reindexing on the hypercohomology of a shifted object. -/
def hypercohomologyShift {X : Scheme.{u}} (U : X.Opens) (M : DerivedCategory.Plus X.Modules)
    (s r : ℤ) :
    (hypercohomology U r).obj (M⟦s⟧) ≅ (hypercohomology U (s + r)).obj M :=
  (DerivedCategory.Plus.homologyFunctor _ r).mapIso
      (((sections U).rightDerivedFunctorPlus.commShiftIso s).app M) ≪≫
    ((DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) 0).shiftIso
      s r (s + r) rfl).app ((derivedSectionsValue U).obj M)

/-- Comparison of hypercohomology with derived morphisms, with prescribed
maps in both arguments and a section-ring linear lift. -/
structure SectionsComparison {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S) (sh : ShiftComparisons S) (T : TriangulatedComparisons D sh) where
  linear (X : Scheme.{u}) : Linear Γ(X, ⊤) X.Modules
  scalarOnMaps (X : Scheme.{u}) : ScalarOnMaps X (linear X)
  comparison {X : Scheme.{u}} (U : X.Opens) (G : DerivedCategory.Bounded X.Modules)
      (M : DerivedCategory.Plus X.Modules) (r : ℤ) :
    letI := linear U.toScheme
    letI := Module.compHom (derivedMorphisms U G M r) U.topIso.inv.hom
    (hypercohomology U r).obj ((D.rHom X).obj (op G, M)) ≃ₗ[Γ(X, U)] derivedMorphisms U G M r
  naturality {X : Scheme.{u}} (U : X.Opens) {G G' : DerivedCategory.Bounded X.Modules}
      {M M' : DerivedCategory.Plus X.Modules} (f : G' ⟶ G) (g : M ⟶ M') (r : ℤ)
      (a : (hypercohomology U r).obj ((D.rHom X).obj (op G, M))) :
    comparison U G' M' r ((hypercohomology U r).map ((D.rHom X).map (f.op, g)) a) =
      (onOpenDerived U).map (DerivedCategory.Bounded.ι.map f) ≫ comparison U G M r a ≫
        (shiftFunctor _ r).map ((onOpenDerived U).map (DerivedCategory.Plus.ι.map g))

  computesOnModel {X : Scheme.{u}} (U : X.Opens) (A : BoundedComplex X)
      (I : InjectiveComplex X) (r : ℤ) : IsIso (modelSectionMap D U A I r)
  onCocycle {X : Scheme.{u}} (U : X.Opens) (A : BoundedComplex X)
      (I : InjectiveComplex X) (r : ℤ)
      (z : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r) :
    let K := (onOpenComplex U).obj A.obj
    let L := (onOpenComplex U).obj I.obj
    let x := (modelAbelianHomology S U A.obj I.obj r).inv
      ((homologyAddEquiv K L r).symm (CohomologyClass.mk z))
    comparison U ((boundedQ X).obj A) ((injectiveQ X).obj I) r
        (modelSectionMap D U A I r x) = cocycleMorphism U A I r z
  baseIso {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
      (U : X.Opens) (r : ℤ) :
    baseHypercohomology p U r ≅ hypercohomology U r ⋙ baseScalars p U
  shiftSecond {X : Scheme.{u}} (U : X.Opens) (G : DerivedCategory.Bounded X.Modules)
      (M : DerivedCategory.Plus X.Modules) (s r : ℤ)
      (a : (hypercohomology U r).obj ((D.rHom X).obj (op G, M⟦s⟧))) :
    let F := CategoryTheory.Prod.sectR (op G) _ ⋙ D.rHom X
    letI : F.CommShift ℤ := T.secondShift G
    let e := (F.commShiftIso s).app M
    let t := onOpenDerived U
    let j := DerivedCategory.Plus.ι (C := X.Modules)
    let e' := t.mapIso ((j.commShiftIso s).app M) ≪≫ (t.commShiftIso s).app (j.obj M)
    comparison U G M (s + r)
      ((hypercohomologyShift U ((D.rHom X).obj (op G, M)) s r).hom
        ((hypercohomology U r).map e.hom a)) =
      comparison U G (M⟦s⟧) r a ≫ (shiftFunctor _ r).map e'.hom ≫
        (shiftFunctorAdd _ s r).inv.app _
  shiftFirst {X : Scheme.{u}} (U : X.Opens) (G : DerivedCategory.Bounded X.Modules)
      (M : DerivedCategory.Plus X.Modules) (s r : ℤ) :
    let F := CategoryTheory.Prod.sectL _ M ⋙ D.rHom X
    letI : F.CommShift ℤ := T.firstShift M
    let G' := ((shiftFunctor (DerivedCategory.Bounded X.Modules)ᵒᵖ s).obj (op G)).unop
    let e := (F.commShiftIso s).app (op G)
    let j := DerivedCategory.Bounded.ι (C := X.Modules)
    let t := onOpenDerived U
    let b : (t.obj (j.obj G')) ≅ (t.obj (j.obj G))⟦-s⟧ :=
      t.mapIso ((j.commShiftIso (-s)).app G) ≪≫ (t.commShiftIso (-s)).app (j.obj G)
    ∀ k : (hypercohomology U r).obj ((D.rHom X).obj (op G', M)),
        comparison U G M (s + r)
          ((hypercohomologyShift U ((D.rHom X).obj (op G, M)) s r).hom
            ((hypercohomology U r).map e.hom k)) =
          ((-s) * r + ((-s) * ((-s) - 1) / 2)).negOnePow •
            ((shiftFunctorCompIsoId _ (-s) s (by omega)).inv.app _ ≫
              (shiftFunctor _ s).map (b.inv ≫ comparison U G' M r k) ≫
              (shiftFunctorAdd' _ r s (s + r) (add_comm r s)).inv.app _)


/-- The same comparison over the affine base, via restriction of scalars. -/
def baseComparison {H : InternalMaps.{u}} {S : SignedModel H} {D : LocalizedModel S}
    {sh : ShiftComparisons S} {T : TriangulatedComparisons D sh}
    (C : SectionsComparison D sh T) {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
    (U : X.Opens) (G : DerivedCategory.Bounded X.Modules) (M : DerivedCategory.Plus X.Modules)
    (r : ℤ) :
    letI := C.linear U.toScheme
    letI := Module.compHom (derivedMorphisms U G M r) U.topIso.inv.hom
    letI := Module.compHom (derivedMorphisms U G M r)
      ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom
    (baseHypercohomology p U r).obj ((D.rHom X).obj (op G, M)) ≃ₗ[A]
      derivedMorphisms U G M r := by
  letI := C.linear U.toScheme
  letI := Module.compHom (derivedMorphisms U G M r) U.topIso.inv.hom
  let e := C.comparison U G M r
  let b := (C.baseIso p U r).app ((D.rHom X).obj (op G, M))
  letI := Module.compHom (derivedMorphisms U G M r)
    ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom
  let eBase : ((baseScalars p U).obj
      ((hypercohomology U r).obj ((D.rHom X).obj (op G, M)))) ≃ₗ[A]
      derivedMorphisms U G M r :=
    { toFun := e
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := e.map_add
      map_smul' := fun a x => by
        let y : (hypercohomology U r).obj ((D.rHom X).obj (op G, M)) := x
        change e (((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom a • y) =
          ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ U le_top).hom a • e y
        exact e.map_smul _ _ }
  exact b.toLinearEquiv.trans eBase

/-- The section-ring action is induced by multiplication on each open. -/
def scalarActionType : Prop :=
  ∀ X : Scheme.{u}, ∃ L : Linear Γ(X, ⊤) X.Modules, ScalarOnMaps X L

/-- The actual right-derived unit is invertible on every signed representative. -/
def derivedUnitType : Prop :=
  ∀ {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X),
    IsIso ((sections U).rightDerivedFunctorPlusUnit.app ((modelPlus S X).obj (op A, I)))

/-- Change of scalars on hypercohomology is functorial in the complex. -/
def baseChangeType : Prop :=
  ∀ {R : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec R) (U : X.Opens) (r : ℤ),
    Nonempty (baseHypercohomology p U r ≅ hypercohomology U r ⋙ baseScalars p U)

/-- The comparison on a bounded source and termwise injective target, with
its cocycle formula before descent to the derived bifunctor. -/
structure RepresentativeComparison {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) where
  equiv {X : Scheme.{u}} (U : X.Opens) (A : BoundedComplex X) (I : InjectiveComplex X)
      (r : ℤ) :
    (hypercohomology U r).obj
        ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I)) ≃+
      derivedMorphisms U ((boundedQ X).obj A) ((injectiveQ X).obj I) r
  onCocycle {X : Scheme.{u}} (U : X.Opens) (A : BoundedComplex X)
      (I : InjectiveComplex X) (r : ℤ)
      (z : Cocycle ((onOpenComplex U).obj A.obj) ((onOpenComplex U).obj I.obj) r) :
    let K := (onOpenComplex U).obj A.obj
    let L := (onOpenComplex U).obj I.obj
    let x := (modelAbelianHomology S U A.obj I.obj r).inv
      ((homologyAddEquiv K L r).symm (CohomologyClass.mk z))
    equiv U A I r (modelSectionMap D U A I r x) = cocycleMorphism U A I r z
  naturality {X : Scheme.{u}} (U : X.Opens) {A B : BoundedComplex X}
      {I J : InjectiveComplex X} (f : B ⟶ A) (g : I ⟶ J) (r : ℤ)
      (a : (hypercohomology U r).obj
        ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I))) :
    equiv U B J r
        ((hypercohomology U r).map ((D.rHom X).map (((boundedQ X).map f).op,
          (injectiveQ X).map g)) a) =
      (onOpenDerived U).map (DerivedCategory.Bounded.ι.map ((boundedQ X).map f)) ≫
        equiv U A I r a ≫
        (shiftFunctor _ r).map ((onOpenDerived U).map
          (DerivedCategory.Plus.ι.map ((injectiveQ X).map g)))

def representativeComparisonType : Prop :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S),
    Nonempty (RepresentativeComparison D)

/-- On the same localized bifunctor, choose derived shifts extending the
prescribed signed representative shifts and compatible with the section comparison. -/
def constructionType : Prop :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S)
    (sh : ShiftComparisons S), Nonempty (TriangulatedComparisons D sh) →
    Nonempty (Σ T : TriangulatedComparisons D sh, SectionsComparison D sh T)

end Specs.SchemeFoundations.DerivedSheafHomComparison
