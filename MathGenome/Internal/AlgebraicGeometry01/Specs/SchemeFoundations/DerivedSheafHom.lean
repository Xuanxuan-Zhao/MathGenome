import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSchemeSections
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor

noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

universe u

namespace Specs.SchemeFoundations.DerivedSheafHom

open _root_.SchemeFoundations.LineBundleSpecs (internalHom homToSheaf HomOn
  AdditiveHomOn IsFiniteLocallyFree unit)
open _root_.SchemeFoundations.DerivedSchemeSections (sections baseScalars)
open _root_.Specs.SchemeFoundations.DerivedSchemeSections (derivedSectionsValue
  derivedBaseSectionsValue)
open CochainComplex.HomComplex

attribute [local instance] HasDerivedCategory.standard

abbrev Complex (X : Scheme.{u}) := CochainComplex X.Modules ℤ
abbrev DC (X : Scheme.{u}) := DerivedCategory X.Modules

def bounded (X : Scheme.{u}) : ObjectProperty (Complex X) :=
  fun K => (∃ l : ℤ, K.IsStrictlyGE l) ∧ (∃ h : ℤ, K.IsStrictlyLE h)

abbrev BoundedComplex (X : Scheme.{u}) := (bounded X).FullSubcategory

def injectivePlus (X : Scheme.{u}) : ObjectProperty (Complex X) :=
  fun I => CochainComplex.plus X.Modules I ∧ ∀ n, Injective (I.X n)

abbrev InjectiveComplex (X : Scheme.{u}) := (injectivePlus X).FullSubcategory

def boundedQ (X : Scheme.{u}) : BoundedComplex X ⥤ DerivedCategory.Bounded X.Modules :=
  (DerivedCategory.TStructure.t.bounded).lift ((bounded X).ι ⋙ DerivedCategory.Q)
    (fun K => by
      obtain ⟨⟨l, hl⟩, ⟨h, hh⟩⟩ := K.property
      exact ⟨⟨l, K.obj, Iso.refl _, hl⟩, ⟨h, K.obj, Iso.refl _, hh⟩⟩)

def injectiveQ (X : Scheme.{u}) : InjectiveComplex X ⥤ DerivedCategory.Plus X.Modules :=
  ((injectivePlus X).ιOfLE (fun _ h => h.1)) ⋙ DerivedCategory.Plus.Q

def singleBounded (X : Scheme.{u}) (n : ℤ) : X.Modules ⥤ BoundedComplex X :=
  (bounded X).lift (CochainComplex.singleFunctor X.Modules n)
    (fun _ => ⟨⟨n, inferInstance⟩, ⟨n, inferInstance⟩⟩)

abbrev onOpen {X : Scheme.{u}} (U : X.Opens) : X.Modules ⥤ U.toScheme.Modules :=
  Scheme.Modules.restrictFunctor U.ι

instance {X : Scheme.{u}} (U : X.Opens) : PreservesFiniteLimits (onOpen U) := by
  let F := AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U
  have e : F ≅ onOpen U := Scheme.Modules.overFunctorEquiv U
  letI : F.IsRightAdjoint := inferInstanceAs
    (AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U).IsRightAdjoint
  letI : PreservesLimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsRightAdjoint F).rightAdjoint_preservesLimits
  have hF : PreservesFiniteLimits F := PreservesLimitsOfSize.preservesFiniteLimits F
  exact @preservesFiniteLimits_of_natIso _ _ _ _ F _ e hF

instance {X : Scheme.{u}} (U : X.Opens) : PreservesFiniteColimits (onOpen U) := by
  let F := AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U
  have e : F ≅ onOpen U := Scheme.Modules.overFunctorEquiv U
  letI : F.IsLeftAdjoint := inferInstanceAs
    (AdvancedHomologicalAlgebra.SheafTheory.restriction X.ringCatSheaf U).IsLeftAdjoint
  letI : PreservesColimitsOfSize.{0, 0} F :=
    (Adjunction.ofIsLeftAdjoint F).leftAdjoint_preservesColimits
  have hF : PreservesFiniteColimits F := PreservesColimitsOfSize.preservesFiniteColimits F
  exact @preservesFiniteColimits_of_natIso _ _ _ _ F _ e hF

instance {X : Scheme.{u}} (U : X.Opens) : (onOpen U).Additive := by
  letI := preservesBinaryBiproducts_of_preservesBinaryProducts (onOpen U)
  exact Functor.additive_of_preservesBinaryBiproducts _

abbrev onOpenComplex {X : Scheme.{u}} (U : X.Opens) : Complex X ⥤ Complex U.toScheme :=
  (onOpen U).mapHomologicalComplex (.up ℤ)

abbrev onOpenDerived {X : Scheme.{u}} (U : X.Opens) : DC X ⥤ DC U.toScheme :=
  (onOpen U).mapDerivedCategory

def restrictionPreservesInjectivesType : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens) (I : X.Modules), Injective I →
    Injective ((onOpen U).obj I)

def restrictBounded {X : Scheme.{u}} (U : X.Opens) :
    DerivedCategory.Bounded X.Modules ⥤ DerivedCategory.Bounded U.toScheme.Modules :=
  (DerivedCategory.TStructure.t.bounded).lift (DerivedCategory.Bounded.ι ⋙ onOpenDerived U)
    (fun K => by
      obtain ⟨⟨l, hl⟩, ⟨h, hh⟩⟩ := K.property
      obtain ⟨L, hL, hL', ⟨e⟩⟩ :=
        DerivedCategory.exists_iso_Q_obj_of_isGE_of_isLE K.obj l h
      let e' := (onOpenDerived U).mapIso e ≪≫
        (onOpen U).mapDerivedCategoryFactors.app L
      exact ⟨⟨l, ⟨_, e', inferInstance⟩⟩, ⟨h, ⟨_, e', inferInstance⟩⟩⟩)

def restrictPlus {X : Scheme.{u}} (U : X.Opens) :
    DerivedCategory.Plus X.Modules ⥤ DerivedCategory.Plus U.toScheme.Modules :=
  (DerivedCategory.TStructure.t.plus).lift (DerivedCategory.Plus.ι ⋙ onOpenDerived U)
    (fun K => by
      obtain ⟨l, L, e, hL⟩ := K.property
      exact ⟨l, _, (onOpenDerived U).mapIso e ≪≫
        (onOpen U).mapDerivedCategoryFactors.app L, inferInstance⟩)

abbrev sheafification (X : Scheme.{u}) : X.PresheafOfModules ⥤ X.Modules :=
  PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)

/-- The local action of a section-ring element on a sheaf morphism. -/
def ScalarOnMaps (X : Scheme.{u}) (L : Linear Γ(X, ⊤) X.Modules) : Prop :=
  letI := L
  ∀ {A B : X.Modules} (f : A ⟶ B) (r : Γ(X, ⊤)) (V : X.Opens) (s : Γ(A, V)),
    (r • f).app V s =
      X.presheaf.map (homOfLE (show V ≤ ⊤ from le_top)).op r • f.app V s

/-- A degree-zero map of ordinary signed Hom complexes, by composition of cochains. -/
def ordinaryMap {X : Scheme.{u}} {A A' B B' : Complex X}
    (f : A' ⟶ A) (g : B ⟶ B') :
    CochainComplex.HomComplex A B ⟶ CochainComplex.HomComplex A' B' where
  f r := AddCommGrpCat.ofHom
    { toFun := fun a => ((Cochain.ofHom f).comp a (zero_add r)).comp
        (Cochain.ofHom g) (add_zero r)
      map_zero' := by simp [Cochain.comp_zero, Cochain.zero_comp]
      map_add' := by intros; simp [Cochain.comp_add, Cochain.add_comp] }
  comm' r s _ := by
    ext a
    symm
    change ((Cochain.ofHom f).comp (δ r s a) (zero_add s)).comp
        (Cochain.ofHom g) (add_zero s) =
      δ r s (((Cochain.ofHom f).comp a (zero_add r)).comp (Cochain.ofHom g) (add_zero r))
    rw [δ_comp_ofHom, δ_ofHom_comp]

abbrev underlyingSections {X : Scheme.{u}} (U : X.Opens) :=
  (sections U ⋙ forget₂ (ModuleCat.{u} Γ(X, U)) AddCommGrpCat.{u}).mapHomologicalComplex (.up ℤ)

abbrev moduleSections {X : Scheme.{u}} (U : X.Opens) :=
  (sections U).mapHomologicalComplex (.up ℤ)

/-- Local degree-zero sheaf Hom maps are specified on the common upstream
internal Hom by composition on sections before sheafification. -/
structure InternalMaps where
  map {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    internalHom A B ⟶ internalHom A' B'
  app {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B')
      (U : X.Opens) (v : HomOn A B U) :
    ∃ w : HomOn A' B' U,
      (map a b).app U ((homToSheaf A B).app (op U) v) =
        (homToSheaf A' B').app (op U) w ∧
      ∀ (V : Over U) (s : Γ(A', V.left)),
        w.val.apply V s = b.app V.left (v.val.apply V (a.app V.left s))

/-- The signed complex of internal sheaf Homs and its maps of complexes. -/
structure SignedModel (H : InternalMaps.{u}) where
  total (X : Scheme.{u}) : (Complex X)ᵒᵖ × Complex X ⥤ Complex X
  degreeIso {X : Scheme.{u}} (A B : Complex X) (r : ℤ) :
    ((total X).obj (op A, B)).X r ≅
      ∏ᶜ (fun t : Triplet r => internalHom (A.X t.p) (B.X t.q))
  differential {X : Scheme.{u}} (A B : Complex X) (r s : ℤ) (h : r + 1 = s)
      (p q : ℤ) (hpq : p + s = q) :
    let P := fun (r : ℤ) (t : Triplet r) =>
      internalHom (A.X t.p) (B.X t.q)
    let π := fun (r : ℤ) (t : Triplet r) =>
      (degreeIso A B r).hom ≫ Pi.π (P r) t
    ((total X).obj (op A, B)).d r s ≫ π s ⟨p, q, hpq⟩ =
      (π r ⟨p, p + r, rfl⟩ ≫ H.map (𝟙 _) (B.d (p + r) q)) +
        s.negOnePow • (π r ⟨p + 1, q, by omega⟩ ≫ H.map (A.d p (p + 1)) (𝟙 _))
  map_degree {X : Scheme.{u}} {A A' B B' : Complex X}
      (f : A' ⟶ A) (g : B ⟶ B') (r : ℤ) (t : Triplet r) :
    ((total X).map (f.op, g)).f r ≫ (degreeIso A' B' r).hom ≫ Pi.π _ t =
      (degreeIso A B r).hom ≫ Pi.π _ t ≫ H.map (f.f t.p) (g.f t.q)
  boundedBelow {X : Scheme.{u}} (A : BoundedComplex X) (B : CochainComplex.Plus X.Modules) :
    CochainComplex.plus X.Modules ((total X).obj (op A.obj, B.obj))
  homotopy {X : Scheme.{u}} {A A' B B' : Complex X}
      {f f' : A' ⟶ A} {g g' : B ⟶ B'}
      (hf : Homotopy f f') (hg : Homotopy g g') :
    Nonempty (Homotopy ((total X).map (X := (op A, B)) (Y := (op A', B')) (f.op, g))
        ((total X).map (X := (op A, B)) (Y := (op A', B')) (f'.op, g')))
  restrictIso {X : Scheme.{u}} (U : X.Opens) :
    total X ⋙ onOpenComplex U ≅ ((onOpenComplex U).op.prod (onOpenComplex U)) ⋙ total U.toScheme
  sectionIso {X : Scheme.{u}} (U : X.Opens) (A B : Complex X) :
    (underlyingSections U).obj ((total X).obj (op A, B)) ≅
      CochainComplex.HomComplex ((onOpenComplex U).obj A) ((onOpenComplex U).obj B)
  section_naturality {X : Scheme.{u}} (U : X.Opens) {A A' B B' : Complex X}
      (f : A' ⟶ A) (g : B ⟶ B') :
    (underlyingSections U).map ((total X).map (f.op, g)) ≫
      (sectionIso U A' B').hom =
    (sectionIso U A B).hom ≫ ordinaryMap ((onOpenComplex U).map f) ((onOpenComplex U).map g)
  section_component {X : Scheme.{u}} (U : X.Opens) (A B : Complex X) (r : ℤ)
      (t : Triplet r) (x : Γ(((total X).obj (op A, B)).X r, U)) :
    ∃ v : HomOn (A.X t.p) (B.X t.q) U,
      ((degreeIso A B r).hom ≫ Pi.π _ t).app U x =
        (homToSheaf (A.X t.p) (B.X t.q)).app (op U) v ∧
      ∀ (V : U.toScheme.Opens) (y : Γ((A.X t.p).restrict U.ι, V)),
        (Cochain.v ((sectionIso U A B).hom.f r x) t.p t.q t.hpq).app V y =
          ((B.X t.q).restrictAppIso U.ι V).inv
            (v.val.apply
              (Over.mk (homOfLE (x := U.ι ''ᵁ V) (y := U) (by
                exact (U.ι.image_mono le_top).trans (le_of_eq U.ι_image_top))))
              (((A.X t.p).restrictAppIso U.ι V).hom y))

abbrev totalObj {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} (A B : Complex X) : Complex X := (S.total X).obj (op A, B)

abbrev totalMap {H : InternalMaps.{u}} (S : SignedModel H)
    {X : Scheme.{u}} {A A' B B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') :
    totalObj S A B ⟶ totalObj S A' B' := (S.total X).map (f.op, g)

def modelPlus {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    (BoundedComplex X)ᵒᵖ × InjectiveComplex X ⥤ CochainComplex.Plus X.Modules :=
  (CochainComplex.plus X.Modules).lift
    (((bounded X).ι.op.prod (injectivePlus X).ι) ⋙ S.total X)
    (fun K => S.boundedBelow K.1.unop ⟨K.2.obj, K.2.property.1⟩)

/-- Precomposition in a bounded first variable and postcomposition into
an injective coefficient resolution compute the locally free model. -/
def resolutionComparisonsType : Prop :=
  ∀ (H : InternalMaps.{u}) (S : SignedModel H) (X : Scheme.{u}),
    (∀ (A B : BoundedComplex X) (I : InjectiveComplex X) (f : B.obj ⟶ A.obj),
      QuasiIso f → QuasiIso (totalMap S f (𝟙 I.obj))) ∧
    (∀ (B : BoundedComplex X) (N : Complex X) (I : InjectiveComplex X)
      (f : N ⟶ I.obj), CochainComplex.plus X.Modules N →
      (∀ p, IsFiniteLocallyFree (B.obj.X p)) → QuasiIso f →
        QuasiIso (totalMap S (𝟙 B.obj) f))

def flasqueHomType : Prop :=
  ∀ (X : Scheme.{u}) (A I : X.Modules), Injective I →
    AdvancedHomologicalAlgebra.SheafTheory.IsFlasque X.ringCatSheaf (internalHom A I)

/-- The two signs of shift are the shifts of the contravariant and
covariant partial functors, respectively. -/
structure DerivedModel (H : InternalMaps.{u}) (S : SignedModel H) where
  rHom (X : Scheme.{u}) :
    (DerivedCategory.Bounded X.Modules)ᵒᵖ × DerivedCategory.Plus X.Modules ⥤
      DerivedCategory.Plus X.Modules
  model (X : Scheme.{u}) :
    ((boundedQ X).op.prod (injectiveQ X)) ⋙ rHom X ≅
      modelPlus S X ⋙ DerivedCategory.Plus.Q
  openIso {X : Scheme.{u}} (U : X.Opens) :
    rHom X ⋙ restrictPlus U ≅ ((restrictBounded U).op.prod (restrictPlus U)) ⋙ rHom U.toScheme
  firstShift {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules) :
    ((CategoryTheory.Prod.sectL _ M) ⋙ rHom X).CommShift ℤ
  firstTriangles {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules) :
    letI := firstShift M
    ((CategoryTheory.Prod.sectL _ M) ⋙ rHom X).IsTriangulated
  secondShift {X : Scheme.{u}} (G : DerivedCategory.Bounded X.Modules) :
    ((CategoryTheory.Prod.sectR (op G) _) ⋙ rHom X).CommShift ℤ
  secondTriangles {X : Scheme.{u}} (G : DerivedCategory.Bounded X.Modules) :
    letI := secondShift G
    ((CategoryTheory.Prod.sectR (op G) _) ⋙ rHom X).IsTriangulated
  unitIso (X : Scheme.{u}) :
    (CategoryTheory.Prod.sectR (op ((singleBounded X 0 ⋙ boundedQ X).obj (unit X))) _) ⋙ rHom X ≅ 𝟭 _

abbrev hypercohomology {X : Scheme.{u}} (U : X.Opens) (r : ℤ) :=
  derivedSectionsValue U ⋙ DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(X, U)) r

abbrev derivedMorphisms {X : Scheme.{u}} (U : X.Opens) (G : DerivedCategory.Bounded X.Modules)
    (M : DerivedCategory.Plus X.Modules) (r : ℤ) :=
  (onOpenDerived U).obj (DerivedCategory.Bounded.ι.obj G) ⟶
    ((onOpenDerived U).obj (DerivedCategory.Plus.ι.obj M))⟦r⟧

/-- The standard map from the section complex of the signed model to derived
sections of its represented object. -/
def modelSectionMap {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S)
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
structure SectionsComparison {H : InternalMaps.{u}} {S : SignedModel H} (D : DerivedModel H S) where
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
    letI : F.CommShift ℤ := D.secondShift G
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
    letI : F.CommShift ℤ := D.firstShift M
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
def baseComparison {H : InternalMaps.{u}} {S : SignedModel H} {D : DerivedModel H S}
    (C : SectionsComparison D) {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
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

def internalMapsType : Prop := Nonempty InternalMaps.{u}

def extensionByZeroExactType : Prop :=
  ∀ (X : Scheme.{u}) (U : X.Opens),
    ∃ L : U.toScheme.Modules ⥤ X.Modules,
      Nonempty (L ⊣ onOpen U) ∧ PreservesFiniteLimits L ∧ PreservesFiniteColimits L

def constructionType : Prop :=
  Nonempty (Σ (H : InternalMaps.{u}) (S : SignedModel H) (D : DerivedModel H S),
    SectionsComparison D)

end Specs.SchemeFoundations.DerivedSheafHom
