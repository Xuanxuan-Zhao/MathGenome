import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomCochains
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology
import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
import Mathlib.CategoryTheory.Shift.Localization

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite

universe u

namespace Specs.SchemeFoundations.DerivedSheafHomLocalizedModels

open DerivedSheafHomCochains CochainComplex.HomComplex

attribute [local instance] HasDerivedCategory.standard

abbrev DC (X : Scheme.{u}) := DerivedCategory X.Modules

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

def unitBounded (X : Scheme.{u}) : BoundedComplex X :=
  ⟨unitComplex X, ⟨⟨0, inferInstance⟩, ⟨0, inferInstance⟩⟩⟩

def modelPlus {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    (BoundedComplex X)ᵒᵖ × InjectiveComplex X ⥤ CochainComplex.Plus X.Modules :=
  (CochainComplex.plus X.Modules).lift
    (((bounded X).ι.op.prod (injectivePlus X).ι) ⋙ S.total X)
    (fun K => S.boundedBelow K.1.unop ⟨K.2.obj, K.2.property.1⟩)

abbrev onOpenDerived {X : Scheme.{u}} (U : X.Opens) : DC X ⥤ DC U.toScheme :=
  (onOpen U).mapDerivedCategory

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

def restrictBoundedComplex {X : Scheme.{u}} (U : X.Opens) :
    BoundedComplex X ⥤ BoundedComplex U.toScheme :=
  (bounded U.toScheme).lift ((bounded X).ι ⋙ onOpenComplex U) (fun K => by
    obtain ⟨⟨l, hl⟩, ⟨h, hh⟩⟩ := K.property
    change ((bounded U.toScheme) ((onOpenComplex U).obj K.obj))
    exact ⟨⟨l, inferInstance⟩, ⟨h, inferInstance⟩⟩)

def restrictInjectiveComplex {X : Scheme.{u}} (U : X.Opens)
    (h : ∀ (M : X.Modules), Injective M → Injective ((onOpen U).obj M)) :
    InjectiveComplex X ⥤ InjectiveComplex U.toScheme :=
  (injectivePlus U.toScheme).lift ((injectivePlus X).ι ⋙ onOpenComplex U) (fun K => by
    obtain ⟨l, hl⟩ := K.property.1
    change injectivePlus U.toScheme ((onOpenComplex U).obj K.obj)
    exact ⟨⟨l, inferInstance⟩, fun n => h (K.obj.X n) (K.property.2 n)⟩)

def boundedShift {X : Scheme.{u}} (A : BoundedComplex X) (a : ℤ) : BoundedComplex X :=
  ⟨A.obj⟦a⟧, by
    obtain ⟨⟨l, hl⟩, ⟨h, hh⟩⟩ := A.property
    exact ⟨⟨l - a, CochainComplex.isStrictlyGE_shift _ l a (l - a) (by omega)⟩,
      ⟨h - a, CochainComplex.isStrictlyLE_shift _ h a (h - a) (by omega)⟩⟩⟩

def injectiveShift {X : Scheme.{u}} (I : InjectiveComplex X) (a : ℤ) : InjectiveComplex X :=
  ⟨I.obj⟦a⟧, by
    obtain ⟨l, hl⟩ := I.property.1
    exact ⟨⟨l - a, CochainComplex.isStrictlyGE_shift _ l a (l - a) (by omega)⟩,
      fun n => Injective.of_iso (I.obj.shiftFunctorObjXIso a n (n + a) rfl).symm
        (I.property.2 _)⟩⟩

/-- The ordinary Hom cohomology comparison, with its value on cocycles and
compatibility with both maps of complexes. -/
structure ShiftedMorphisms where
  equiv {X : Scheme.{u}} (A I : Complex X) [I.IsKInjective] (r : ℤ) :
    (CochainComplex.HomComplex A I).homology r ≃+
      (DerivedCategory.Q.obj A ⟶ (DerivedCategory.Q.obj I)⟦r⟧)
  onCocycle {X : Scheme.{u}} (A I : Complex X) [I.IsKInjective] (r : ℤ)
      (z : Cocycle A I r) :
    equiv A I r ((homologyAddEquiv A I r).symm (CohomologyClass.mk z)) =
      DerivedCategory.Q.map (Cocycle.equivHomShift.symm z) ≫
        (DerivedCategory.Q.commShiftIso r).hom.app I
  naturality {X : Scheme.{u}} {A B I J : Complex X} [I.IsKInjective] [J.IsKInjective]
      (f : B ⟶ A) (g : I ⟶ J) (r : ℤ) (x : (CochainComplex.HomComplex A I).homology r) :
    equiv B J r (HomologicalComplex.homologyMap (ordinaryMap f g) r x) =
      DerivedCategory.Q.map f ≫ equiv A I r x ≫
        (shiftFunctor (DC X) r).map (DerivedCategory.Q.map g)

def shiftedMorphismsType : Prop := Nonempty ShiftedMorphisms.{u}

def quasiIsoOfSectionsType : Prop :=
  ∀ {X : Scheme.{u}} {A B : Complex X} (f : A ⟶ B),
    (∀ U : X.Opens, QuasiIso ((underlyingSections U).map f)) → QuasiIso f

/-- The natural local section comparison, independent of the rest of the signed presentation. -/
structure SectionModel {X : Scheme.{u}} (F : (Complex X)ᵒᵖ × Complex X ⥤ Complex X) where
  iso (U : X.Opens) (A B : Complex X) :
    (underlyingSections U).obj (F.obj (op A, B)) ≅
      CochainComplex.HomComplex ((onOpenComplex U).obj A) ((onOpenComplex U).obj B)
  naturality (U : X.Opens) {A A' B B' : Complex X} (f : A' ⟶ A) (g : B ⟶ B') :
    (underlyingSections U).map (F.map (f.op, g)) ≫ (iso U A' B').hom =
      (iso U A B).hom ≫ ordinaryMap ((onOpenComplex U).map f) ((onOpenComplex U).map g)

def SectionModel.ofSigned {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    SectionModel (S.total X) where
  iso := S.sectionIso
  naturality := S.section_naturality

/-- Quasi-isomorphisms of sources induce quasi-isomorphisms in every such presentation. -/
def sourceComparisonType : Prop :=
  ∀ {X : Scheme.{u}} {F : (Complex X)ᵒᵖ × Complex X ⥤ Complex X}
    (_ : SectionModel F) {A B : Complex X} (f : B ⟶ A) (I : InjectiveComplex X),
    QuasiIso f → QuasiIso (F.map (X := (op A, I.obj)) (Y := (op B, I.obj)) (f.op, 𝟙 I.obj))

/-- The functor and its comparison with the original representative model. -/
structure LocalizedModel {H : InternalMaps.{u}} (S : SignedModel H) where
  rHom (X : Scheme.{u}) :
    (DerivedCategory.Bounded X.Modules)ᵒᵖ × DerivedCategory.Plus X.Modules ⥤
      DerivedCategory.Plus X.Modules
  model (X : Scheme.{u}) :
    ((boundedQ X).op.prod (injectiveQ X)) ⋙ rHom X ≅ modelPlus S X ⋙ DerivedCategory.Plus.Q

namespace LocalizedModel

variable {H : InternalMaps.{u}} {S : SignedModel H} (D : LocalizedModel S)

abbrev first {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules) :=
  CategoryTheory.Prod.sectL _ M ⋙ D.rHom X

abbrev second {X : Scheme.{u}} (G : DerivedCategory.Bounded X.Modules) :=
  CategoryTheory.Prod.sectR (op G) _ ⋙ D.rHom X

/-- The representative comparison in the ambient derived category. -/
def realize {X : Scheme.{u}} (A : BoundedComplex X) (I : InjectiveComplex X) :
    DerivedCategory.Plus.ι.obj
      ((D.rHom X).obj (op ((boundedQ X).obj A), (injectiveQ X).obj I)) ≅
        DerivedCategory.Q.obj (totalObj S A.obj I.obj) :=
  DerivedCategory.Plus.ι.mapIso ((D.model X).app (op A, I)) ≪≫
    (DerivedCategory.Plus.QCompιIso X.Modules).app ((modelPlus S X).obj (op A, I))

end LocalizedModel

/-- Open restriction descends from the restriction isomorphism of the signed model. -/
structure OpenComparison {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) where
  iso {X : Scheme.{u}} (U : X.Opens) :
    D.rHom X ⋙ restrictPlus U ≅
      ((restrictBounded U).op.prod (restrictPlus U)) ⋙ D.rHom U.toScheme
  onRepresentatives {X : Scheme.{u}} (U : X.Opens)
      (h : ∀ (M : X.Modules), Injective M → Injective ((onOpen U).obj M))
      (A : BoundedComplex X) (I : InjectiveComplex X) :
    let A' := (restrictBoundedComplex U).obj A
    let I' := (restrictInjectiveComplex U h).obj I
    let eA : (restrictBounded U).obj ((boundedQ X).obj A) ≅ (boundedQ U.toScheme).obj A' :=
      DerivedCategory.Bounded.ι.preimageIso ((onOpen U).mapDerivedCategoryFactors.app A.obj)
    let eI : (restrictPlus U).obj ((injectiveQ X).obj I) ≅ (injectiveQ U.toScheme).obj I' :=
      DerivedCategory.Plus.ι.preimageIso
        ((onOpenDerived U).mapIso ((DerivedCategory.Plus.QCompιIso _).app
          ⟨I.obj, I.property.1⟩) ≪≫ (onOpen U).mapDerivedCategoryFactors.app I.obj ≪≫
          ((DerivedCategory.Plus.QCompιIso _).app ⟨I'.obj, I'.property.1⟩).symm)
    DerivedCategory.Plus.ι.mapIso ((iso U).app (op ((boundedQ X).obj A), (injectiveQ X).obj I)) ≪≫
      DerivedCategory.Plus.ι.mapIso ((D.rHom U.toScheme).mapIso ((Iso.op eA.symm).prod eI)) ≪≫
      D.realize A' I' =
    (onOpenDerived U).mapIso (D.realize A I) ≪≫
      (onOpen U).mapDerivedCategoryFactors.app (totalObj S A.obj I.obj) ≪≫
      DerivedCategory.Q.mapIso ((S.restrictIso U).app (op A.obj, I.obj))

/-- Evaluation on the structure module, with the specified cochain lift. -/
structure UnitComparison {H : InternalMaps.{u}} {S : SignedModel H}
    (D : LocalizedModel S) (ev : DerivedSheafHomCochains.UnitComparison S) where
  iso (X : Scheme.{u}) : D.second ((boundedQ X).obj (unitBounded X)) ≅ 𝟭 _
  onRepresentatives {X : Scheme.{u}} (I : InjectiveComplex X) :
    DerivedCategory.Plus.ι.mapIso ((iso X).app ((injectiveQ X).obj I)) ≪≫
      (DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩ =
    D.realize (unitBounded X) I ≪≫ DerivedCategory.Q.mapIso (ev.iso I.obj)

def localizationType : Prop :=
  ∀ {H : InternalMaps.{u}} (S : SignedModel H), Nonempty (LocalizedModel S)

abbrev injectiveHomProperty (X : Scheme.{u}) :=
  (HomologicalComplex.quasiIso X.Modules (.up ℤ)).inverseImage (injectivePlus X).ι

abbrev AmbientHom (X : Scheme.{u}) :=
  (DC X)ᵒᵖ × DerivedCategory.Plus X.Modules ⥤ DC X

abbrev representativeHom {H : InternalMaps.{u}} (S : SignedModel H) (X : Scheme.{u}) :
    (Complex X)ᵒᵖ × InjectiveComplex X ⥤ DC X :=
  (Functor.prod (𝟭 _) (injectivePlus X).ι) ⋙ S.total X ⋙ DerivedCategory.Q

abbrev homLocalization (X : Scheme.{u}) :
    (Complex X)ᵒᵖ × InjectiveComplex X ⥤ (DC X)ᵒᵖ × DerivedCategory.Plus X.Modules :=
  DerivedCategory.Q.op.prod (injectiveQ X)

abbrev AmbientFactors {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (F : AmbientHom X) := homLocalization X ⋙ F ≅ representativeHom S X

abbrev BoundedHom (X : Scheme.{u}) :=
  (DerivedCategory.Bounded X.Modules)ᵒᵖ × DerivedCategory.Plus X.Modules ⥤
    DerivedCategory.Plus X.Modules

abbrev BoundedFactors {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}}
    (F : BoundedHom X) :=
  ((boundedQ X).op.prod (injectiveQ X)) ⋙ F ≅ modelPlus S X ⋙ DerivedCategory.Plus.Q

abbrev signedFirst {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}} (B : Complex X) :=
  CategoryTheory.Prod.sectL (Complex X)ᵒᵖ B ⋙ S.total X

abbrev signedSecond {H : InternalMaps.{u}} (S : SignedModel H) {X : Scheme.{u}} (A : Complex X) :=
  CategoryTheory.Prod.sectR (op A) (Complex X) ⋙ S.total X

abbrev ambientFirst {X : Scheme.{u}} (F : AmbientHom X) (M : DerivedCategory.Plus X.Modules) :=
  CategoryTheory.Prod.sectL (DC X)ᵒᵖ M ⋙ F

abbrev ambientSecond {X : Scheme.{u}} (F : AmbientHom X) (G : DC X) :=
  CategoryTheory.Prod.sectR (op G) (DerivedCategory.Plus X.Modules) ⋙ F

/-- Insert an isomorphism in the fixed coefficient. -/
def ambientFirstIso {X : Scheme.{u}} (F : AmbientHom X)
    {M N : DerivedCategory.Plus X.Modules} (e : M ≅ N) :
    ambientFirst F M ≅ ambientFirst F N :=
  NatIso.ofComponents (fun G => F.mapIso ((Iso.refl G).prod e)) (by
    intro G G' f
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    apply Prod.ext
    · change f ≫ 𝟙 _ = 𝟙 _ ≫ f
      exact (Category.comp_id _).trans (Category.id_comp _).symm
    · change 𝟙 _ ≫ e.hom = e.hom ≫ 𝟙 _
      exact (Category.id_comp _).trans (Category.comp_id _).symm)

/-- Insert an isomorphism in the fixed source, with the opposite direction. -/
def ambientSecondIso {X : Scheme.{u}} (F : AmbientHom X)
    {G K : DC X} (e : G ≅ K) : ambientSecond F K ≅ ambientSecond F G :=
  NatIso.ofComponents (fun M => F.mapIso ((Iso.op e).prod (Iso.refl M))) (by
    intro M M' f
    change F.map _ ≫ F.map _ = F.map _ ≫ F.map _
    rw [← F.map_comp, ← F.map_comp]
    congr 1
    apply Prod.ext
    · change 𝟙 _ ≫ e.hom.op = e.hom.op ≫ 𝟙 _
      exact (Category.id_comp _).trans (Category.comp_id _).symm
    · change f ≫ 𝟙 _ = 𝟙 _ ≫ f
      exact (Category.comp_id _).trans (Category.id_comp _).symm)

def injectiveQShiftIso {X : Scheme.{u}} (I : InjectiveComplex X) (a : ℤ) :
    (injectiveQ X).obj (injectiveShift I a) ≅ ((injectiveQ X).obj I)⟦a⟧ :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.QCompιIso X.Modules).app
        ⟨(injectiveShift I a).obj, (injectiveShift I a).property.1⟩ ≪≫
      (DerivedCategory.Q.commShiftIso a).app I.obj ≪≫
      (shiftFunctor (DC X) a).mapIso
        (((DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩).symm) ≪≫
      ((DerivedCategory.Plus.ι.commShiftIso a).app ((injectiveQ X).obj I)).symm)

def InjectiveLocalization : Prop :=
  ∀ (X : Scheme.{u}), (injectiveQ X).IsLocalization (injectiveHomProperty X)

def InjectiveFull : Prop := ∀ (X : Scheme.{u}), (injectiveQ X).Full

def InjectiveConeType : Type (u + 1) :=
  ∀ {X : Scheme.{u}} {I J : InjectiveComplex X}, (I ⟶ J) → InjectiveComplex X

def InjectiveConeLaws (model : InjectiveConeType.{u}) : Prop :=
  ∀ {X : Scheme.{u}} {I J : InjectiveComplex X} (f : I ⟶ J),
    (model f).obj = CochainComplex.mappingCone f.hom

structure InternalMapLaws (H : InternalMaps.{u}) : Prop where
  id {X : Scheme.{u}} (A B : X.Modules) :
    H.map (𝟙 A) (𝟙 B) = 𝟙 (_root_.SchemeFoundations.LineBundleSpecs.internalHom A B)
  comp {X : Scheme.{u}} {A A' A'' B B' B'' : X.Modules}
    (a : A' ⟶ A) (a' : A'' ⟶ A') (b : B ⟶ B') (b' : B' ⟶ B'') :
    H.map a b ≫ H.map a' b' = H.map (a' ≫ a) (b ≫ b')
  right_zero {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) :
    H.map a (0 : B ⟶ B') = 0
  left_zero {X : Scheme.{u}} {A A' B B' : X.Modules} (b : B ⟶ B') :
    H.map (0 : A' ⟶ A) b = 0
  right_neg {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    H.map a (-b) = -H.map a b
  left_neg {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b : B ⟶ B') :
    H.map (-a) b = -H.map a b
  right_add {X : Scheme.{u}} {A A' B B' : X.Modules} (a : A' ⟶ A) (b c : B ⟶ B') :
    H.map a (b + c) = H.map a b + H.map a c
  left_add {X : Scheme.{u}} {A A' B B' : X.Modules} (a a' : A' ⟶ A) (b : B ⟶ B') :
    H.map (a + a') b = H.map a b + H.map a' b

/-- The shift structures on all partial functors of the same model. -/
structure ModelShifts {H : InternalMaps.{u}} (S : SignedModel H)
    (F : ∀ X : Scheme.{u}, AmbientHom X) (D : LocalizedModel S) where
  signedFirstShift {X : Scheme.{u}} (B : Complex X) : (signedFirst S B).CommShift ℤ
  signedSecondShift {X : Scheme.{u}} (A : Complex X) : (signedSecond S A).CommShift ℤ
  ambientFirstShift {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules) :
    (ambientFirst (F X) M).CommShift ℤ
  ambientSecondShift {X : Scheme.{u}} (G : DC X) : (ambientSecond (F X) G).CommShift ℤ
  firstShift {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules) : (D.first M).CommShift ℤ
  secondShift {X : Scheme.{u}} (G : DerivedCategory.Bounded X.Modules) : (D.second G).CommShift ℤ

/-- Compatibility with the signed components, localization, and changes in the fixed input. -/
structure ModelShiftLaws {H : InternalMaps.{u}} {S : SignedModel H} (sh : ShiftComparisons S)
    {F : ∀ X : Scheme.{u}, AmbientHom X} (e : ∀ X, AmbientFactors S (F X))
    {D : LocalizedModel S} (C : ModelShifts S F D) : Prop where
  signedFirstComponent {X : Scheme.{u}} (A B : Complex X) (a : ℤ) :
    letI := C.signedFirstShift B
    ((signedFirst S B).commShiftIso (-a)).symm.app (op A) ≪≫
      (signedFirst S B).mapIso
        ((shiftFunctorOpIso _ (-a) a (by omega)).app (op A)) =
      sh.left A B a
  signedSecondComponent {X : Scheme.{u}} (A B : Complex X) (a : ℤ) :
    letI := C.signedSecondShift A
    ((signedSecond S A).commShiftIso a).symm.app B = sh.right A B a
  ambientFirstOnRepresentatives {X : Scheme.{u}} (A : Complex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let G := DerivedCategory.Q.obj A
    let M := (injectiveQ X).obj I
    let P := ambientFirst (F X) M
    letI := C.ambientFirstShift M
    let eOp := (shiftFunctorOpIso _ (-a) a (by omega)).app (op G)
    (P.commShiftIso (-a)).symm.app (op G) ≪≫
      P.mapIso (eOp ≪≫ Iso.op ((DerivedCategory.Q.commShiftIso a).app A)) ≪≫
      (e X).app (op (A⟦a⟧), I) =
    (shiftFunctor (DC X) (-a)).mapIso ((e X).app (op A, I)) ≪≫
      ((DerivedCategory.Q.commShiftIso (-a)).app (totalObj S A I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.left A I.obj a)
  ambientSecondOnRepresentatives {X : Scheme.{u}} (A : Complex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let M := (injectiveQ X).obj I
    let P := ambientSecond (F X) (DerivedCategory.Q.obj A)
    letI := C.ambientSecondShift (DerivedCategory.Q.obj A)
    (P.commShiftIso a).symm.app M ≪≫ P.mapIso (injectiveQShiftIso I a).symm ≪≫
      (e X).app (op A, injectiveShift I a) =
    (shiftFunctor (DC X) a).mapIso ((e X).app (op A, I)) ≪≫
      ((DerivedCategory.Q.commShiftIso a).app (totalObj S A I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.right A I.obj a)
  ambientFirstFixedInput {X : Scheme.{u}} {M N : DerivedCategory.Plus X.Modules}
      (i : M ≅ N) :
    letI := C.ambientFirstShift M
    letI := C.ambientFirstShift N
    NatTrans.CommShift (ambientFirstIso (F X) i).hom ℤ
  ambientSecondFixedInput {X : Scheme.{u}} {G K : DC X} (i : G ≅ K) :
    letI := C.ambientSecondShift G
    letI := C.ambientSecondShift K
    NatTrans.CommShift (ambientSecondIso (F X) i).hom ℤ
  firstOnRepresentatives {X : Scheme.{u}} (A : BoundedComplex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let G := (boundedQ X).obj A
    let M := (injectiveQ X).obj I
    letI := C.firstShift M
    let F := D.first M
    let eA : (boundedQ X).obj (boundedShift A a) ≅ G⟦a⟧ :=
      DerivedCategory.Bounded.ι.preimageIso
        ((DerivedCategory.Q.commShiftIso a).app A.obj ≪≫
          ((DerivedCategory.Bounded.ι.commShiftIso a).app G).symm)
    let eOp := (Pretriangulated.shiftFunctorOpIso _ (-a) a (by omega)).app (op G)
    DerivedCategory.Plus.ι.mapIso
      ((F.commShiftIso (-a)).symm.app (op G) ≪≫ F.mapIso (eOp ≪≫ Iso.op eA)) ≪≫
      D.realize (boundedShift A a) I =
    (DerivedCategory.Plus.ι.commShiftIso (-a)).app (F.obj (op G)) ≪≫
      (shiftFunctor (DC X) (-a)).mapIso (D.realize A I) ≪≫
      ((DerivedCategory.Q.commShiftIso (-a)).app (totalObj S A.obj I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.left A.obj I.obj a)
  secondOnRepresentatives {X : Scheme.{u}} (A : BoundedComplex X) (I : InjectiveComplex X)
      (a : ℤ) :
    let G := (boundedQ X).obj A
    let M := (injectiveQ X).obj I
    letI := C.secondShift G
    let F := D.second G
    let eI : (injectiveQ X).obj (injectiveShift I a) ≅ M⟦a⟧ :=
      DerivedCategory.Plus.ι.preimageIso
        ((DerivedCategory.Plus.QCompιIso X.Modules).app
            ⟨(injectiveShift I a).obj, (injectiveShift I a).property.1⟩ ≪≫
          (DerivedCategory.Q.commShiftIso a).app I.obj ≪≫
          (shiftFunctor (DC X) a).mapIso
            (((DerivedCategory.Plus.QCompιIso X.Modules).app ⟨I.obj, I.property.1⟩).symm) ≪≫
          ((DerivedCategory.Plus.ι.commShiftIso a).app M).symm)
    DerivedCategory.Plus.ι.mapIso
      ((F.commShiftIso a).symm.app M ≪≫ F.mapIso eI.symm) ≪≫
      D.realize A (injectiveShift I a) =
    (DerivedCategory.Plus.ι.commShiftIso a).app (F.obj M) ≪≫
      (shiftFunctor (DC X) a).mapIso (D.realize A I) ≪≫
      ((DerivedCategory.Q.commShiftIso a).app (totalObj S A.obj I.obj)).symm ≪≫
      DerivedCategory.Q.mapIso (sh.right A.obj I.obj a)

/-- The bounded model takes values in the bounded-below category and is the
restriction of the ambient localization, with the same comparison on models. -/
structure ModelConstruction {H : InternalMaps.{u}} {S : SignedModel H}
    (sh : ShiftComparisons S) (ev : DerivedSheafHomCochains.UnitComparison S) where
  ambient (X : Scheme.{u}) : AmbientHom X
  factors (X : Scheme.{u}) : AmbientFactors S (ambient X)
  localized : LocalizedModel S
  boundedAmbient (X : Scheme.{u}) : localized.rHom X ⋙ DerivedCategory.Plus.ι ≅
    (DerivedCategory.Bounded.ι.op.prod (𝟭 (DerivedCategory.Plus X.Modules))) ⋙ ambient X
  realize_ambient {X : Scheme.{u}} (A : BoundedComplex X) (I : InjectiveComplex X) :
    localized.realize A I =
      (boundedAmbient X).app (op ((boundedQ X).obj A), (injectiveQ X).obj I) ≪≫
        (factors X).app (op A.obj, I)
  openComparison : OpenComparison localized
  unitComparison : UnitComparison localized ev
  shifts : ModelShifts S ambient localized
  shiftLaws : ModelShiftLaws sh factors shifts

def modelsType : Prop :=
  ∀ {H : InternalMaps.{u}} (S : SignedModel H) (sh : ShiftComparisons S)
    (ev : DerivedSheafHomCochains.UnitComparison S), Nonempty (ModelConstruction sh ev)

def injectiveConeExists : Prop := ∃ model : InjectiveConeType.{u}, InjectiveConeLaws model

def internalMapLawsType : Prop := ∀ (H : InternalMaps.{u}), InternalMapLaws H

end Specs.SchemeFoundations.DerivedSheafHomLocalizedModels
