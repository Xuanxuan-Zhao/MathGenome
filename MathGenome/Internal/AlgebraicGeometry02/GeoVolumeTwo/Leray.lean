import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointwiseAffineUnitRoof
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProj
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Leray
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
open SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
open AdvancedHomologicalAlgebra.GrothendieckEdges
open AdvancedHomologicalAlgebra.G05FilteredEdges (exact_conjugate transgression)
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)

universe u
noncomputable section
attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace GeoVolumeTwo.Leray

theorem transportFive {C : Type*} [Category* C] [Abelian C]
    {A B D E F A' B' D' E' F' : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : D ⟶ E} {d : E ⟶ F}
    (h : ClassicalFiveTerms a b c d)
    (i : A' ≅ A) (j : B' ≅ B) (k : D' ≅ D) (l : E' ≅ E) (m : F' ≅ F) :
    ClassicalFiveTerms (i.hom ≫ a ≫ j.inv) (j.hom ≫ b ≫ k.inv)
      (k.hom ≫ c ≫ l.inv) (l.hom ≫ d ≫ m.inv) := by
  have := h.mono
  refine ⟨inferInstance, ?_, ?_, ?_, exact_conjugate i j k _ _ _ h.exact_f_g _,
    exact_conjugate j k l _ _ _ h.exact_g_d _, exact_conjugate k l m _ _ _ h.exact_d_h _⟩
  all_goals simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h.fg,
    reassoc_of% h.gd, reassoc_of% h.dh, zero_comp, comp_zero]

section
variable {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
local notation "P" => Scheme.Modules.pushforward g
local notation "G" => sections U

def pageBoundary (L : Package P G) : objectSequence P G L ⋙ pageEval 0 0 1 ⟶
    objectSequence P G L ⋙ pageEval 0 2 2 where
  app F := transgression ((objectSequence P G L).obj F)
  naturality _ _ f := ((objectSequence P G L).map f).differential_comm 0 0 1

def boundary (L : Package P G) (E : ObjectEdges P G L) : Boundary g U :=
  (isoWhiskerRight (natRightDerivedIso P 1) G).inv ≫
    ((E.columnPage 1).inv ≫ pageBoundary g U L ≫ (E.rowPage 2).hom) ≫
      (isoWhiskerLeft P (natRightDerivedIso G 2)).hom

theorem exact_boundary (L : Package P G) (E : ObjectEdges P G L) : ExactAtOpen g U L E (boundary g U L E) := by
  intro F
  exact transportFive (E.fiveTerms F)
    ((isoWhiskerLeft P (natRightDerivedIso G 1)).app F).symm
    ((targetCohomologyIso g U 1).app F).symm
    ((isoWhiskerRight (natRightDerivedIso P 1) G).app F).symm
    ((isoWhiskerLeft P (natRightDerivedIso G 2)).app F).symm
    ((targetCohomologyIso g U 2).app F).symm
end

theorem fiveTerms : Specs.GeoVolumeTwo.Leray.fiveTerms.{u} :=
  fun g U L E => ⟨_, exact_boundary g U L E⟩

theorem pullback : Specs.GeoVolumeTwo.Leray.pullback.{u} := by
  intro X Y g _ U L E
  refine ⟨boundary g U L E, ?_⟩
  have h := transportFive (exact_boundary g U L E (SchemeFoundations.LineBundles.unit X))
    (asIso ((cohomology U 1).map (structureMap g))) (Iso.refl _) (Iso.refl _)
    (asIso ((cohomology U 2).map (structureMap g))) (Iso.refl _)
  simpa only [asIso_hom, asIso_inv, Iso.refl_inv, Iso.refl_hom, Category.comp_id,
    Category.id_comp] using h

theorem localization : Specs.GeoVolumeTwo.Leray.localization.{u} := by
  refine ⟨SchemeFoundations.SeparatedCohomologyLocalization.flatBaseChange,
    ZCoh.localization.2.1, ?_⟩
  intro A X g _ _ F hF
  have ac (q n : ℕ) (hn : 0 < n) :
      IsZero ((cohomology (⊤ : (Spec A).Opens) n).obj ((higherDirectImage g q).obj F)) := by
    obtain ⟨e⟩ := ZCoh.localization.2.1 g F hF q
    exact (ZCoh.acyclicity.1 (Spec A) _ n hn).of_iso ((cohomology ⊤ n).mapIso e.symm)
  obtain ⟨L, E, _, hc⟩ := SchemeFoundations.AcyclicPushforwardCohomology.leray g ⊤
  refine ⟨L, E, hc F (fun p q => ac q p) 1, ?_⟩
  intro n hn
  obtain ⟨e, _⟩ := ZCoh.degreeZero.1.2 g
  exact (ac 0 n hn).of_iso ((cohomology ⊤ n).mapIso (e.app F).symm)

theorem edgeRestriction : edgeRestrictionType.{u} :=
  SchemeFoundations.AcyclicPushforwardCohomology.edgeRestriction

end GeoVolumeTwo.Leray

namespace GeoVolumeTwo.Leray
open AdvancedHomologicalAlgebra.GroupHochschildSerre
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition
open SchemeFoundations.AcyclicPushforwardCohomology
open private rowEdgeFactor columnEdgeFactor columnTruncationEdge hyperRestrictionColumn from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
open private exactHomologyIso from
  MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open Pretriangulated

section
variable {Y : Scheme.{u}} (U : Y.Opens)

def triangleBoundary :
    (DerivedCategory.Plus.TStructure.t (C := Y.Modules)).truncGE 1 ⋙ hyperValue U 1 ⟶ (DerivedCategory.Plus.TStructure.t (C := Y.Modules)).truncLE 0 ⋙ hyperValue U 2 where
  app K := (DerivedCategory.Plus.homologyFunctor _ 0).homologySequenceδ
    ((sections U).rightDerivedFunctorPlus.mapTriangle.obj (((DerivedCategory.Plus.TStructure.t (C := Y.Modules)).triangleLEGE 0 1 rfl).obj K)) 1 2 rfl
  naturality _ _ f := (DerivedCategory.Plus.homologyFunctor _ 0).homologySequenceδ_naturality
    ((sections U).rightDerivedFunctorPlus.mapTriangle.map (((DerivedCategory.Plus.TStructure.t (C := Y.Modules)).triangleLEGE 0 1 rfl).map f)) 1 2 rfl

lemma highEdgeIso {X : Scheme.{u}} (g : X ⟶ Y)
    (L : Package (Scheme.Modules.pushforward g) (sections U))
    (E : ObjectEdges _ _ L) (K : DerivedCategory.Plus Y.Modules) :
    IsIso ((derivedTruncationEdge (sections U) 1).app (((DerivedCategory.Plus.TStructure.t (C := Y.Modules)).truncGE 1).obj K)) := by
  erw [← columnTruncationEdge g U L E 1]
  simp only [ColumnTruncation.edge, NatTrans.comp_app, whiskerRight_app,
    whiskerLeft_app, associator_hom_app, isoWhiskerLeft_hom]
  infer_instance

lemma triangleRestriction {V : Y.Opens} (h : V ≤ U) (K : DerivedCategory.Plus Y.Modules) :
    (triangleBoundary U).app K ≫ (hyperRestrictionValue h 2).app (((DerivedCategory.Plus.TStructure.t (C := Y.Modules)).truncLE 0).obj K) =
      (hyperRestrictionValue h 1).app (((DerivedCategory.Plus.TStructure.t (C := Y.Modules)).truncGE 1).obj K) ≫
        (openScalars h).map ((triangleBoundary V).app K) := by
  let R := (sections U).rightDerivedFunctorPlus
  let S := (sections V).rightDerivedFunctorPlus
  let J := openScalars h
  let η : R ⟶ S ⋙ J.rightDerivedFunctorPlus :=
    (sectionsRestriction h).rightDerivedFunctorPlus ≫ comparisonValue (sections V) J
  let T := ((DerivedCategory.Plus.TStructure.t (C := Y.Modules)).triangleLEGE 0 1 rfl).obj K
  let f : ShiftedHom T.obj₃ T.obj₁ (1 : ℤ) := T.mor₃
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(Y, U)) 0
  let H' := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(Y, V)) 0
  have hn := ShiftedHom.map_naturality f η
  simp only [ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp] at hn
  rw [ShiftedHom.comp_map] at hn
  have hh := congrArg (fun a => H.shiftMap a 1 2 rfl) hn
  rw [H.shiftMap_comp, H.shiftMap_comp'] at hh
  simp only [hyperRestrictionValue, hyperPostcomposeValue, derivedColumn_exact,
    NatTrans.comp_app, whiskerRight_app, whiskerLeft_app, associator_inv_app, Category.comp_id]
  simp only [← Category.assoc, ← Functor.map_comp]
  change (H.shiftMap (f.map R) 1 2 rfl ≫ (H.shift 2).map (η.app T.obj₁)) ≫
      (exactHomologyIso J 2).hom.app (S.obj T.obj₁) =
    ((H.shift 1).map (η.app T.obj₃) ≫ (exactHomologyIso J 1).hom.app (S.obj T.obj₃)) ≫
      J.map (H'.shiftMap (f.map S) 1 2 rfl)
  rw [hh, Category.assoc, exactHomologyIso_shiftMap, Category.assoc]
end

section
variable {X Y : Scheme.{u}} (g : X ⟶ Y) (U : Y.Opens)
local notation "P" => Scheme.Modules.pushforward g
local notation "G" => sections U
local notation "τ" => DerivedCategory.Plus.TStructure.t (C := Y.Modules)
set_option quotPrecheck false
local notation "K" => (DerivedCategory.Plus.singleFunctor X.Modules 0 ⋙
  (Scheme.Modules.pushforward g).rightDerivedFunctorPlus)
local notation "H" => DerivedCategory.Plus.homologyFunctor Y.Modules 1

def highProjection : K ⋙ H ≅ (K ⋙ (τ).truncGE 1) ⋙ H := by
  let a : K ⋙ H ⟶ (K ⋙ (τ).truncGE 1) ⋙ H :=
    whiskerLeft K (whiskerRight ((τ).truncGEπ 1) H)
  haveI (F : X.Modules) : IsIso (a.app F) := homology_truncGEπ_isIso _ 1 1 le_rfl
  haveI := NatIso.isIso_of_isIso_app a
  exact asIso a

def highIso (L : Package P G) (E : ObjectEdges P G L) :
    (K ⋙ (τ).truncGE 1) ⋙ hyperValue U 1 ≅ higherDirectImage g 1 ⋙ G := by
  let a := whiskerLeft (K ⋙ (τ).truncGE 1) (derivedTruncationEdge G 1)
  haveI (F : X.Modules) : IsIso (a.app F) := highEdgeIso U g L E _
  haveI := NatIso.isIso_of_isIso_app a
  exact asIso a ≪≫ isoWhiskerRight ((highProjection g).symm ≪≫ higherDirectImageModelIso g 1) G


def lowIso (L₀ : Package P (sections ⊤)) (E₀ : ObjectEdges P (sections ⊤) L₀) (n : ℕ) :
    (K ⋙ (τ).truncLE 0) ⋙ hyperValue U n ≅ P ⋙ cohomology U n :=
  isoWhiskerRight E₀.zeroTruncation.symm (hyperValue U n) ≪≫
    isoWhiskerLeft P (cohomologyModelIso U n)

def connecting (L₀ : Package P (sections ⊤)) (E₀ : ObjectEdges P (sections ⊤) L₀) (L : Package P G) (E : ObjectEdges P G L) : Boundary g U :=
  (highIso g U L E).inv ≫ whiskerLeft K (triangleBoundary U) ≫ (lowIso g U L₀ E₀ 2).hom

lemma triangleFive (F : X.Modules) :
    ClassicalFiveTerms
      ((hyperValue U 1).map (((τ).truncLEι 0).app ((K).obj F)))
      ((hyperValue U 1).map (((τ).truncGEπ 1).app ((K).obj F)))
      ((triangleBoundary U).app ((K).obj F))
      ((hyperValue U 2).map (((τ).truncLEι 0).app ((K).obj F))) := by
  let R := (sections U).rightDerivedFunctorPlus
  let T := R.mapTriangle.obj (((τ).triangleLEGE 0 1 rfl).obj ((K).obj F))
  have hT : T ∈ distTriang _ := R.map_distinguished _ ((τ).triangleLEGE_distinguished 0 1 rfl _)
  let B := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(Y, U)) 0
  refine ⟨?_, B.homologySequence_comp T hT 1, B.comp_homologySequenceδ T hT 1 2 rfl,
    B.homologySequenceδ_comp T hT 1 2 rfl, B.homologySequence_exact₂ T hT 1,
    B.homologySequence_exact₃ T hT 1 2 rfl, B.homologySequence_exact₁ T hT 1 2 rfl⟩
  exact (B.homologySequence_mono_shift_map_mor₁_iff T hT 0 1 rfl).mpr (by
    haveI : T.obj₃.IsGE 1 := by
      exact preservesLowerBounds _ _ (sections U) (((τ).truncGE 1).obj ((K).obj F)) 1 (by infer_instance)
    exact (DerivedCategory.Plus.isZero_homology_of_isGE T.obj₃ 1 0 (by decide)).eq_of_src _ _)

lemma rowTriangle (L₀ : Package P (sections ⊤)) (E₀ : ObjectEdges P (sections ⊤) L₀) (L : Package P G) (F : X.Modules) (n : ℕ) :
    (lowIso g U L₀ E₀ n).inv.app F ≫
      (hyperValue U n).map (((τ).truncLEι 0).app ((K).obj F)) ≫
      (iteratedAbutmentIso g U L n).hom.app F =
      (rowEdgeValue g U L n).app F := by
  rw [rowEdgeFactor, E₀.zeroTruncation_hom]
  simp only [lowIso, Iso.trans_inv, NatTrans.comp_app, isoWhiskerLeft_inv,
    isoWhiskerRight_inv, Iso.symm_inv, whiskerLeft_app, whiskerRight_app,
    Category.assoc, Functor.map_comp]

lemma columnTriangle (L : Package P G) (E : ObjectEdges P G L) (F : X.Modules) :
    (iteratedAbutmentIso g U L 1).inv.app F ≫
      (hyperValue U 1).map (((τ).truncGEπ 1).app ((K).obj F)) ≫
      (highIso g U L E).hom.app F =
      (columnEdgeValue g U L E 1).app F := by
  rw [columnEdgeFactor]
  let π := ((τ).truncGEπ 1).app ((K).obj F)
  let e := (highProjection g).app F
  let b := (higherDirectImageModelIso g 1).hom.app F
  let D := derivedTruncationEdge G 1
  change _ ≫ (hyperValue U 1).map π ≫ D.app _ ≫ (G).map (e.inv ≫ b) =
    _ ≫ D.app _ ≫ (G).map b
  have h : (hyperValue U 1).map π ≫ D.app _ = D.app _ ≫ (G).map e.hom :=
    D.naturality π
  erw [reassoc_of% h, ← Functor.map_comp, e.hom_inv_id_assoc]

lemma exact_connecting (L₀ : Package P (sections ⊤)) (E₀ : ObjectEdges P (sections ⊤) L₀)
    (L : Package P G) (E : ObjectEdges P G L) :
    ExactAtOpen g U L E (connecting g U L₀ E₀ L E) := by
  intro F
  have h := transportFive (triangleFive g U F)
    ((lowIso g U L₀ E₀ 1).app F).symm
    ((iteratedAbutmentIso g U L 1).app F).symm
    ((highIso g U L E).app F).symm
    ((lowIso g U L₀ E₀ 2).app F).symm
    ((iteratedAbutmentIso g U L 2).app F).symm
  rw [← rowTriangle g U L₀ E₀ L F 1, ← rowTriangle g U L₀ E₀ L F 2,
    ← columnTriangle g U L E F]
  exact h

lemma highRestriction {V : Y.Opens} (h : V ≤ U)
    (L : Package P G) (E : ObjectEdges P G L)
    (L' : Package P (sections V)) (E' : ObjectEdges P (sections V) L') (F : X.Modules) :
    (highIso g U L E).hom.app F ≫ (sectionsRestriction h).app ((higherDirectImage g 1).obj F) =
      (hyperRestrictionValue h 1).app (((τ).truncGE 1).obj ((K).obj F)) ≫
        (openScalars h).map ((highIso g V L' E').hom.app F) := by
  let Z := ((τ).truncGE 1).obj ((K).obj F)
  let a := ((highProjection g).symm ≪≫ higherDirectImageModelIso g 1).hom.app F
  let D := fun W : Y.Opens => (derivedTruncationEdge (sections W) 1).app Z
  have hd : (hyperRestrictionValue h 1).app Z ≫ (openScalars h).map (D V) =
      D U ≫ (sectionsRestriction h).app ((H).obj Z) := by
    have hh := congrArg (fun α => α.app Z) (hyperRestrictionColumn h 1)
    simpa only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
      Category.comp_id] using hh
  change (D U ≫ (G).map a) ≫ (sectionsRestriction h).app _ =
    _ ≫ (openScalars h).map (D V ≫ (sections V).map a)
  erw [(openScalars h).map_comp (D V) ((sections V).map a), reassoc_of% hd, Category.assoc,
    (sectionsRestriction h).naturality a]
  rfl

lemma lowRestriction {V : Y.Opens} (h : V ≤ U)
    (L₀ : Package P (sections ⊤)) (E₀ : ObjectEdges P (sections ⊤) L₀) (F : X.Modules) :
    (lowIso g U L₀ E₀ 2).hom.app F ≫ (stalkRestrictionValue h 2).app ((P).obj F) =
      (hyperRestrictionValue h 2).app (((τ).truncLE 0).obj ((K).obj F)) ≫
        (openScalars h).map ((lowIso g V L₀ E₀ 2).hom.app F) := by
  let a := E₀.zeroTruncation.inv.app F
  let e := (cohomologyModelIso U 2).app ((P).obj F)
  let e' := (cohomologyModelIso V 2).app ((P).obj F)
  let r := hyperRestrictionValue h 2
  change ((hyperValue U 2).map a ≫ e.hom) ≫ e.inv ≫ r.app _ ≫ (openScalars h).map e'.hom =
    r.app _ ≫ (openScalars h).map ((hyperValue V 2).map a ≫ e'.hom)
  erw [Category.assoc, e.hom_inv_id_assoc, Functor.map_comp, ← Category.assoc, r.naturality a]
  exact Category.assoc _ _ _

lemma connectingRestriction {V : Y.Opens} (h : V ≤ U)
    (L₀ : Package P (sections ⊤)) (E₀ : ObjectEdges P (sections ⊤) L₀)
    (L : Package P G) (E : ObjectEdges P G L)
    (L' : Package P (sections V)) (E' : ObjectEdges P (sections V) L') (F : X.Modules) :
    (connecting g U L₀ E₀ L E).app F ≫ (stalkRestrictionValue h 2).app ((P).obj F) =
      (sectionsRestriction h).app ((higherDirectImage g 1).obj F) ≫
        (openScalars h).map ((connecting g V L₀ E₀ L' E').app F) := by
  apply (cancel_epi ((highIso g U L E).hom.app F)).mp
  rw [← Category.assoc, ← Category.assoc, highRestriction g U h L E L' E' F]
  simp only [connecting, NatTrans.comp_app, whiskerLeft_app, Iso.hom_inv_id_app_assoc]
  erw [Category.assoc, lowRestriction g U h L₀ E₀ F,
    reassoc_of% (triangleRestriction U h ((K).obj F)),
    Category.assoc _ ((openScalars h).map ((highIso g V L' E').hom.app F)),
      ← (openScalars h).map_comp ((highIso g V L' E').hom.app F),
      Iso.hom_inv_id_app_assoc, (openScalars h).map_comp ((triangleBoundary V).app ((K).obj F))]
  rfl

end

theorem restriction : Specs.GeoVolumeTwo.Leray.restriction.{u} := by
  refine ⟨edgeRestriction, ?_⟩
  intro X Y g
  choose L E _ using fun U : Y.Opens => SchemeFoundations.AcyclicPushforwardCohomology.leray g U
  exact ⟨L, E, fun U => connecting g U (L ⊤) (E ⊤) (L U) (E U),
    fun U => exact_connecting g U (L ⊤) (E ⊤) (L U) (E U),
    fun {U V} h F => connectingRestriction g U h (L ⊤) (E ⊤) (L U) (E U) (L V) (E V) F⟩

end GeoVolumeTwo.Leray

namespace GeoVolumeTwo.Leray
open private baseTopIso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SeparatedCohomologyLocalization
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedIso rightDerivedPostcompose)

abbrev affineScalars (A : CommRingCat.{u}) :=
  ModuleCat.restrictScalars.{u} (Scheme.ΓSpecIso A).inv.hom

def sourceIso {A : Type u} [CommRing A] (Z : SchemeOverRing A) :
    (cohomology (Z.hom ⁻¹ᵁ ⊤) 1 ⋙ inverseImageScalars Z.hom ⊤) ⋙ affineScalars (CommRingCat.of A) ≅
      LinearAlgebraicGroups.Specs.OrderedCechComparison.cohomology Z 1 := by
  let S := Scheme.Modules.pushforward Z.hom ⋙ sections ⊤
  let e : S ⋙ affineScalars (CommRingCat.of A) ≅
      LinearAlgebraicGroups.Specs.OrderedCechComparison.sectionsFunctor Z :=
    baseTopIso Z.hom
  exact isoWhiskerRight ((targetCohomologyIso Z.hom ⊤ 1).symm ≪≫
    natRightDerivedIso S 1) (affineScalars (CommRingCat.of A)) ≪≫
    (rightDerivedPostcompose S (affineScalars (CommRingCat.of A)) 1).symm ≪≫ rightDerivedIso e 1
end GeoVolumeTwo.Leray

namespace GeoVolumeTwo.Leray
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open LinearAlgebraicGroups.Specs.OrderedCechComparison (IsCohomologyMap)
variable {A B : Type u} [CommRing A] [CommRing B]

abbrev sourceH (Z : SchemeOverRing A) (F : Z.left.Modules) :=
  (LinearAlgebraicGroups.Specs.OrderedCechComparison.cohomology Z 1).obj F

abbrev imageH (Z : SchemeOverRing A) (F : Z.left.Modules) :=
  (affineScalars (CommRingCat.of A)).obj
    ((sections ⊤).obj ((higherDirectImage Z.hom 1).obj F))

def affineColumn (Z : SchemeOverRing A) (F : Z.left.Modules)
    (L : Package (Scheme.Modules.pushforward Z.hom) (sections ⊤))
    (E : ObjectEdges _ _ L) : sourceH Z F ⟶ imageH Z F :=
  (sourceIso Z).inv.app F ≫ (affineScalars (CommRingCat.of A)).map
    ((columnEdgeValue Z.hom ⊤ L E 1).app F)

lemma affineColumnIso (Z : SchemeOverRing A) [CompactSpace Z.left] [IsSeparated Z.hom]
    (F : Z.left.Modules) (hF : F.IsQuasicoherent) :
    ∃ (L : Package (Scheme.Modules.pushforward Z.hom) (sections ⊤))
      (E : ObjectEdges _ _ L), IsIso (affineColumn Z F L E) := by
  obtain ⟨L, E, h, _⟩ := localization.2.2 Z.hom F hF
  refine ⟨L, E, ?_⟩
  unfold affineColumn
  infer_instance

theorem flatColumn (φ : A →+* B) (hφ : φ.Flat) (Z : SchemeOverRing A)
    [CompactSpace Z.left] [IsSeparated Z.hom] (F : Z.left.Modules) (hF : F.IsQuasicoherent) :
    let W := (changeBase φ).obj Z
    let M := fibreSheaf φ Z F
    let T := ModuleCat.extendScalars.{u,u,u} φ
    ∃ (L : Package (Scheme.Modules.pushforward Z.hom) (sections ⊤))
      (E : ObjectEdges _ _ L)
      (L' : Package (Scheme.Modules.pushforward W.hom) (sections ⊤))
      (E' : ObjectEdges _ _ L')
      (e : T.obj (sourceH Z F) ≅ sourceH W M) (i : T.obj (imageH Z F) ≅ imageH W M),
      IsCohomologyMap φ (fibreProjection φ Z) (fibreProjection_over φ Z)
        (fibreCoefficientMap φ Z F) 1 ((ModuleCat.extendRestrictScalarsAdj φ).homEquiv _ _ e.hom) ∧
      T.map (affineColumn Z F L E) ≫ i.hom = e.hom ≫ affineColumn W M L' E' := by
  intro W M T
  have : IsSeparated W.hom := by
    change IsSeparated (Limits.pullback.snd Z.hom (Spec.map (CommRingCat.ofHom φ)))
    infer_instance
  have : CompactSpace W.left := by
    change CompactSpace (Limits.pullback Z.hom (Spec.map (CommRingCat.ofHom φ)) : Scheme)
    infer_instance
  have : M.IsQuasicoherent := SchemeFoundations.RelativeProj.isQuasicoherent_pullback (fibreProjection φ Z) F hF
  obtain ⟨L, E, h⟩ := affineColumnIso Z F hF
  obtain ⟨L', E', h'⟩ := affineColumnIso W M inferInstance
  obtain ⟨e, he⟩ := localization.1 φ hφ Z F hF 1
  exact ⟨L, E, L', E', e, (asIso (T.map (affineColumn Z F L E))).symm ≪≫ e ≪≫
    asIso (affineColumn W M L' E'), he, by simp⟩
end GeoVolumeTwo.Leray

theorem GeoVolumeTwo.Leray.flatImages : Specs.GeoVolumeTwo.Leray.flatImages.{u} :=
  SchemeFoundations.FlatHigherImageBaseChange.flatBaseChange

/- Normalize the truncation edge on complexes concentrated in a single degree. -/
section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open AdvancedHomologicalAlgebra.GrothendieckEdges
open AdvancedHomologicalAlgebra.GroupHochschildSerre
open AdvancedHomologicalAlgebra.LieHochschildSerre
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open SchemeFoundations.HigherImageBaseChangeMap
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.Leray
section
variable {B C : Type*} [Category* B] [Category* C] [Abelian B] [Abelian C]
  (U : B ⥤ C) [U.Additive] [PreservesFiniteLimits U]

lemma singleClass (n : ℤ) (X : B) :
    homologyMap ((singleMapHomologicalComplex U (.up ℤ) n).inv.app X) n ≫
      compareHomology U (((CochainComplex.singleFunctor B n).obj X).sc n) ≫
      U.map (singleObjHomologySelfIso (.up ℤ) n X).hom =
    (singleObjHomologySelfIso (.up ℤ) n (U.obj X)).hom := by
  let K := (CochainComplex.singleFunctor B n).obj X
  let L := (CochainComplex.singleFunctor C n).obj (U.obj X)
  let f : L ⟶ (U.mapHomologicalComplex (.up ℤ)).obj K :=
    (singleMapHomologicalComplex U (.up ℤ) n).inv.app X
  apply (cancel_epi (L.homologyπ n)).1
  rw [homologyπ_singleObjHomologySelfIso_hom, ← Category.assoc,
    homologyπ_naturality, Category.assoc]
  change cyclesMap f n ≫ ((K.sc n).map U).homologyπ ≫ compareHomology U (K.sc n) ≫ _ = _
  rw [compareHomology_π_assoc, ← U.map_comp]
  change cyclesMap f n ≫ compareCycles U (K.sc n) ≫ U.map (K.homologyπ n ≫ (singleObjHomologySelfIso (.up ℤ) n X).hom) = _
  unfold K
  rw [homologyπ_singleObjHomologySelfIso_hom]
  simp only [singleObjCyclesSelfIso_hom, U.map_comp]
  erw [compareCycles_i_assoc U (K.sc n)]
  change cyclesMap f n ≫ ((U.mapHomologicalComplex (.up ℤ)).obj K).iCycles n ≫ _ = _
  rw [cyclesMap_i_assoc]
  simp [f, L, singleMapHomologicalComplex_inv_app_self, Category.assoc, ← U.map_comp]

variable [EnoughInjectives B]
omit [EnoughInjectives B] in
lemma singleLocal (n : ℤ) (X : B) :
    (singlePlusHomologyIso (B := B) n).hom.app X =
      (localizedHomology B n).hom.app (plusStalkObj B n X) ≫
        (singleObjHomologySelfIso (.up ℤ) n X).hom := by
  simp [singlePlusHomologyIso, DerivedCategory.singleFunctorCompHomologyFunctorIso,
    localizedHomology, plusStalkObj, DerivedCategory.Plus.QCompιIso, ObjectProperty.liftCompιIso]
  erw [(DerivedCategory.homologyFunctor B n).map_id, Category.id_comp]
  exact (Category.id_comp _).symm

lemma columnClass (n : ℤ) : derivedTruncationEdge U n = edge U n := by
  have h := derivedColumn_comparison U U n (𝟙 U) (edge U n)
  rw [whiskerLeft_id', Category.comp_id] at h
  apply h
  intro X
  let K := plusStalkObj B n X
  let L := plusStalkObj C n (U.obj X)
  let f := (mapPlusStalkIso U n X).inv
  let H := DerivedCategory.Plus.homologyFunctor C n
  let e := (rightDerivedStalkHomologyIso U n).app X
  have hu : e.inv = (singlePlusHomologyIso (B := C) n).inv.app (U.obj X) ≫
      H.map (stalkDerivedApp U n X) := stalkDerivedApp_homology_normalization U n X
  apply (cancel_epi e.inv).mp
  erw [NatTrans.id_app, Category.comp_id, e.inv_hom_id, hu]
  apply (cancel_epi ((singlePlusHomologyIso (B := C) n).hom.app (U.obj X))).mp
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Category.comp_id]
  rw [singleLocal, singleLocal]
  have hn : H.map (DerivedCategory.Plus.Q.map f) ≫
      (localizedHomology C n).hom.app (U.mapCochainComplexPlus.obj K) =
      (localizedHomology C n).hom.app L ≫ homologyMap f.hom n :=
    (localizedHomology C n).hom.naturality f
  have he := edge_on_model_homology U n K
  rw [← Iso.app_inv, Iso.inv_comp_eq] at he
  change H.map (DerivedCategory.Plus.Q.map f ≫ U.rightDerivedFunctorPlusUnit.app K) ≫
    (edge U n).app (DerivedCategory.Plus.Q.obj K) ≫ U.map (_ ≫ _) = _
  rw [H.map_comp, U.map_comp, Category.assoc, ← Category.assoc ((edge U n).app _),
    ← Category.assoc (H.map (U.rightDerivedFunctorPlusUnit.app K))]
  erw [he, Category.assoc ((localizedHomology C n).hom.app _), reassoc_of% hn, Category.comp_id]
  exact congrArg ((localizedHomology C n).hom.app L ≫ ·) (singleClass U n X)

end
open private compositionUnit_app from MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.GroupHochschildSerre
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
  (P : A ⥤ B) (G : B ⥤ C) [P.Additive] [G.Additive] [PreservesFiniteLimits G]
  {M : A} (I : Model M)

lemma modelComp :
    (comparisonValue P G).app ((DerivedCategory.Plus.singleFunctor A 0).obj M) ≫
      G.rightDerivedFunctorPlus.map (derivedModelIso P I).hom =
    (derivedModelIso (P ⋙ G) I).hom ≫ G.rightDerivedFunctorPlusUnit.app (P.mapCochainComplexPlus.obj I.complex) := by
  let a := (Specs.SchemeFoundations.DerivedSchemeSections.stalkLocalization A).hom.app M ≫ DerivedCategory.Plus.Q.map I.augmentation
  let u := P.rightDerivedFunctorPlusUnit.app I.complex
  let v := (P ⋙ G).rightDerivedFunctorPlusUnit.app I.complex
  have hn := (comparisonValue P G).naturality a
  simp only [Functor.comp_map] at hn
  unfold derivedModelIso
  haveI := AdvancedHomologicalAlgebra.CechToCohomology.intUnit_isIso P I.complex I.injective
  haveI := AdvancedHomologicalAlgebra.CechToCohomology.intUnit_isIso (P ⋙ G) I.complex I.injective
  change _ ≫ G.rightDerivedFunctorPlus.map (P.rightDerivedFunctorPlus.map a ≫ inv u) =
    ((P ⋙ G).rightDerivedFunctorPlus.map a ≫ inv v) ≫ _
  rw [Functor.map_comp, ← Category.assoc, ← hn, Category.assoc, Category.assoc]
  congr 1
  apply (cancel_epi v).mp
  erw [IsIso.hom_inv_id_assoc, ← Category.assoc, compositionUnit_app, Category.assoc,
    ← Functor.map_comp, IsIso.hom_inv_id, G.rightDerivedFunctorPlus.map_id, Category.comp_id]

lemma compositeClass (q : ℕ) :
    let H := DerivedCategory.Plus.homologyFunctor C (q : ℤ)
    let S := (DerivedCategory.Plus.singleFunctor A 0).obj M
    (natRightDerivedIso (P ⋙ G) q).inv.app M ≫
      H.map ((comparisonValue P G).app S) ≫
      (derivedTruncationEdge G q).app (P.rightDerivedFunctorPlus.obj S) ≫
      G.map ((natRightDerivedIso P q).hom.app M) ≫ G.map (modelIso P I q).hom =
    (modelIso (P ⋙ G) I q).hom ≫ (termwiseHomology G q).app (P.mapCochainComplexPlus.obj I.complex).obj := by
  intro H S
  rw [columnClass, ← G.map_comp, modelIso_hom_eq, Iso.hom_inv_id_app_assoc,
    modelIso_hom_eq, G.map_comp]
  let K := P.mapCochainComplexPlus.obj I.complex
  let m := (derivedModelIso P I).hom
  have hn := (edge G (q : ℤ)).naturality m
  simp only [Functor.comp_map] at hn
  have he := edge_on_model_homology G (q : ℤ) K
  rw [← Iso.app_inv, Iso.inv_comp_eq] at he
  simp only [Category.assoc]
  erw [← reassoc_of% hn, ← H.map_comp_assoc, modelComp, H.map_comp, Category.assoc (H.map (derivedModelIso (P ⋙ G) I).hom), he]
  rfl
end
end GeoVolumeTwo.Leray
end

/- Relate the integer-indexed derived model to ordinary injective resolutions. -/
section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f natRightDerivedIso natRightDerivedIso_computation)
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution extendResolutionMap)
open SchemeFoundations.FlatAffineCochainBaseChange (extendResolutionMap_naturality)
open private mapExtendIsoCompose mapExtendIsoNatTrans from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
open private classAt classAt_comp classAt_exact classAt_natTrans classAt_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.Leray
section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  (P : A ⥤ B) (G : B ⥤ C) [P.Additive] [G.Additive]
local notation "ι₀" => ComplexShape.embeddingUpNat

def reindexH (K : CochainComplex A ℕ) (n : ℕ) :
    ((P.mapHomologicalComplex (.up ℤ)).obj (K.extend ι₀)).homology (n : ℤ) ≅
    ((P.mapHomologicalComplex (.up ℕ)).obj K).homology n :=
  homologyMapIso (mapExtendIso P K ι₀) _ ≪≫
    ((P.mapHomologicalComplex (.up ℕ)).obj K).extendHomologyIso ι₀ rfl

lemma modelReindex [EnoughInjectives A] {M : A} (I : InjectiveResolution M) (n : ℕ) :
    (modelIso P (modelOfInjectiveResolution I) n).hom ≫ (reindexH P I.cocomplex n).hom =
      (I.isoRightDerivedObj P n).hom := by
  apply (cancel_epi ((natRightDerivedIso P n).hom.app M)).mp
  rw [natRightDerivedIso_computation]
  unfold Specs.SchemeFoundations.HigherImageBaseChangeMap.modelIso
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, assoc, Iso.hom_inv_id_app_assoc]
  rfl

lemma extendClass [PreservesFiniteLimits P] (K : CochainComplex A ℕ) (n : ℕ) :
    (reindexH P K n).hom ≫ classAt P K n =
      classAt P (K.extend ι₀) (n : ℤ) ≫
        P.map (K.extendHomologyIso ι₀ (j := n) rfl).hom := by
  let D := (P.mapHomologicalComplex (.up ℕ)).obj K
  let L := K.extend ι₀
  let V := (P.mapHomologicalComplex (.up ℤ)).obj L
  let f := (mapExtendIso P K ι₀).hom
  have hc : cyclesMap f (n : ℤ) ≫ (D.extendCyclesIso ι₀ (j := n) rfl).hom ≫
      compareCycles P (K.sc n) =
      compareCycles P (L.sc (n : ℤ)) ≫ P.map (K.extendCyclesIso ι₀ (j := n) rfl).hom := by
    apply (cancel_mono (P.map (K.iCycles n))).mp
    rw [assoc, assoc, assoc (compareCycles P _)]
    have hi : compareCycles P (K.sc n) ≫ P.map (K.iCycles n) = D.iCycles n := compareCycles_i P _
    have hj : compareCycles P (L.sc (n : ℤ)) ≫ P.map (L.iCycles (n : ℤ)) = V.iCycles (n : ℤ) := compareCycles_i P _
    rw [hi, ← P.map_comp, extendCyclesIso_hom_iCycles K, P.map_comp,
      extendCyclesIso_hom_iCycles ]
    erw [cyclesMap_i_assoc f, mapExtendIso_hom_f P K]
    erw [reassoc_of% hj]
  have hp : D.homologyπ n ≫ compareHomology P (K.sc n) =
      compareCycles P (K.sc n) ≫ P.map (K.homologyπ n) := compareHomology_π P (K.sc n)
  have hq : V.homologyπ (n : ℤ) ≫ compareHomology P (L.sc (n : ℤ)) =
      compareCycles P (L.sc (n : ℤ)) ≫ P.map (L.homologyπ (n : ℤ)) := compareHomology_π P (L.sc (n : ℤ))
  apply (cancel_epi (V.homologyπ (n : ℤ))).mp
  change V.homologyπ _ ≫ (homologyMap f _ ≫ (D.extendHomologyIso ι₀ (j := n) rfl).hom) ≫
    compareHomology P (K.sc n) = _ ≫ compareHomology P (L.sc (n : ℤ)) ≫ _
  rw [assoc (homologyMap f _)]
  erw [homologyπ_naturality_assoc, homologyπ_extendHomologyIso_hom_assoc,
    hp, reassoc_of% hq, reassoc_of% hc,
    ← P.map_comp, ← P.map_comp, homologyπ_extendHomologyIso_hom]

lemma reindexClass [PreservesFiniteLimits G] (K : CochainComplex A ℕ) (n : ℕ) :
    (reindexH (P ⋙ G) K n).hom ≫ classAt G ((P.mapHomologicalComplex (.up ℕ)).obj K) n =
      classAt G ((P.mapHomologicalComplex (.up ℤ)).obj (K.extend ι₀)) (n : ℤ) ≫
        G.map (reindexH P K n).hom := by
  simp only [reindexH, Iso.trans_hom, homologyMapIso_hom, ← mapExtendIsoCompose P G,
    homologyMap_comp, assoc, G.map_comp]
  erw [← reassoc_of% (classAt_naturality G (mapExtendIso P K ι₀).hom (n : ℤ))]
  rw [← assoc (homologyMap (mapExtendIso G _ _).hom _)]
  exact congrArg (_ ≫ ·) (extendClass G ((P.mapHomologicalComplex (.up ℕ)).obj K) n)

lemma reindexLift [EnoughInjectives A] {D : Type*} [Category* D] [Abelian D]
    (Q : D ⥤ C) [Q.Additive] (N : D ⥤ A) [N.Additive] (F : A ⥤ C) [F.Additive]
    (t : N ⋙ F ⟶ Q) {K : CochainComplex A ℕ} {J : CochainComplex D ℕ}
    (l : K ⟶ (N.mapHomologicalComplex (.up ℕ)).obj J) (n : ℕ) :
    homologyMap (((F.mapHomologicalComplex (.up ℤ)).map (extendResolutionMap N l)) ≫
      (t.mapHomologicalComplex (.up ℤ)).app (J.extend ι₀)) (n : ℤ) ≫ (reindexH Q J n).hom =
    (reindexH F K n).hom ≫ homologyMap ((F.mapHomologicalComplex (.up ℕ)).map l ≫
      (t.mapHomologicalComplex (.up ℕ)).app J) n := by
  simp only [reindexH, Iso.trans_hom, homologyMapIso_hom, assoc]
  rw [← homologyMap_comp_assoc, extendResolutionMap_naturality, homologyMap_comp, assoc,
    extendHomologyIso_hom_naturality]
end
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedPostcompose homotopyHomologyComparison)
section
variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A]
  (F : A ⥤ B) (T : B ⥤ C) [F.Additive] [T.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T]
lemma postNat {M : A} (I : InjectiveResolution M) (n : ℕ) :
    (rightDerivedPostcompose F T n).hom.app M ≫ T.map (I.isoRightDerivedObj F n).hom =
      (I.isoRightDerivedObj (F ⋙ T) n).hom ≫ classAt T ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) n := by
  let c := ComplexShape.up ℕ
  let J := (F.mapHomologicalComplex c).obj I.cocomplex
  let H := HomotopyCategory.homologyFunctor C c n
  let Q := HomotopyCategory.quotient B c
  let e := (mapHomotopyCategoryCompIso (Iso.refl (F ⋙ T)) c).symm
  let a := isoWhiskerRight e H ≪≫ associator _ _ _ ≪≫
    isoWhiskerLeft (F.mapHomotopyCategory c) (homotopyHomologyComparison T n)
  have ha := a.hom.naturality I.iso.hom
  simp only [Functor.comp_map] at ha
  have hJ : a.hom.app ((HomotopyCategory.quotient A c).obj I.cocomplex) ≫
      T.map ((HomotopyCategory.homologyFunctorFactors B c n).hom.app J) =
      (HomotopyCategory.homologyFunctorFactors C c n).hom.app ((T.mapHomologicalComplex c).obj J) ≫
      ((J.sc n).mapHomologyIso T).hom := by
    simp only [a, Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom, whiskerRight_app,
      associator_hom_app, isoWhiskerLeft_hom, whiskerLeft_app, id_comp]
    have hid : e.hom.app ((HomotopyCategory.quotient A c).obj I.cocomplex) = 𝟙 _ := rfl
    erw [hid, H.map_id, id_comp]
    change (homotopyHomologyComparison T n).hom.app (Q.obj J) ≫ _ = _
    dsimp [homotopyHomologyComparison, Quotient.natIsoLift, Quotient.natTransLift,
      Q, HomotopyCategory.quotient, Quotient.functor]
    have ht : (T.mapHomotopyCategoryFactors c).inv.app J =
        𝟙 ((T.mapHomotopyCategory c).obj ((HomotopyCategory.quotient B c).obj J)) := rfl
    erw [ht, (HomotopyCategory.homologyFunctor C c n).map_id]
    simp only [id_comp, comp_id, assoc]
    erw [id_comp, ← T.map_comp, Iso.inv_hom_id_app, T.map_id, comp_id]
  rw [classAt_exact]
  simp only [InjectiveResolution.isoRightDerivedObj, InjectiveResolution.isoRightDerivedToHomotopyCategoryObj,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, assoc]
  have hf : (F.mapHomotopyCategoryFactors c).hom.app I.cocomplex = 𝟙 _ := rfl
  have hg : ((F ⋙ T).mapHomotopyCategoryFactors c).hom.app I.cocomplex = 𝟙 _ := rfl
  have he : (rightDerivedPostcompose F T n).hom.app M = a.hom.app ((injectiveResolutions A).obj M) := by
    simp only [rightDerivedPostcompose, Iso.symm_hom, Iso.trans_hom, NatTrans.comp_app, associator_hom_app, associator_inv_app, isoWhiskerLeft_hom, whiskerLeft_app, id_comp, comp_id]
    erw [id_comp]
    simp only [a, Iso.trans_hom, NatTrans.comp_app, associator_hom_app, isoWhiskerLeft_hom, whiskerLeft_app, id_comp]
    rfl
  erw [hf, hg, (HomotopyCategory.homologyFunctor B c n).map_id, H.map_id, T.map_id, id_comp, id_comp, he, ← reassoc_of% ha, hJ]
  rfl
end
end GeoVolumeTwo.Leray
end

/- Compute both canonical maps on the same lift of resolutions. -/
section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f natRightDerivedIso natRightDerivedIso_computation)
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution extendResolutionMap)
open SchemeFoundations.FlatAffineCochainBaseChange (extendResolutionMap_naturality)
open private mapExtendIsoCompose mapExtendIsoNatTrans from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
open private classAt classAt_comp classAt_exact classAt_natTrans classAt_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.Leray
open AlgebraicGeometry
open SchemeFoundations.HigherImageBaseChangeMap
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (flatUnitModelOfResolutionMap)
open SchemeFoundations.DerivedSchemeSections (sections inverseImageScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedPostcompose rightDerivedIso)
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
open AdvancedHomologicalAlgebra.GrothendieckEdges
open Specs.AdvancedHomologicalAlgebra.RightDerivedComposition
open private columnEdgeFactor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AcyclicPushforwardCohomology
section
variable {X Y S T : Scheme.{u}} {a : Y ⟶ X} {f : X ⟶ S} {b : Y ⟶ T} {g : T ⟶ S}
  (w : a ≫ f = b ≫ g) [Flat a] {M : X.Modules} (I : InjectiveResolution M)
  (J : InjectiveResolution ((Scheme.Modules.pullback a).obj M))
  (k : I.cocomplex ⟶ ((Scheme.Modules.pushforward a).mapHomologicalComplex (.up ℕ)).obj J.cocomplex)
  (hk : I.ι.f 0 ≫ k.f 0 = (Scheme.Modules.pullbackPushforwardAdjunction a).unit.app M ≫
      (Scheme.Modules.pushforward a).map (J.ι.f 0))

include hk in
lemma flatLift (n : ℕ) :
    let P := Scheme.Modules.pushforward f
    let B := Scheme.Modules.pushforward b
    let G := Scheme.Modules.pushforward g
    let v := (P.mapHomologicalComplex (.up ℕ)).map k ≫
      ((pushforwardSquare w).hom.mapHomologicalComplex (.up ℕ)).app J.cocomplex
    unadjointed w n M ≫ G.map (J.isoRightDerivedObj B n).hom =
      (I.isoRightDerivedObj P n).hom ≫ homologyMap v n ≫
        classAt G ((B.mapHomologicalComplex (.up ℕ)).obj J.cocomplex) n := by
  intro P B G v
  let D := modelOfInjectiveResolution I
  let E := modelOfInjectiveResolution J
  let U := flatUnitModelOfResolutionMap a I J k hk
  let Q : CochainComplex.Plus S.Modules ⥤ DerivedCategory.Plus S.Modules := DerivedCategory.Plus.Q
  let H := DerivedCategory.Plus.homologyFunctor S.Modules (n : ℤ)
  let e := localizedHomology S.Modules (n : ℤ)
  let K := P.mapCochainComplexPlus.obj D.complex
  let K' := G.mapCochainComplexPlus.obj (B.mapCochainComplexPlus.obj E.complex)
  let l := P.mapCochainComplexPlus.map U.lift
  let c := (pushforwardSquare w).hom.mapCochainComplexPlus.app E.complex
  haveI := pushforwardOfUnitModelResolution a f U
  let K₀ := P.mapCochainComplexPlus.obj ((Scheme.Modules.pushforward a).mapCochainComplexPlus.obj E.complex)
  have hr : Q.map (P.mapCochainComplexPlus.map U.resolution) = 𝟙 (Q.obj K₀) := by
    change Q.map (P.mapCochainComplexPlus.map (𝟙 _)) = 𝟙 _
    rw [P.mapCochainComplexPlus.map_id, Q.map_id]
  have hi : inv (Q.map (P.mapCochainComplexPlus.map U.resolution)) = 𝟙 (Q.obj K₀) := by
    apply IsIso.inv_eq_of_hom_inv_id
    erw [hr, id_comp]
  have hw := unadjointed_on_roof w n U
  change unadjointed w n M ≫ G.map (modelIso B E n).hom = _ ≫ e.inv.app K ≫
    H.map (Q.map l ≫ inv (Q.map (P.mapCochainComplexPlus.map U.resolution)) ≫ Q.map c) ≫
    e.hom.app K' ≫ _ at hw
  erw [hi, id_comp, ← Q.map_comp] at hw
  have hn : H.map (Q.map (l ≫ c)) ≫ e.hom.app K' =
      e.hom.app K ≫ homologyMap (l ≫ c).hom (n : ℤ) := e.hom.naturality (l ≫ c)
  rw [reassoc_of% hn, Iso.inv_hom_id_app_assoc] at hw
  rw [← modelReindex B J, ← modelReindex P I, G.map_comp, ← assoc]
  erw [hw]
  simp only [assoc]
  erw [← reindexClass B G J.cocomplex n, ← assoc (homologyMap _ _),
    reindexLift (B ⋙ G) (Scheme.Modules.pushforward a) P (pushforwardSquare w).hom k n]
  exact congrArg (_ ≫ ·) (assoc _ _ _)
end

lemma columnNat {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (L : Package (Scheme.Modules.pushforward f) (sections U)) (E : ObjectEdges _ _ L)
    {M : X.Modules} (I : InjectiveResolution M) (n : ℕ) :
    let P := Scheme.Modules.pushforward f
    let G := sections U
    let T := inverseImageScalars f U
    (columnEdgeValue f U L E n).app M ≫ G.map (I.isoRightDerivedObj P n).hom =
      T.map (I.isoRightDerivedObj (sections (f ⁻¹ᵁ U)) n).hom ≫
        ((((sections (f ⁻¹ᵁ U)).mapHomologicalComplex (.up ℕ)).obj I.cocomplex).sc n |>.mapHomologyIso T).inv ≫ classAt G ((P.mapHomologicalComplex (.up ℕ)).obj I.cocomplex) n := by
  intro P G T
  let F := sections (f ⁻¹ᵁ U)
  let D := modelOfInjectiveResolution I
  let H := DerivedCategory.Plus.homologyFunctor (ModuleCat.{u} Γ(Y,U)) (n : ℤ)
  let S := (DerivedCategory.Plus.singleFunctor X.Modules 0).obj M
  let R := rightDerivedPostcompose F T n
  have h : (columnEdgeValue f U L E n).app M =
      R.inv.app M ≫ (natRightDerivedIso (P ⋙ G) n).inv.app M ≫
        H.map ((comparisonValue P G).app S) ≫
        (derivedTruncationEdge G n).app (P.rightDerivedFunctorPlus.obj S) ≫
        G.map ((natRightDerivedIso P n).hom.app M) := by
    rw [columnEdgeFactor]
    simp only [iteratedAbutmentIso, targetCohomologyIso, Iso.trans_inv, NatTrans.comp_app,
      isoWhiskerLeft_inv, isoWhiskerRight_inv, whiskerLeft_app, whiskerRight_app, Iso.symm_inv,
      asIso_hom, assoc, sectionsPushforwardIso, rightDerivedIso, Iso.refl_inv, NatTrans.rightDerived_id,
      NatTrans.id_app, id_comp]
    erw [NatTrans.rightDerived_id, NatTrans.id_app, id_comp]
  rw [h, ← modelReindex P I, G.map_comp]
  simp only [assoc]
  have hc := compositeClass P G D n
  dsimp only at hc
  erw [reassoc_of% hc, ← reindexClass P G I.cocomplex n, ← assoc (modelIso (P ⋙ G) D n).hom,
    modelReindex]
  have ht := postNat F T I n
  rw [classAt_exact] at ht
  let e := (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).sc n).mapHomologyIso T
  have ht' : T.map (I.isoRightDerivedObj F n).hom ≫ e.inv =
      R.inv.app M ≫ (I.isoRightDerivedObj (P ⋙ G) n).hom := by
    apply (cancel_epi (R.hom.app M)).mp
    erw [Iso.hom_inv_id_app_assoc, ← assoc, ht, assoc, e.hom_inv_id, comp_id]
    rfl
  erw [reassoc_of% ht']
end GeoVolumeTwo.Leray
end

/- Move the class maps across the square of section functors. -/
section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f natRightDerivedIso natRightDerivedIso_computation)
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution extendResolutionMap)
open SchemeFoundations.FlatAffineCochainBaseChange (extendResolutionMap_naturality)
open private mapExtendIsoCompose mapExtendIsoNatTrans from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
open private classAt classAt_comp classAt_exact classAt_natTrans classAt_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.Leray
section
variable {C D E F : Type*}
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  [Category* E] [Abelian E] [Category* F] [Abelian F]
  (G : C ⥤ D) (A : D ⥤ F) (B : C ⥤ E) (R : E ⥤ F)
  [G.Additive] [A.Additive] [B.Additive] [R.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteLimits A] [PreservesFiniteLimits B]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]
local notation "c₀" => ComplexShape.up ℕ
lemma squareClasses (b : G ⋙ A ≅ B ⋙ R) (K : CochainComplex C ℕ) (L : CochainComplex D ℕ) (i : ℕ)
    {M : CochainComplex F ℕ} {N : CochainComplex E ℕ}
    (x : M ⟶ (A.mapHomologicalComplex c₀).obj L) (v : L ⟶ (G.mapHomologicalComplex c₀).obj K)
    (e : M ⟶ (R.mapHomologicalComplex c₀).obj N)
    (y : N ⟶ (B.mapHomologicalComplex c₀).obj K)
    (hc : x ≫ (A.mapHomologicalComplex c₀).map v ≫ (b.hom.mapHomologicalComplex c₀).app K =
      e ≫ (R.mapHomologicalComplex c₀).map y)
    {U : D} {V : C} (s : U ≅ L.homology i) (t : V ≅ K.homology i)
    (d : U ⟶ G.obj V) (hd : d ≫ G.map t.hom = s.hom ≫ homologyMap v i ≫ classAt G K i) :
    (homologyMap x i ≫ classAt A L i ≫ A.map s.inv) ≫ A.map d ≫ b.hom.app V =
      homologyMap e i ≫ ((N.sc i).mapHomologyIso R).hom ≫
        R.map (homologyMap y i ≫ classAt B K i ≫ B.map t.inv) := by
  have hn := b.hom.naturality t.inv
  simp only [Functor.comp_map] at hn
  have hd' : s.inv ≫ d = homologyMap v i ≫ classAt G K i ≫ G.map t.inv := by
    rw [← cancel_mono (G.map t.hom), assoc, hd, Iso.inv_hom_id_assoc, assoc, assoc,
      ← G.map_comp, t.inv_hom_id, G.map_id, comp_id]
  simp only [assoc]
  rw [← A.map_comp_assoc, hd', A.map_comp, A.map_comp, assoc, assoc, hn,
    ← reassoc_of% (classAt_naturality A v i), ← reassoc_of% (classAt_comp G A K i),
    ← reassoc_of% (classAt_natTrans b.hom K i), ← homologyMap_comp_assoc,
    ← homologyMap_comp_assoc, assoc x, hc, homologyMap_comp, assoc, classAt_comp B R, assoc,
    reassoc_of% (classAt_naturality R y i), classAt_exact R, R.map_comp, R.map_comp]

lemma scalarClasses (T : C ⥤ E) [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (U : C ⥤ F) [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (a : U ≅ T ⋙ R) (K : CochainComplex C ℕ) (n : ℕ) :
    classAt U K n ≫ a.hom.app (K.homology n) ≫ R.map ((K.sc n).mapHomologyIso T).inv =
      homologyMap ((a.hom.mapHomologicalComplex c₀).app K) n ≫
        classAt R ((T.mapHomologicalComplex c₀).obj K) n := by
  rw [← reassoc_of% (classAt_natTrans a.hom K n), classAt_comp T R, classAt_exact T,
    assoc, ← R.map_comp, Iso.hom_inv_id, R.map_id, comp_id]
end

open AlgebraicGeometry
open SchemeFoundations.DerivedSchemeSections (sections inverseImageScalars baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedPostcompose rightDerivedIso)
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.PointwiseAffineUnitRoof
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor groundRingHom)
section
variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
def coord : baseScalars p ⊤ ≅ inverseImageScalars p ⊤ ⋙ affineScalars A :=
  ModuleCat.restrictScalarsComp' (Scheme.ΓSpecIso A).inv.hom p.appTop.hom
    ((Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top).hom (by
      rw [← CommRingCat.hom_comp, show p.appLE ⊤ ⊤ le_top = p.appTop from (p.app_eq_appLE (U := ⊤)).symm])

lemma coordEq (M : X.Modules) :
    (eqToIso (sectionsFunctor_eq p)).hom.app M ≫
      (coord p).hom.app ((sections (⊤ : X.Opens)).obj M) =
      (structuralSectionsIso p).hom.app M := by
  let a := (Scheme.ΓSpecIso A).inv.hom
  let b := p.appTop.hom
  let F := sections (⊤ : X.Opens)
  have h (r : A →+* Γ(X, ⊤)) (hr : r = b.comp a)
      (he : sectionsFunctor (Over.mk p) = F ⋙ ModuleCat.restrictScalars.{u} r) :
      (eqToIso he).hom.app M ≫ (ModuleCat.restrictScalarsComp' a b r hr).hom.app (F.obj M) =
        (structuralSectionsIso p).hom.app M := by
    subst r
    have h' : sectionsFunctor (Over.mk p) = F ⋙ ModuleCat.restrictScalars.{u} (b.comp a) := rfl
    change 𝟙 _ ≫ (ModuleCat.restrictScalarsComp' a b (b.comp a) rfl).hom.app (F.obj M) = _
    erw [id_comp]
    rfl
  exact h _ (by dsimp only [a,b]; rw [← CommRingCat.hom_comp, show p.appLE ⊤ ⊤ le_top = p.appTop from (p.app_eq_appLE (U := ⊤)).symm]) (sectionsFunctor_eq p)
end
end GeoVolumeTwo.Leray
end

/- Express the Leray column in affine coordinates. -/
section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f natRightDerivedIso natRightDerivedIso_computation)
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution extendResolutionMap)
open SchemeFoundations.FlatAffineCochainBaseChange (extendResolutionMap_naturality)
open private mapExtendIsoCompose mapExtendIsoNatTrans from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
open private classAt classAt_comp classAt_exact classAt_natTrans classAt_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.Leray
open AlgebraicGeometry
open SchemeFoundations.DerivedSchemeSections (sections inverseImageScalars baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedPostcompose rightDerivedIso)
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.PointwiseAffineUnitRoof
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor groundRingHom)
section
variable {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A)
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
open AdvancedHomologicalAlgebra.GrothendieckEdges
local notation "Ch" => ComplexShape.up ℕ
local instance sectionsAdd : (sectionsFunctor (k := A) (Over.mk p)).Additive := by
  rw [sectionsFunctor_eq p]
  infer_instance
local instance coordAdd : (inverseImageScalars p ⊤ ⋙ affineScalars A).Additive := by
  unfold inverseImageScalars affineScalars
  infer_instance
def edgeA (L : Package (Scheme.Modules.pushforward p) (sections ⊤)) (E : ObjectEdges _ _ L)
    (M : X.Modules) (n : ℕ) :=
  (sectionCohomologyIso p n).hom.app M ≫
    (coord p).hom.app _ ≫ (affineScalars A).map ((columnEdgeValue p ⊤ L E n).app M)
lemma edgeResolution (L : Package (Scheme.Modules.pushforward p) (sections ⊤)) (E : ObjectEdges _ _ L)
    {M : X.Modules} (I : InjectiveResolution M) (n : ℕ) :
    letI : (sectionsFunctor (k := A) (Over.mk p)).Additive := sectionsAdd p
    let P := Scheme.Modules.pushforward p
    let V := spectrumSections A
    edgeA p L E M n = (I.isoRightDerivedObj (sectionsFunctor (Over.mk p)) n).hom ≫
      homologyMap (((structuralSectionsIso p).hom.mapHomologicalComplex Ch).app I.cocomplex) n ≫
      classAt V ((P.mapHomologicalComplex Ch).obj I.cocomplex) n ≫ V.map (I.isoRightDerivedObj P n).inv := by
  intro P V
  letI : (sectionsFunctor (k := A) (Over.mk p)).Additive := sectionsAdd p
  letI : (inverseImageScalars p ⊤ ⋙ affineScalars A).Additive := coordAdd p
  let F := sections (⊤ : X.Opens)
  let G := sections (⊤ : (Spec A).Opens)
  let T := inverseImageScalars p ⊤
  let U := baseScalars p ⊤
  let R := affineScalars A
  let D := (F.mapHomologicalComplex Ch).obj I.cocomplex
  let K := (P.mapHomologicalComplex Ch).obj I.cocomplex
  let z := (I.isoRightDerivedObj P n)
  let s := I.isoRightDerivedObj F n
  let a := (eqToIso (sectionsFunctor_eq p)).hom
  let c := (coord p).hom
  have he : (a.mapHomologicalComplex Ch).app I.cocomplex ≫
      (c.mapHomologicalComplex Ch).app D =
      ((structuralSectionsIso p).hom.mapHomologicalComplex Ch).app I.cocomplex := by
    apply HomologicalComplex.hom_ext
    intro i
    exact coordEq p _
  have hc := columnNat p ⊤ L E I n
  have hn : c.app _ ≫ R.map (T.map s.hom) = U.map s.hom ≫ c.app _ := (c.naturality s.hom).symm
  have hs : (sectionCohomologyIso p n).hom.app M ≫ U.map s.hom =
      (I.isoRightDerivedObj (sectionsFunctor (Over.mk p)) n).hom ≫
        homologyMap ((a.mapHomologicalComplex Ch).app I.cocomplex) n ≫ classAt U D n := by
    change ((a.rightDerived n).app M ≫ (rightDerivedPostcompose F U n).hom.app M) ≫ U.map s.hom = _
    rw [assoc, postNat, InjectiveResolution.rightDerived_app_eq a I, assoc, assoc, Iso.inv_hom_id_assoc]
    rfl
  apply (cancel_mono (V.map z.hom)).mp
  unfold edgeA
  simp only [assoc]
  erw [← V.map_comp, z.inv_hom_id, V.map_id, comp_id]
  change _ ≫ c.app _ ≫ R.map ((columnEdgeValue p ⊤ L E n).app M) ≫ R.map (G.map z.hom) = _
  erw [← R.map_comp, hc, R.map_comp, R.map_comp, reassoc_of% hn, reassoc_of% hs,
    reassoc_of% (scalarClasses R T U (coord p) D n), ← homologyMap_comp_assoc, he]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (classAt_comp G R K n).symm)
end
end GeoVolumeTwo.Leray
end

/- Compare the two routes on classes before specializing to a localization. -/
section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits CategoryTheory.Functor HomologicalComplex
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open AdvancedHomologicalAlgebra.CechToCohomology (mapExtendIso mapExtendIso_hom_f natRightDerivedIso natRightDerivedIso_computation)
open Specs.SchemeFoundations.FlatAffineCochainBaseChange (modelOfInjectiveResolution extendResolutionMap)
open SchemeFoundations.FlatAffineCochainBaseChange (extendResolutionMap_naturality)
open private mapExtendIsoCompose mapExtendIsoNatTrans from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineCochainBaseChange
open private classAt classAt_comp classAt_exact classAt_natTrans classAt_naturality from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatAffineComparisonNormalization
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
namespace GeoVolumeTwo.Leray
open AlgebraicGeometry
open SchemeFoundations.DerivedSchemeSections (sections inverseImageScalars baseScalars)
open Specs.SchemeFoundations.DerivedSchemeSections (rightDerivedPostcompose rightDerivedIso)
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.PointwiseAffineUnitRoof
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor groundRingHom)
open Specs.SchemeFoundations.AcyclicPushforwardCohomology
open AdvancedHomologicalAlgebra.GrothendieckSpectralSequence
open AdvancedHomologicalAlgebra.GrothendieckEdges
local notation "Ch" => ComplexShape.up ℕ
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open private structuralSections_square from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PointwiseAffineUnitRoof
section
variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
  {X : LinearAlgebraicGroups.Specs.OrderedCechComparison.SchemeOverRing A} {Y : LinearAlgebraicGroups.Specs.OrderedCechComparison.SchemeOverRing B}
  (a : Y.left ⟶ X.left) [Flat a] (w : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))

lemma edgeFlat (F : X.left.Modules) (n : ℕ)
    (m : (LinearAlgebraicGroups.Specs.OrderedCechComparison.cohomology X n).obj F ⟶ (ModuleCat.restrictScalars.{u} φ).obj
      ((LinearAlgebraicGroups.Specs.OrderedCechComparison.cohomology Y n).obj ((Scheme.Modules.pullback a).obj F)))
    (hm : IsCohomologyMap φ a w ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app F) n m)
    (L : Package (Scheme.Modules.pushforward X.hom) (sections ⊤)) (E : ObjectEdges _ _ L)
    (L' : Package (Scheme.Modules.pushforward Y.hom) (sections ⊤)) (E' : ObjectEdges _ _ L') :
    edgeA X.hom L E F n ≫ (spectrumSections (CommRingCat.of A)).map (unadjointed w n F) ≫
      (spectrumPushforwardSectionsValue (CommRingCat.ofHom φ)).hom.app _ =
    m ≫ (ModuleCat.restrictScalars.{u} φ).map (edgeA Y.hom L' E' ((Scheme.Modules.pullback a).obj F) n) := by
  let I := injectiveResolution F
  let J := injectiveResolution ((Scheme.Modules.pullback a).obj F)
  obtain ⟨k,hk⟩ := (hm I J).1
  let P := Scheme.Modules.pushforward X.hom
  let Q := Scheme.Modules.pushforward Y.hom
  let G := Scheme.Modules.pushforward (Spec.map (CommRingCat.ofHom φ))
  let S := spectrumSections (CommRingCat.of A)
  let T := spectrumSections (CommRingCat.of B)
  let R := ModuleCat.restrictScalars.{u} φ
  let b : G ⋙ S ≅ T ⋙ R := spectrumPushforwardSectionsValue (CommRingCat.ofHom φ)
  let K := (Q.mapHomologicalComplex Ch).obj J.cocomplex
  let D := (P.mapHomologicalComplex Ch).obj I.cocomplex
  letI : S.Additive := by unfold S spectrumSections; infer_instance
  letI : T.Additive := by unfold T spectrumSections; infer_instance
  letI : PreservesFiniteLimits S := by unfold S spectrumSections; infer_instance
  letI : PreservesFiniteLimits T := by unfold T spectrumSections; infer_instance
  letI : (P ⋙ S).Additive := by unfold P S spectrumSections; infer_instance
  letI : (Q ⋙ T).Additive := by unfold Q T spectrumSections; infer_instance
  letI : (G ⋙ S).Additive := by unfold G S spectrumSections; infer_instance
  letI : (T ⋙ R).Additive := by unfold T R spectrumSections; infer_instance
  let x := ((structuralSectionsIso X.hom).hom.mapHomologicalComplex Ch).app I.cocomplex
  let y := ((structuralSectionsIso Y.hom).hom.mapHomologicalComplex Ch).app J.cocomplex
  let v := (P.mapHomologicalComplex Ch).map k ≫
    ((pushforwardSquare w).hom.mapHomologicalComplex Ch).app J.cocomplex
  let e := sectionsComplexPullback φ a w k
  have hc : x ≫ (S.mapHomologicalComplex Ch).map v ≫ (b.hom.mapHomologicalComplex Ch).app K =
      e ≫ (R.mapHomologicalComplex Ch).map y := by
    apply HomologicalComplex.hom_ext
    intro i
    let d := (pushforwardSquare w).hom.app (J.cocomplex.X i)
    let z := (pushforwardSectionsIso φ a w).hom.app (J.cocomplex.X i)
    let u := (structuralSectionsIso X.hom).hom
    let t := (structuralSectionsIso Y.hom).hom
    change u.app (I.cocomplex.X i) ≫ S.map (P.map (k.f i) ≫ d) ≫ b.hom.app (Q.obj (J.cocomplex.X i)) =
      ((sectionsFunctor X).map (k.f i) ≫ z) ≫ R.map (t.app (J.cocomplex.X i))
    have hu : (sectionsFunctor X).map (k.f i) ≫ u.app _ = u.app _ ≫ S.map (P.map (k.f i)) := u.naturality (k.f i)
    rw [S.map_comp, assoc, ← reassoc_of% hu, assoc]
    exact congrArg ((sectionsFunctor X).map (k.f i) ≫ ·) (structuralSections_square (CommRingCat.ofHom φ) w (J.cocomplex.X i))
  have hs := squareClasses G S T R b K D n x v e y hc (I.isoRightDerivedObj P n)
    (J.isoRightDerivedObj Q n) (unadjointed w n F) (flatLift w I J k hk n)
  rw [edgeResolution X.hom L E I n, edgeResolution Y.hom L' E' J n, (hm I J).2 k hk]
  let j := J.isoRightDerivedObj (sectionsFunctor Y) n
  let r := restrictCohomologyIso φ (((sectionsFunctor Y).mapHomologicalComplex Ch).obj J.cocomplex) n
  change (_ ≫ _) ≫ S.map _ ≫ _ =
    (_ ≫ homologyMap e n ≫ r.inv ≫ R.map j.inv) ≫ R.map (j.hom ≫ _)
  rw [assoc]
  erw [hs]
  simp only [assoc]
  erw [← R.map_comp j.inv, j.inv_hom_id_assoc]
  rfl
end

set_option maxRecDepth 6000 in
theorem localizationSquare : Specs.GeoVolumeTwo.Leray.localizationSquare.{u} := by
  intro A B _ _ _ S _ X _ _ F hF φ Y G w
  have hφ : φ.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat B S)
  obtain ⟨e, he⟩ := localization.1 φ hφ X F hF 1
  refine ⟨e, he, ?_⟩
  intro L E L' E' x
  letI : Flat (fibreProjection φ X) :=
    MorphismProperty.of_isPullback
      (Specs.SchemeFoundations.FlatAffineComparisonNormalization.affineSquare φ X).flip
      (Flat.SpecMap_iff.mpr hφ)
  have h := edgeFlat φ (X := X) (Y := Y) (fibreProjection φ X) w F 1 _ he L E L' E'
  exact ConcreteCategory.congr_hom h x
end GeoVolumeTwo.Leray
end
