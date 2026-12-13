import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaLineTwists
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaFlatCharts

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open Specs.GeoVolumeTwo.EtaTorsorParam
open GeoVolumeTwo.EtaTorsor
universe u
noncomputable section
namespace GeoVolumeTwo.EtaFlatLift
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
section Geometry
open Specs.SchemeFoundations.RepresentableProjectivePoints (HasChartCoordinates IsPulledBack)
open SchemeFoundations.RelativeProjectiveSpace (standardCharts)
open SchemeFoundations.RepresentableProjectivePoints (universalTuple)
open private chartCoordinates_pullback tuple_iso_of_chartCoordinates from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

lemma geometry_exists (C : Charts (.of R)) (A : Type u) [CommRing A] [Algebra R A] :
    Nonempty (Geometry C A) := by
  obtain ⟨D⟩ := standardCharts (Spec (.of A)) 1
  obtain ⟨q,hq,hd⟩ := universalTuple _ _ D
  obtain ⟨_,p,_,_,_,_,hp,hc⟩ := SchemeFoundations.RelativeProjectiveSpace.baseChange
    (test R A).hom 1 C D
  refine ⟨⟨p,hp,q,⟨D,hq,hd⟩,?_⟩⟩
  intro i
  obtain ⟨hi,he⟩ := hd i
  obtain ⟨hi',he'⟩ := hc i
  change _ = D.opens i at hi
  refine ⟨hi.trans hi',fun k => ?_⟩
  refine (he k).trans ?_
  dsimp only
  congr 1
  suffices ∀ U : (P (.of A)).left.Opens, ∀ hi : U = D.opens i,
      (𝟙 (P (.of A)).left :).appLE (D.opens i) U hi.le (D.coord i k) =
        p.appLE (C.opens i) U (hi.trans hi').le (C.coord i k) from this _ hi
  intro U hu
  subst U
  exact (ConcreteCategory.congr_hom ((𝟙 (P (.of A)).left :).app_eq_appLE (U := D.opens i)).symm (D.coord i k)).trans (he' k).symm

variable (G : Geometry C A) (H : Geometry C B) (q : A →ₐ[R] B)

def lineMap : (P (.of B)).left ⟶ (P (.of A)).left :=
  G.pb.lift H.p ((P (.of B)).hom ≫ (along q).left)
    (by rw [Category.assoc,Over.w,H.pb.w])

lemma lineMap_pb : IsPullback (lineMap G H q) (P (.of B)).hom (P (.of A)).hom (along q).left := by
  apply IsPullback.of_right _ (by simp [lineMap]) G.pb
  rw [show lineMap G H q ≫ G.p = H.p from G.pb.lift_fst ..,Over.w]
  exact H.pb

lemma lineMap_tuple : IsPulledBack (lineMap G H q) G.q H.q := by
  let U : Over (Spec (.of R)) := Over.mk ((P (.of A)).hom ≫ (test R A).hom)
  let V : Over (Spec (.of R)) := Over.mk ((P (.of B)).hom ≫ (test R B).hom)
  let g : V ⟶ U := Over.homMk (lineMap G H q) (by
    change _ ≫ (P (.of A)).hom ≫ (test R A).hom = _
    rw [← Category.assoc,(lineMap_pb G H q).w,Category.assoc,Over.w]; rfl)
  have eq : g ≫ (Over.homMk G.p G.pb.w : U ⟶ P (.of R)) =
      (Over.homMk H.p H.pb.w : V ⟶ P (.of R)) :=
    Over.OverMorphism.ext (G.pb.lift_fst ..)
  have he := chartCoordinates_pullback (T := U) (T' := V) (C := C) G.q _ G.charts g
  rw [eq] at he
  exact tuple_iso_of_chartCoordinates he H.charts

def project (G : Geometry C A) (Z : Over (P (.of R)).left) :
    total Z (test R A) ⟶ (P (.of A)).left :=
  G.pb.lift (pullback.fst _ _ ≫ Z.hom) (pullback.snd _ _) (by rw [Category.assoc,pullback.condition])

lemma project_pb : IsPullback (pullback.fst (Z.hom ≫ (P (.of R)).hom) (test R A).hom)
    (project G Z) Z.hom G.p := by
  apply IsPullback.of_bot _ (by simp [project]) G.pb
  rw [show project G Z ≫ (P (.of A)).hom = pullback.snd _ _ from G.pb.lift_snd ..]
  exact .of_hasPullback _ _

lemma project_change : IsPullback (changeTotal Z (along q)) (project H Z)
    (project G Z) (lineMap G H q) := by
  apply IsPullback.of_bot _ _ (lineMap_pb G H q)
  · rw [show project G Z ≫ (P (.of A)).hom = pullback.snd _ _ from G.pb.lift_snd ..,
      show project H Z ≫ (P (.of B)).hom = pullback.snd _ _ from H.pb.lift_snd ..]
    apply IsPullback.of_right _ (by simp [changeTotal])
      (IsPullback.of_hasPullback (Z.hom ≫ (P (.of R)).hom) (test R A).hom)
    rw [Over.w]
    simp only [changeTotal,pullback.lift_fst]
    exact .of_hasPullback _ _
  · apply G.pb.hom_ext <;> simp [project,changeTotal,lineMap]

lemma toLine_change (W : (total Z (test R A)).Etale) (V : (total Z (test R B)).Etale)
    (g : V.left ⟶ W.left) (h : IsPullback g V.hom W.hom (changeTotal Z (along q))) :
    IsPullback g (toLine H V) (toLine G W) (lineMap G H q) :=
  h.paste_vert (project_change G H q)

lemma toLine_properties [IsFinite Z.hom] [Flat Z.hom] [LocallyOfFinitePresentation Z.hom]
    (W : (total Z (test R A)).Etale) [IsFinite W.hom] :
    IsFinite (toLine G W) ∧ Flat (toLine G W) ∧ LocallyOfFinitePresentation (toLine G W) := by
  have h := project_pb (Z := Z) G
  have : IsFinite (project G Z) := MorphismProperty.of_isPullback (P := @IsFinite) h inferInstance
  have : Flat (project G Z) := MorphismProperty.of_isPullback (P := @Flat) h inferInstance
  have : LocallyOfFinitePresentation (project G Z) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) h inferInstance
  have := W.prop
  change IsFinite (W.hom ≫ project G Z) ∧ Flat (W.hom ≫ project G Z) ∧
    LocallyOfFinitePresentation (W.hom ≫ project G Z)
  exact ⟨inferInstance,inferInstance,inferInstance⟩
end Geometry
end GeoVolumeTwo.EtaFlatLift
namespace GeoVolumeTwo.EtaFlatLift
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open private shrink from MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.QCoh
open private unit_isQuasicoherent from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SectionDenominators

theorem finitePush {Y X : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Flat f]
    [LocallyOfFinitePresentation f] :
    IsFiniteLocallyFree ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)) := by
  intro x
  obtain ⟨U,hU,hx,_⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  have hV := hU.preimage f
  let := (f.app U).hom.toAlgebra
  have hf : Module.Finite Γ(X,U) Γ(Y,f ⁻¹ᵁ U) := f.finite_app U hU
  have ht := f.flat_appLE hU hV le_rfl
  have hp := f.finitePresentation_appLE hU hV le_rfl
  rw [Scheme.Hom.appLE_eq_app] at ht hp
  have : Module.Flat Γ(X,U) Γ(Y,f ⁻¹ᵁ U) := ht
  have : Algebra.FinitePresentation Γ(X,U) Γ(Y,f ⁻¹ᵁ U) := hp
  have := Module.FinitePresentation.of_finite_of_finitePresentation Γ(X,U) Γ(Y,f ⁻¹ᵁ U)
  have hj : Module.Projective Γ(X,U) Γ(Y,f ⁻¹ᵁ U) := Module.Flat.projective_of_finitePresentation
  let M := (ModuleCat.restrictScalars (f.app U).hom).obj
    ((Specs.SchemeFoundations.AffineModuleOperations.sectionsOn Y (f ⁻¹ᵁ U)).obj
      (SheafOfModules.unit Y.ringCatSheaf))
  let Q : (SheafOfModules.isQuasicoherent Y.ringCatSheaf).FullSubcategory :=
    ⟨SheafOfModules.unit Y.ringCatSheaf,unit_isQuasicoherent Y⟩
  let e := (SchemeFoundations.AffineModuleOperations.affine_chart_formulas f hU).2.choose.app Q
  let F := (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf)
  let b : F.restrict hU.fromSpec ≅ tilde M := e
  obtain ⟨z,hz⟩ := (show x ∈ Set.range hU.fromSpec by rw [hU.range_fromSpec]; exact hx)
  obtain ⟨V,hv,n,⟨i⟩⟩ := (QCoh.finiteFree Γ(X,U) M).mpr ⟨hf,hj⟩ z
  let W := hU.fromSpec ''ᵁ V
  refine ⟨W,⟨z,hv,hz⟩,n,shrink (E := F) (i := V.ι ≫ hU.fromSpec) ?_
    ⟨(Scheme.Modules.restrictFunctorComp V.ι hU.fromSpec).app F ≪≫
      (Scheme.Modules.restrictFunctor V.ι).mapIso b ≪≫ i⟩⟩
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨⟨w,hw⟩,rfl⟩
end GeoVolumeTwo.EtaFlatLift
namespace GeoVolumeTwo.EtaFlatLift
set_option backward.isDefEq.respectTransparency false
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A : Type u} [CommRing A] [Algebra R A] [IsFinite Z.hom] [Flat Z.hom]
    [LocallyOfFinitePresentation Z.hom] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) [IsFinite W.hom]

lemma finitePushed : IsFiniteLocallyFree (pushed G W) := by
  obtain ⟨_,_,_⟩ := toLine_properties G W
  exact finitePush (toLine G W)

lemma finiteTwisted (e : ℤ) : IsFiniteLocallyFree (twisted G W e) :=
  EtaLineTwists.tensorLine (finitePushed G W)
    (SchemeFoundations.LineBundles.powerIsLineBundle _ _ G.q.line.property (-e))

end GeoVolumeTwo.EtaFlatLift
namespace GeoVolumeTwo.EtaFlatLift.Chart
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
open scoped TensorProduct
open Opposite MonoidalCategory
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.LineBundles (tensorUnitRight tensorIso tensorRestrictIso tensorMap_section)
open private CommModules extendPresheaf sheafifyAdj extendPresheaf_fac sectionMap_top
  tensorSection_smul sectionOnOpen_tensor from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private Frame Frame.power Frame.sec Frame.isFrame Frame.mk from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
variable {X : Scheme.{u}} {M N : X.Modules} {U : X.Opens}

lemma right (M : X.Modules) (s : Γ(M,U)) :
    (tensorUnitRight M).hom.app U (tensorSection M (unit X) U s (1 : Γ(X,U))) = s := by
  let : MonoidalCategory (CommModules X) :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.presheaf)
  let a : tensorPresheaf M (unit X) ⟶ M.val :=
    (ρ_ (show CommModules X from M.val)).hom
  have h : (tensorUnitRight M).hom = extendPresheaf a :=
    (Adjunction.homEquiv_counit (sheafifyAdj X) (tensorPresheaf M (unit X)) M a).symm
  rw [h]
  exact (congr($(extendPresheaf_fac a).app (op U) (s ⊗ₜ[Γ(X,U)] (1 : Γ(X,U))))).trans
    (one_smul Γ(X,U) s)

lemma onOpenBij (M : X.Modules) (U : X.Opens) :
    Function.Bijective (sectionOnOpen (M := M) (U := U)) := by
  let i : U.ι ''ᵁ (⊤ : U.toScheme.Opens) ⟶ U := homOfLE (by simp)
  have : IsIso i := by
    have h : U.ι ''ᵁ (⊤ : U.toScheme.Opens) = U := by simp
    exact ⟨eqToHom h.symm, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact (ConcreteCategory.bijective_of_isIso (M.restrictAppIso U.ι ⊤).inv).comp
    (ConcreteCategory.bijective_of_isIso (M.presheaf.map i.op))

lemma tensorBij (M : X.Modules) (t : Γ(N,U)) (ht : IsIso (sectionMap t)) :
    Function.Bijective (fun s : Γ(M,U) => tensorSection M N U s t) := by
  let A := M.restrict U.ι
  let E := (tensorUnitRight A).symm ≪≫ tensorIso (Iso.refl A) (asIso (sectionMap t)) ≪≫
    (tensorRestrictIso U.ι M N).symm
  have hf : (sectionOnOpen (M := tensor M N) (U := U)) ∘
      (fun s : Γ(M,U) => tensorSection M N U s t) =
      (E.hom.app ⊤) ∘ sectionOnOpen (M := M) (U := U) := by
    funext s
    change _ = (tensorRestrictIso U.ι M N).inv.app ⊤
      ((SchemeFoundations.LineBundles.tensorMap (𝟙 A) (sectionMap t)).app ⊤
        ((tensorUnitRight A).inv.app ⊤ (sectionOnOpen s)))
    have he : (tensorUnitRight A).inv.app ⊤ (sectionOnOpen s) =
        tensorSection A (unit U.toScheme) ⊤ (sectionOnOpen s) (1 : Γ(U.toScheme,⊤)) := by
      apply (ConcreteCategory.bijective_of_isIso ((tensorUnitRight A).hom.app ⊤)).injective
      rw [right]
      exact congr($( (tensorUnitRight A).inv_hom_id ).app ⊤ (sectionOnOpen s))
    rw [he,tensorMap_section,sectionMap_top]
    exact (sectionOnOpen_tensor s t).symm
  apply (Function.Bijective.of_comp_iff' (onOpenBij (tensor M N) U) _).mp
  rw [hf]
  exact (ConcreteCategory.bijective_of_isIso (E.hom.app ⊤)).comp (onOpenBij M U)

def byFrame (M : X.Modules) (t : Γ(N,U)) (h : IsIso (sectionMap t)) :
    Γ(M,U) ≃ₗ[Γ(X,U)] Γ(tensor M N,U) :=
  LinearEquiv.ofBijective
    { toFun := fun s => tensorSection M N U s t
      map_add' := by intros; simp only [tensorSection, TensorProduct.add_tmul, map_add]
      map_smul' := by
        intro r s
        simpa using tensorSection_smul U r (1 : Γ(X,U)) s t } (tensorBij M t h)

open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple)
def coord (q : Tuple X 1) (i : Fin 2) : Frame q.line.val (nonvanishing (q.sectionAt i)) :=
  Frame.mk _ (SchemeFoundations.LineBundles.nonvanishingTrivializes _ _ _ (q.sectionAt i) le_top)

def untwist (M : X.Modules) (q : Tuple X 1) (i : Fin 2) (e : ℤ) :
    Γ(tensor M (intPower q.line.val (-e)),nonvanishing (q.sectionAt i)) ≃ₗ[Γ(X,nonvanishing (q.sectionAt i))]
      Γ(M,nonvanishing (q.sectionAt i)) :=
  (byFrame M (Frame.sec (Frame.power (coord q i) (-e))) (Frame.isFrame (Frame.power (coord q i) (-e)))).symm
end GeoVolumeTwo.EtaFlatLift.Chart

namespace GeoVolumeTwo.EtaFlatLift.Chart
open SchemeFoundations.LineBundleSpecs (nonvanishing restrictSection)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
    {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
    (W : (total Z (test R A)).Etale) {D : Probe C} (t : D.overBase ⟶ test R A)

abbrev fst : localSpace W t ⟶ W.left := pullback.fst _ _

lemma inside : ⊤ ≤ fst W t ⁻¹ᵁ (toLine G W ⁻¹ᵁ nonvanishing (G.q.sectionAt D.i)) := by
  obtain ⟨h,_⟩ := G.charts D.i
  change _ = G.p ⁻¹ᵁ C.opens D.i at h
  have he : fst W t ≫ toLine G W ≫ G.p =
      pullback.snd W.hom (onProbe Z t) ≫ pullback.snd Z.hom D.p ≫ D.p := by
    change pullback.fst _ _ ≫ (W.hom ≫ project G Z) ≫ G.p = _
    rw [Category.assoc,← (project_pb G (Z := Z)).w,← Category.assoc,pullback.condition,
      Category.assoc,← Category.assoc (onProbe Z t),show onProbe Z t ≫ pullback.fst _ _ =
        pullback.fst _ _ by simp [onProbe],pullback.condition]
  rw [h,← Scheme.Hom.comp_preimage,← Scheme.Hom.comp_preimage,Category.assoc,he]
  intro x _
  exact D.inside (show _ ∈ (⊤ : D.V.Opens) from trivial)

def read (e : ℤ) : Γ(twisted G W e,⊤) →+ sections W t where
  toFun x := (fst W t).appLE _ ⊤ (inside G W t)
    (untwist (pushed G W) G.q D.i e (restrictSection (homOfLE le_top) x))
  map_zero' := by
    simp only [restrictSection,map_zero]
  map_add' := by
    intros
    simp only [restrictSection,map_add]

end GeoVolumeTwo.EtaFlatLift.Chart

namespace GeoVolumeTwo.EtaFlatLift.Chart
open SchemeFoundations.LineBundles (tensorSection restrictSection tensor intPower)
open SchemeFoundations.LineBundleSpecs (nonvanishing)
open Specs.SchemeFoundations.RepresentableProjectivePoints (Tuple)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open private Frame Frame.power Frame.sec Frame.isFrame Frame.power_change Frame.restrict Frame.restrict_power from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private tensorSection_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def localValue (M : X.Modules) (q : Tuple X 1) (i : Fin 2) (e : ℤ)
    (x : Γ(tensor M (intPower q.line.val (-e)),⊤)) :=
  untwist M q i e (restrictModule le_top x)

lemma restrict_value (q : Tuple X 1) (i : Fin 2) (e : ℤ)
    (x : Γ(tensor M (intPower q.line.val (-e)),⊤)) (h : U ≤ nonvanishing (q.sectionAt i)) :
    tensorSection M _ U (restrictModule h (localValue M q i e x))
        (Frame.sec (Frame.power (Frame.restrict (coord q i) h) (-e))) =
      restrictModule le_top x := by
  have he : tensorSection M _ _ (localValue M q i e x)
      (Frame.sec (Frame.power (coord q i) (-e))) = restrictModule le_top x :=
    (untwist M q i e).symm_apply_apply _
  rw [← Frame.restrict_power]
  unfold restrictModule
  change tensorSection M _ _ (restrictSection (homOfLE h) _) (restrictSection (homOfLE h) _) = _
  rw [← SchemeFoundations.LineBundles.restrictSection_tensorSection, he]
  unfold restrictModule restrictSection SchemeFoundations.LineBundleSpecs.restrictSection
  rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
  rfl

lemma change_frame (q : Tuple X 1) (i j : Fin 2) (e : ℤ)
    (x : Γ(tensor M (intPower q.line.val (-e)),⊤))
    (hi : U ≤ nonvanishing (q.sectionAt i)) (hj : U ≤ nonvanishing (q.sectionAt j))
    (u : Γ(X,U)ˣ) (hu : restrictModule (show U ≤ ⊤ from le_top) (q.sectionAt i) =
      (u : Γ(X,U)) • restrictModule (show U ≤ ⊤ from le_top) (q.sectionAt j)) :
    restrictModule hi (localValue M q i e x) =
      (↑(u ^ e) : Γ(X,U)) • restrictModule hj (localValue M q j e x) := by
  let a := Frame.restrict (coord q i) hi
  let b := Frame.restrict (coord q j) hj
  have res (k : Fin 2) (hk : U ≤ nonvanishing (q.sectionAt k)) :
      Frame.sec (Frame.restrict (coord q k) hk) = restrictModule le_top (q.sectionAt k) (V := U) := by
    change restrictModule hk (restrictModule le_top (q.sectionAt k)) = _
    unfold restrictModule
    rw [← ConcreteCategory.comp_apply,← CategoryTheory.Functor.map_comp]
    rfl
  have hab : Frame.sec a = (u : Γ(X,U)) • Frame.sec b := by rw [res,res,hu]
  apply (tensorBij M _ (Frame.isFrame (Frame.power a (-e)))).injective
  change tensorSection M _ _ (restrictModule hi (localValue M q i e x)) _ =
    tensorSection M _ _ _ (Frame.sec (Frame.power a (-e)))
  rw [restrict_value,Frame.power_change b a u hab,tensorSection_smul, zpow_neg,
    ← Units.val_mul,mul_inv_cancel,Units.val_one,one_smul,restrict_value]
end GeoVolumeTwo.EtaFlatLift.Chart

namespace GeoVolumeTwo.EtaFlatLift.Chart
open Specs.GeoVolumeTwo.EtaTorsorParam
open SchemeFoundations.LineBundleSpecs (nonvanishing)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
  (W : (total Z (test R A)).Etale) {D F : Probe C} (t : D.overBase ⟶ test R A)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev chart (i : Fin 2) := nonvanishing (G.q.sectionAt i)
lemma chart_eq (i : Fin 2) : chart G i = G.p ⁻¹ᵁ C.opens i := (G.charts i).choose

open private restrictModule_comp restrictModule_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
lemma ratio (i j : Fin 2) (U : (P (.of A)).left.Opens) (hi : U ≤ chart G i) (hj : U ≤ chart G j) :
    ∃ u : Γ((P (.of A)).left,U)ˣ,
      (u : Γ((P (.of A)).left,U)) = G.p.appLE (C.opens j) U (hj.trans (chart_eq G j).le) (C.coord j i) ∧
      restrictModule (show U ≤ ⊤ from le_top) (G.q.sectionAt i) =
        (u : Γ((P (.of A)).left,U)) • restrictModule (show U ≤ ⊤ from le_top) (G.q.sectionAt j) := by
  have hh : U ≤ G.p ⁻¹ᵁ (C.opens j ⊓ C.opens i) :=
    le_inf (hj.trans (chart_eq G j).le) (hi.trans (chart_eq G i).le)
  have hu := (C.overlapUnit j i).map (G.p.appLE _ U hh).hom
  change IsUnit (G.p.appLE _ U hh ((P (.of R)).left.presheaf.map (homOfLE inf_le_left).op (C.coord j i))) at hu
  rw [← CommRingCat.comp_apply,Scheme.Hom.map_appLE] at hu
  refine ⟨hu.unit,rfl,?_⟩
  have he := (G.charts j).choose_spec i
  change restrictModule (show chart G j ≤ ⊤ from le_top) (G.q.sectionAt i) =
    G.p.appLE (C.opens j) _ (chart_eq G j).le (C.coord j i) •
      restrictModule (show chart G j ≤ ⊤ from le_top) (G.q.sectionAt j) at he
  have hr := congrArg (restrictModule (M := G.q.line.val) hj) he
  rw [restrictModule_smul,restrictModule_comp,restrictModule_comp] at hr
  unfold Specs.SchemeFoundations.ProjTwistingLine.restrictRing at hr
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map] at hr
  exact hr

def point : D.V ⟶ (P (.of A)).left := G.pb.lift D.p t.left (Over.w t).symm
@[reassoc (attr := simp)] lemma point_p : point G t ≫ G.p = D.p := G.pb.lift_fst ..
abbrev snd := pullback.snd W.hom (onProbe Z t) ≫ pullback.snd Z.hom D.p
lemma cartesian : IsPullback (fst W t) (snd W t) (toLine G W) (point G t) := by
  have h : IsPullback (onProbe Z t) (pullback.snd Z.hom D.p) (project G Z) (point G t) := by
    apply IsPullback.of_right _ _ (project_pb (Z := Z) G)
    · simp only [onProbe,pullback.lift_fst,point_p]
      exact .of_hasPullback _ _
    · apply G.pb.hom_ext
      · simp [project,onProbe,pullback.condition]
      · simp [project,onProbe,point]
  exact (IsPullback.of_hasPullback W.hom (onProbe Z t)).paste_vert h

lemma read_eq (e : ℤ) (x : Γ(twisted G W e,⊤)) {U : (P (.of A)).left.Opens}
    (h : U ≤ chart G D.i) (l : ⊤ ≤ point G t ⁻¹ᵁ U) :
    read G W t e x = (fst W t).appLE (toLine G W ⁻¹ᵁ U) ⊤
        (by rw [← Scheme.Hom.comp_preimage,(cartesian G W t).w,Scheme.Hom.comp_preimage]
            exact (show ⊤ ≤ snd W t ⁻¹ᵁ ⊤ from le_rfl).trans ((snd W t).preimage_mono l))
      (restrictModule h (localValue (pushed G W) G.q D.i e x)) := by
  let V := toLine G W ⁻¹ᵁ U
  let a := localValue (pushed G W) G.q D.i e x
  have hv : V ≤ toLine G W ⁻¹ᵁ chart G D.i := (toLine G W).preimage_mono h
  have hl : ⊤ ≤ fst W t ⁻¹ᵁ V := by
    unfold V
    rw [← Scheme.Hom.comp_preimage,(cartesian G W t).w,Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ snd W t ⁻¹ᵁ ⊤ from le_rfl).trans ((snd W t).preimage_mono l)
  exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE (fst W t) hl (homOfLE hv).op) a).symm

lemma pulled_smul {U : (P (.of A)).left.Opens} (l : ⊤ ≤ point G t ⁻¹ᵁ U)
    (k : ⊤ ≤ fst W t ⁻¹ᵁ (toLine G W ⁻¹ᵁ U))
    (c : Γ((P (.of A)).left,U)) (x : Γ(pushed G W,U)) :
    (fst W t).appLE _ ⊤ k (c • x) =
      (snd W t).appTop ((point G t).appLE U ⊤ l c) * (fst W t).appLE _ ⊤ k x := by
  change (fst W t).appLE _ ⊤ k ((toLine G W).app U c * _) = _
  rw [map_mul]
  congr 1
  have h := Scheme.Hom.appLE_comp_appLE (fst W t) (toLine G W) U _ ⊤ le_rfl k
  have h' := Scheme.Hom.appLE_comp_appLE (snd W t) (point G t) U ⊤ ⊤ l le_rfl
  simp only [Scheme.Hom.appLE_eq_app,(cartesian G W t).w] at h h'
  rw [Scheme.Hom.appTop,(snd W t).app_eq_appLE]
  exact ConcreteCategory.congr_hom (h.trans h'.symm) c

lemma inside_point : ⊤ ≤ point G t ⁻¹ᵁ chart G D.i := by
  rw [chart_eq,← Scheme.Hom.comp_preimage,point_p]
  exact D.inside

lemma read_change (e : ℤ) (v : F.overBase ⟶ test R A) (f : F.V ⟶ D.V)
    (h : f ≫ D.p = F.p) (k : f ≫ t.left = v.left) :
    ∃ u : F.ringˣ, (u : F.ring) = F.coord D.i ∧ ∀ x : Γ(twisted G W e,⊤),
      (transition W t v f h k).appTop (read G W t e x) =
        (snd W v).appTop (↑(u ^ e) : F.ring) * read G W v e x := by
  let U := chart G D.i ⊓ chart G F.i
  have hi : ⊤ ≤ point G v ⁻¹ᵁ chart G D.i := by
    rw [chart_eq,← Scheme.Hom.comp_preimage,point_p,← h,Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ f ⁻¹ᵁ ⊤ from le_rfl).trans (f.preimage_mono D.inside)
  have l : ⊤ ≤ point G v ⁻¹ᵁ U := le_inf hi (inside_point G v)
  obtain ⟨u,hu,he⟩ := ratio G D.i F.i U inf_le_left inf_le_right
  let g := (point G v).appLE U ⊤ l
  refine ⟨Units.map g.hom.toMonoidHom u,?_,?_⟩
  · change g (u : Γ((P (.of A)).left,U)) = _
    rw [hu]
    have hm := Scheme.Hom.appLE_comp_appLE (point G v) G.p (C.opens F.i) U ⊤
      (show U ≤ G.p ⁻¹ᵁ C.opens F.i from inf_le_right.trans (chart_eq G F.i).le) l
    simp only [point_p] at hm
    exact ConcreteCategory.congr_hom hm _
  intro x
  have hl : ⊤ ≤ fst W v ⁻¹ᵁ (toLine G W ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage,(cartesian G W v).w,Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ snd W v ⁻¹ᵁ ⊤ from le_rfl).trans ((snd W v).preimage_mono l)
  rw [← map_zpow,read_eq G W v e x (U := U) inf_le_right l]
  have aux := change_frame G.q D.i F.i e (M := pushed G W) x
    (U := U) inf_le_left inf_le_right u he
  refine Eq.trans ?_ ((congrArg ((fst W v).appLE _ ⊤ hl) aux).trans
    (pulled_smul G W v l hl _ _))
  have ht : transition W t v f h k ≫ fst W t = fst W v := by simp [transition,fst]
  have hm := Scheme.Hom.appLE_comp_appLE (transition W t v f h k) (fst W t)
    _ ⊤ ⊤ (inside G W t) le_rfl
  simp only [ht] at hm
  rw [Scheme.Hom.appTop,(transition W t v f h k).app_eq_appLE]
  have hm' := Scheme.Hom.map_appLE (fst W v) hl
    (homOfLE ((toLine G W).preimage_mono (show U ≤ chart G D.i from inf_le_left))).op
  exact ConcreteCategory.congr_hom (hm.trans hm'.symm) (localValue (pushed G W) G.q D.i e x)
end GeoVolumeTwo.EtaFlatLift.Chart

namespace GeoVolumeTwo.EtaFlatLift.Chart
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open SchemeFoundations.LineBundles (tensorSection restrictSection)
open private Frame Frame.power Frame.sec Frame.isFrame Frame.restrict Frame.restrict_power from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves
open private restrictModule_comp from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
variable {R : Type u} [CommRing R] {C : Charts (.of R)} {Z : Over (P (.of R)).left}
  {A : Type u} [CommRing A] [Algebra R A] (G : Geometry C A)
  (W : (total Z (test R A)).Etale)

lemma chart_affine (i : Fin 2) : IsAffineOpen (chart G i) := by
  obtain ⟨D,_,hd⟩ := G.coordinates
  obtain ⟨e,_,_⟩ := D.affineCoordinates i
  rw [show chart G i = D.opens i from (hd i).choose]
  exact IsAffine.of_isIso (D.affineIso i ≪≫ e).hom

variable {i : Fin 2} {U V : (P (.of A)).left.Opens} (a : IsAffineOpen U) (h : U ≤ chart G i)
def probe : Probe C where
  V := U.toScheme
  affine := a
  p := U.ι ≫ G.p
  i := i
  inside := by
    rw [Scheme.Hom.comp_preimage]
    exact (show ⊤ ≤ U.ι ⁻¹ᵁ U by simp).trans (U.ι.preimage_mono (h.trans (chart_eq G i).le))

def param : (probe G a h).overBase ⟶ test R A :=
  Over.homMk (U.ι ≫ (P (.of A)).hom) (by
    change _ = (U.ι ≫ G.p) ≫ (P (.of R)).hom
    rw [Category.assoc,Category.assoc,G.pb.w])

abbrev standardProbe (i : Fin 2) := probe G (chart_affine G i) (le_refl (chart G i))
abbrev standardParam (i : Fin 2) := param G (chart_affine G i) (le_refl (chart G i))

lemma point_param : point G (param G a h) = U.ι := by
  apply G.pb.hom_ext <;> simp [point,param,probe]

lemma param_pb : IsPullback (fst W (param G a h)) (snd W (param G a h)) (toLine G W) U.ι := by
  have H := cartesian G W (param G a h)
  rw [point_param] at H
  exact H

lemma param_inside : ⊤ ≤ fst W (param G a h) ⁻¹ᵁ (toLine G W ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage,(param_pb G W a h).w,Scheme.Hom.comp_preimage]
  simp

lemma open_bij {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] {L : Y.Opens}
    (l : ⊤ ≤ f ⁻¹ᵁ L) (r : f ''ᵁ ⊤ = L) : Function.Bijective (f.appLE L ⊤ l) := by
  subst L
  apply (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).inv) _).mp
  have e : f.appLE _ ⊤ l ≫ (f.appIso ⊤).inv = 𝟙 _ := by
    rw [Scheme.Hom.appLE_appIso_inv]
    exact Y.presheaf.map_id _
  exact (show Function.Bijective (f.appLE _ ⊤ l ≫ (f.appIso ⊤).inv) by
    rw [e]; exact Function.bijective_id)

def pushEval : Γ(pushed G W,U) ≃+ sections W (param G a h) :=
  AddEquiv.ofBijective (fst W (param G a h) |>.appLE _ ⊤ (param_inside G W a h)).hom.toAddMonoidHom
    (by
      have H := (param_pb G W a h).flip
      have : IsOpenImmersion (fst W (param G a h)) :=
        MorphismProperty.of_isPullback H (inferInstance : IsOpenImmersion U.ι)
      apply open_bij _ (param_inside G W a h)
      simpa only [Scheme.Hom.preimage_top,Scheme.Hom.image_top_eq_opensRange,Scheme.Opens.opensRange_ι] using
        IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback H ⊤)

lemma pushEval_smul (c : Γ((P (.of A)).left,U)) (x : Γ(pushed G W,U)) :
    pushEval G W a h (c • x) =
      (snd W (param G a h)).appTop (U.topIso.inv c) * pushEval G W a h x := by
  have l : ⊤ ≤ point G (param G a h) ⁻¹ᵁ U := by rw [point_param]; simp
  have H := pulled_smul G W (param G a h) l (param_inside G W a h) c x
  have E : (point G (param G a h)).appLE U ⊤ l = U.topIso.inv := by
    clear H
    revert l
    rw [point_param]
    intro l
    rw [Scheme.Opens.ι_appLE]
    rfl
  rw [E] at H
  exact H

def localUntwist (e : ℤ) :
    Γ(twisted G W e,U) ≃ₗ[Γ((P (.of A)).left,U)] Γ(pushed G W,U) :=
  (byFrame _ _ (Frame.isFrame (Frame.restrict (Frame.power (coord G.q i) (-e)) h))).symm

def eval (e : ℤ) : Γ(twisted G W e,U) ≃+ sections W (param G a h) :=
  (localUntwist G W h e).toAddEquiv.trans (pushEval G W a h)

abbrev standardEval (i : Fin 2) (e : ℤ) :=
  eval G W (chart_affine G i) (le_refl (chart G i)) e

lemma localUntwist_global (e : ℤ) (x : Γ(twisted G W e,⊤)) :
    localUntwist G W h e (restrictModule le_top x) =
      restrictModule h (localValue (pushed G W) G.q i e x) := by
  have he := restrict_value G.q i e x h
  rw [← Frame.restrict_power] at he
  apply (localUntwist G W h e).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  exact he.symm

lemma pushEval_apply (x : Γ(pushed G W,U)) :
    pushEval G W a h x = (fst W (param G a h)).appLE _ ⊤ (param_inside G W a h) x := rfl

lemma eval_read (e : ℤ) (x : Γ(twisted G W e,⊤)) :
    eval G W a h e (restrictModule le_top x) = read G W (param G a h) e x := by
  have l : ⊤ ≤ point G (param G a h) ⁻¹ᵁ U := by rw [point_param]; simp
  exact (congrArg (pushEval G W a h) (localUntwist_global G W h e x)).trans
    (read_eq G W (param G a h) e x (U := U) h l).symm

lemma eval_smul (e : ℤ) (c : Γ((P (.of A)).left,U)) (x : Γ(twisted G W e,U)) :
    eval G W a h e (c • x) =
      (snd W (param G a h)).appTop (U.topIso.inv c) * eval G W a h e x := by
  change pushEval G W a h (localUntwist G W h e (c • x)) = _
  rw [map_smul,pushEval_smul]
  rfl

variable (b : IsAffineOpen V) (k : V ≤ U)

lemma untwist_res (e : ℤ) (x : Γ(twisted G W e,U)) :
    localUntwist G W (k.trans h) e (restrictModule k x) =
      restrictModule k (localUntwist G W h e x) := by
  let t := Frame.sec (Frame.power (coord G.q i) (-e))
  have he : tensorSection (pushed G W) _ U (localUntwist G W h e x)
      (restrictModule h t) = x := (localUntwist G W h e).symm_apply_apply _
  apply (localUntwist G W (k.trans h) e).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = tensorSection (pushed G W) _ V _ (restrictModule (k.trans h) t)
  rw [← restrictModule_comp k h]
  exact (congrArg (restrictModule k) he.symm).trans
    (SchemeFoundations.LineBundles.restrictSection_tensorSection (homOfLE k) _ _)

lemma probe_inc : (P (.of A)).left.homOfLE k ≫ (probe G a h).p =
    (probe G b (k.trans h)).p := by
  change _ ≫ U.ι ≫ G.p = V.ι ≫ G.p
  simp

lemma param_inc : (P (.of A)).left.homOfLE k ≫ (param G a h).left =
    (param G b (k.trans h)).left := by
  change _ ≫ U.ι ≫ (P (.of A)).hom = V.ι ≫ (P (.of A)).hom
  simp

lemma eval_res (e : ℤ) (x : Γ(twisted G W e,U)) :
    (transition W (param G a h) (param G b (k.trans h)) ((P (.of A)).left.homOfLE k)
      (probe_inc G a h b k) (param_inc G a h b k)).appTop (eval G W a h e x) =
      eval G W b (k.trans h) e (restrictModule k x) := by
  let f := transition W (param G a h) (param G b (k.trans h)) ((P (.of A)).left.homOfLE k)
      (probe_inc G a h b k) (param_inc G a h b k)
  have ht : f ≫ fst W (param G a h) = fst W (param G b (k.trans h)) := by
    simp [f,transition,fst]
  have hm := Scheme.Hom.appLE_comp_appLE f (fst W (param G a h))
    _ ⊤ ⊤ (param_inside G W a h) le_rfl
  simp only [ht] at hm
  have hm' := Scheme.Hom.map_appLE (fst W (param G b (k.trans h)))
    (param_inside G W b (k.trans h)) (homOfLE ((toLine G W).preimage_mono k)).op
  change f.appTop _ = pushEval G W b (k.trans h)
    (localUntwist G W (k.trans h) e (restrictModule k x))
  rw [untwist_res,Scheme.Hom.appTop,f.app_eq_appLE]
  exact ConcreteCategory.congr_hom (hm.trans hm'.symm) (localUntwist G W h e x)

end GeoVolumeTwo.EtaFlatLift.Chart

namespace GeoVolumeTwo.EtaFlatLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem geometry : Specs.GeoVolumeTwo.EtaFlatCharts.geometry.{u} := by
  intro R _ C A _ _
  exact geometry_exists C A

theorem baseChange : Specs.GeoVolumeTwo.EtaFlatCharts.baseChange.{u} := by
  intro R _ C A B _ _ _ _ G H q
  refine ⟨lineMap G H q, lineMap_pb G H q, G.pb.lift_fst .., lineMap_tuple G H q, ?_⟩
  intro Z W V g h
  exact toLine_change G H q W V g h

theorem bundles : Specs.GeoVolumeTwo.EtaFlatCharts.bundles.{u} := by
  intro R _ C Z A _ _ _ _ _ G W _
  exact ⟨finitePushed G W, finiteTwisted G W⟩

theorem evaluations : Specs.GeoVolumeTwo.EtaFlatCharts.evaluations.{u} := by
  intro R _ C Z A _ _ G W e
  refine ⟨{
    affine := Chart.chart_affine G
    square := fun _ t => Chart.cartesian G W t
    read := fun _ t => Chart.read G W t e
    change := fun _ _ t v f h k => Chart.read_change G W t e v f h k
    untwist := fun h => Chart.localUntwist G W h e
    frame := fun h x => (Chart.localUntwist G W h e).symm_apply_apply x
    formula := ?_
    push := fun a h => Chart.pushEval G W a h
    pull := fun a h x => ⟨Chart.param_inside G W a h, Chart.pushEval_apply G W a h x⟩
    scalar := fun a h => Chart.pushEval_smul G W a h
    eval := fun a h => Chart.eval G W a h e
    factor := fun _ _ _ => rfl
    globalValue := fun a h => Chart.eval_read G W a h e
    res := fun {_ _} a h {_} b k => Chart.eval_res G W a h b k e
  }⟩
  intro D t x U h l
  rw [Chart.localUntwist_global]
  exact Chart.read_eq G W t e x h l

end GeoVolumeTwo.EtaFlatLift
