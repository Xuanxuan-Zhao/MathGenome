import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EM_StablePreadditivity
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableModels
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.Localization.Prod
import Mathlib.CategoryTheory.Localization.Predicate
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.Algebra.Category.Grp.AB

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs
open JointGeometry.CWReplacement.Specs
open scoped Topology Topology.Homotopy unitInterval

universe u

namespace JointGeometry.EM
namespace SpectrumProducts
set_option allowUnsafeReducibility true in
attribute [local reducible] ConvenientSpectrum stablePiFunctor stablePiMap stableLocalization
open private continuous_to_kification continuous_from_kification_id compactlyGenerated_kification
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def spaceProd (X Y : BasedSpace.{u}) : BasedSpace.{u} :=
  @based (X × Y) (TopologicalSpace.compactlyGenerated.{u} (X × Y)) (X.point, Y.point)

private theorem continuous_spaceProd_id (X Y : BasedSpace.{u}) :
    Continuous[(spaceProd X Y).space.str, inferInstance] (id : X × Y → X × Y) :=
  @continuous_from_kification_id (X × Y) instTopologicalSpaceProd

theorem spaceProd_isCGWH {X Y : BasedSpace.{u}} (hX : IsCGWH X) (hY : IsCGWH Y) :
    IsCGWH (spaceProd X Y) := by
  refine ⟨@compactlyGenerated_kification (X × Y) instTopologicalSpaceProd, ?_⟩
  intro K f g
  have h₁ := hX.2 K ⟨fun k => (f k).1,
    continuous_fst.comp ((continuous_spaceProd_id X Y).comp f.continuous)⟩
    ⟨fun k => (g k).1, continuous_fst.comp ((continuous_spaceProd_id X Y).comp g.continuous)⟩
  have h₂ := hY.2 K ⟨fun k => (f k).2,
    continuous_snd.comp ((continuous_spaceProd_id X Y).comp f.continuous)⟩
    ⟨fun k => (g k).2, continuous_snd.comp ((continuous_spaceProd_id X Y).comp g.continuous)⟩
  convert h₁.inter h₂ using 1
  ext k
  exact Prod.ext_iff

def spaceFst (X Y : BasedSpace.{u}) : BasedMap (spaceProd X Y) X :=
  ⟨⟨Prod.fst, continuous_fst.comp (continuous_spaceProd_id X Y)⟩, rfl⟩

def spaceSnd (X Y : BasedSpace.{u}) : BasedMap (spaceProd X Y) Y :=
  ⟨⟨Prod.snd, continuous_snd.comp (continuous_spaceProd_id X Y)⟩, rfl⟩

theorem continuous_spaceProd {A : Type*} [TopologicalSpace A]
    [UCompactlyGeneratedSpace.{u} A] {X Y : BasedSpace.{u}}
    {f : A → X} {g : A → Y} (hf : Continuous f) (hg : Continuous g) :
    Continuous[inferInstance, (spaceProd X Y).space.str] (fun a => (f a, g a)) :=
  @continuous_from_uCompactlyGeneratedSpace _ _ _ (spaceProd X Y).space.str _ _ fun _K h =>
    continuous_to_kification ⟨_, (hf.comp h.continuous).prodMk (hg.comp h.continuous)⟩

def spacePair {Z X Y : BasedSpace.{u}} (h : UCompactlyGeneratedSpace.{u} Z)
    (f : BasedMap Z X) (g : BasedMap Z Y) : BasedMap Z (spaceProd X Y) :=
  letI := h
  ⟨⟨fun z => (f z, g z), continuous_spaceProd f.hom.continuous g.hom.continuous⟩,
    Prod.ext f.point_eq g.point_eq⟩

def spectrumProd (E F : ConvenientSpectrum.{u}) : ConvenientSpectrum.{u} :=
  ⟨{ stage := fun n => spaceProd (E.obj.stage n) (F.obj.stage n)
     structureMap := fun n =>
       spacePair (suspension_isCGWH _ (spaceProd_isCGWH (E.property n) (F.property n))).1
         ((E.obj.structureMap n).comp (suspMap (spaceFst _ _)))
         ((F.obj.structureMap n).comp (suspMap (spaceSnd _ _))) },
    fun n => spaceProd_isCGWH (E.property n) (F.property n)⟩

def spectrumFst (E F : ConvenientSpectrum.{u}) : spectrumProd E F ⟶ E :=
  ⟨⟨fun _ => spaceFst _ _, fun _ _ _ => rfl⟩⟩

def spectrumSnd (E F : ConvenientSpectrum.{u}) : spectrumProd E F ⟶ F :=
  ⟨⟨fun _ => spaceSnd _ _, fun _ _ _ => rfl⟩⟩

def spectrumPair {G E F : ConvenientSpectrum.{u}} (f : G ⟶ E) (g : G ⟶ F) :
    G ⟶ spectrumProd E F :=
  ⟨⟨fun n => spacePair (G.property n).1 (f.hom.level n) (g.hom.level n), fun n t x =>
    Prod.ext (f.hom.commute n t x) (g.hom.commute n t x)⟩⟩

def spectrumProdIsProduct (E F : ConvenientSpectrum.{u}) :
    IsLimit (BinaryFan.mk (spectrumFst E F) (spectrumSnd E F)) :=
  BinaryFan.IsLimit.mk _ (fun f g => spectrumPair f g)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m h₁ h₂ => by
      apply ObjectProperty.hom_ext
      apply SpectrumMap.ext
      intro n x
      exact Prod.ext (congrArg (fun k : _ ⟶ E => k.hom.level n x) h₁)
        (congrArg (fun k : _ ⟶ F => k.hom.level n x) h₂))


private def loopPair {X Y : BasedSpace.{u}} {n : ℕ} (f : CubicalLoop n X) (g : CubicalLoop n Y) :
    CubicalLoop n (spaceProd X Y) :=
  ⟨⟨fun z => (f z, g z), continuous_spaceProd f.1.continuous g.1.continuous⟩,
    fun z hz => Prod.ext (GenLoop.boundary f z hz) (GenLoop.boundary g z hz)⟩

private theorem loopPair_homotopic {X Y : BasedSpace.{u}} {n : ℕ}
    {f f' : CubicalLoop n X} {g g' : CubicalLoop n Y}
    (hf : GenLoop.Homotopic f f') (hg : GenLoop.Homotopic g g') :
    GenLoop.Homotopic (loopPair f g) (loopPair f' g') := by
  obtain ⟨h⟩ := hf
  obtain ⟨k⟩ := hg
  exact ⟨⟨⟨⟨fun z => (h z, k z), continuous_spaceProd h.continuous k.continuous⟩,
    fun z => Prod.ext (h.apply_zero z) (k.apply_zero z),
    fun z => Prod.ext (h.apply_one z) (k.apply_one z)⟩,
    fun t z hz => Prod.ext (h.eq_fst t hz) (k.eq_fst t hz)⟩⟩

private theorem loopPair_mapLoop {X Y : BasedSpace.{u}} {n : ℕ}
    (f : CubicalLoop n (spaceProd X Y)) :
    loopPair (mapLoop (spaceFst X Y) f) (mapLoop (spaceSnd X Y) f) = f :=
  GenLoop.ext _ _ fun _ => rfl

private theorem piMap_spaceProd_bijective (X Y : BasedSpace.{u}) (k : ℕ) :
    Function.Bijective (fun p => (piMap (spaceFst X Y) k p, piMap (spaceSnd X Y) k p)) := by
  constructor
  · rintro ⟨f⟩ ⟨g⟩ h
    exact Quotient.sound ((loopPair_mapLoop f).symm ▸ (loopPair_mapLoop g).symm ▸
      loopPair_homotopic (Quotient.exact (congrArg Prod.fst h))
        (Quotient.exact (congrArg Prod.snd h)))
  · rintro ⟨⟨f⟩, ⟨g⟩⟩
    exact ⟨Quotient.mk' (loopPair f g), rfl⟩

private def piStageIsProduct (E F : ConvenientSpectrum.{u}) (j : ℤ) (n : ℕ) :
    IsLimit (BinaryFan.mk
      ((stablePiNatTrans (spectrumFst E F).hom j).app n)
      ((stablePiNatTrans (spectrumSnd E F).hom j).app n)) := by
  let X := E.obj.stage (tailStart j + n)
  let Y := F.obj.stage (tailStart j + n)
  let p := (stablePiNatTrans (spectrumFst E F).hom j).app n
  let q := (stablePiNatTrans (spectrumSnd E F).hom j).app n
  let f := AddMonoidHom.prod p.hom q.hom
  have hf : Function.Bijective f := piMap_spaceProd_bijective X Y (excessDegree j + n)
  let e := AddEquiv.ofBijective f hf
  refine BinaryFan.IsLimit.mk _ (fun a b => AddCommGrpCat.ofHom
    (e.symm.toAddMonoidHom.comp (a.hom.prod b.hom))) ?_ ?_ ?_
  · intro _ s t
    ext x
    exact congrArg Prod.fst (e.apply_symm_apply (s x, t x))
  · intro _ s t
    ext x
    exact congrArg Prod.snd (e.apply_symm_apply (s x, t x))
  · intro _ s t m hs ht
    ext x
    apply e.injective
    exact (Prod.ext (ConcreteCategory.congr_hom hs x)
      (ConcreteCategory.congr_hom ht x)).trans (e.apply_symm_apply (s x, t x)).symm


def stablePiProdIsProduct (E F : ConvenientSpectrum.{u}) (j : ℤ) :
    IsLimit (BinaryFan.mk (stablePiMap (spectrumFst E F).hom j)
      (stablePiMap (spectrumSnd E F).hom j)) := by
  let f := stablePiNatTrans (spectrumFst E F).hom j
  let g := stablePiNatTrans (spectrumSnd E F).hom j
  have h : IsLimit (BinaryFan.mk f g) :=
    evaluationJointlyReflectsLimits _ fun n => by
      exact (isLimitMapConeBinaryFanEquiv ((evaluation _ _).obj n) _ _).symm
        (piStageIsProduct E F j n)
  exact mapIsLimitOfPreservesOfIsLimit colim _ _ h

abbrev spectrumProdFunctor : ConvenientSpectrum.{u} × ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u} where
  obj X := spectrumProd X.1 X.2
  map {X Y} f := spectrumPair (spectrumFst _ _ ≫ f.1) (spectrumSnd _ _ ≫ f.2)
  map_id _ := by
    apply ObjectProperty.hom_ext
    exact SpectrumMap.ext fun _ _ => rfl
  map_comp _ _ := by
    apply ObjectProperty.hom_ext
    exact SpectrumMap.ext fun _ _ => rfl

theorem spectrumProd_stableEquivalence {E F : ConvenientSpectrum.{u} × ConvenientSpectrum.{u}}
    (f : E ⟶ F) (h₁ : convenientStableEquivalence f.1) (h₂ : convenientStableEquivalence f.2) :
    convenientStableEquivalence (spectrumProdFunctor.map f) := by
  intro j
  let e₁ := @asIso _ _ _ _ (stablePiMap f.1.hom j) (h₁ j)
  let e₂ := @asIso _ _ _ _ (stablePiMap f.2.hom j) (h₂ j)
  let a := stablePiProdIsProduct E.1 E.2 j
  let b := stablePiProdIsProduct F.1 F.2 j
  -- Use the maps induced by the two component isomorphisms.
  let k := BinaryFan.IsLimit.lift a
    (stablePiMap (spectrumFst F.1 F.2).hom j ≫ e₁.inv)
    (stablePiMap (spectrumSnd F.1 F.2).hom j ≫ e₂.inv)
  have sq₁ : stablePiMap (spectrumProdFunctor.map f).hom j ≫
      stablePiMap (spectrumFst F.1 F.2).hom j =
      stablePiMap (spectrumFst E.1 E.2).hom j ≫ e₁.hom := by
    change (stablePiFunctor j).map _ ≫ (stablePiFunctor j).map _ =
      (stablePiFunctor j).map _ ≫ (stablePiFunctor j).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have sq₂ : stablePiMap (spectrumProdFunctor.map f).hom j ≫
      stablePiMap (spectrumSnd F.1 F.2).hom j =
      stablePiMap (spectrumSnd E.1 E.2).hom j ≫ e₂.hom := by
    change (stablePiFunctor j).map _ ≫ (stablePiFunctor j).map _ =
      (stablePiFunctor j).map _ ≫ (stablePiFunctor j).map _
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  have k₁ : k ≫ stablePiMap (spectrumFst E.1 E.2).hom j =
      stablePiMap (spectrumFst F.1 F.2).hom j ≫ e₁.inv :=
    BinaryFan.IsLimit.lift_fst a _ _
  have k₂ : k ≫ stablePiMap (spectrumSnd E.1 E.2).hom j =
      stablePiMap (spectrumSnd F.1 F.2).hom j ≫ e₂.inv :=
    BinaryFan.IsLimit.lift_snd a _ _
  refine ⟨⟨k, ?_, ?_⟩⟩
  · apply BinaryFan.IsLimit.hom_ext a
    · exact (Category.assoc _ _ _).trans (by rw [BinaryFan.mk_fst, k₁, ← Category.assoc, sq₁]; simp)
    · exact (Category.assoc _ _ _).trans (by rw [BinaryFan.mk_snd, k₂, ← Category.assoc, sq₂]; simp)
  · apply BinaryFan.IsLimit.hom_ext b
    · exact (Category.assoc _ _ _).trans (by rw [BinaryFan.mk_fst, sq₁, ← Category.assoc, k₁]; simp)
    · exact (Category.assoc _ _ _).trans (by rw [BinaryFan.mk_snd, sq₂, ← Category.assoc, k₂]; simp)


def spectrumProdAdj : Functor.diag ConvenientSpectrum.{u} ⊣ spectrumProdFunctor.{u} :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun _ => spectrumPair (𝟙 _) (𝟙 _)
          naturality := fun _ _ _ => by apply ObjectProperty.hom_ext; exact SpectrumMap.ext fun _ _ => rfl }
      counit :=
        { app := fun X => (spectrumFst X.1 X.2, spectrumSnd X.1 X.2)
          naturality := fun _ _ _ => rfl }
      left_triangle := by ext X <;> rfl
      right_triangle := by
        apply NatTrans.ext
        funext X
        apply ObjectProperty.hom_ext
        exact SpectrumMap.ext fun _ _ => rfl }

set_option allowUnsafeReducibility true in
attribute [local semireducible] ConvenientSpectrum
local instance : convenientStableEquivalence.{u}.ContainsIdentities where
  id_mem E j := (stablePiFunctor j).map_isIso (𝟙 E.obj)

local instance isStableLocalization : stableLocalization.{u}.IsLocalization convenientStableEquivalence.{u} :=
  by unfold stableLocalization; infer_instance

private abbrev productLocalization :=
  stableLocalization.{u}.prod stableLocalization.{u}

local instance isProductLocalization : productLocalization.{u}.IsLocalization
    (convenientStableEquivalence.{u}.prod convenientStableEquivalence.{u}) :=
  Functor.IsLocalization.prod _ _ _ _

private theorem productLocalizationInverts :
    (convenientStableEquivalence.{u}.prod convenientStableEquivalence.{u}).IsInvertedBy
      (spectrumProdFunctor ⋙ stableLocalization) :=
  fun _ _ f h => convenientStableEquivalence.Q_inverts _
    (spectrumProd_stableEquivalence f h.1 h.2)

def stableProdFunctor : stableCategory.{u} × stableCategory.{u} ⥤ stableCategory.{u} :=
  Localization.lift _ productLocalizationInverts productLocalization

def stableProdComparison : productLocalization.{u} ⋙ stableProdFunctor ≅
    spectrumProdFunctor ⋙ stableLocalization :=
  Localization.fac _ productLocalizationInverts productLocalization

local instance prodCommSq : CatCommSq spectrumProdFunctor.{u} productLocalization
    stableLocalization stableProdFunctor where
  iso := stableProdComparison.symm

local instance diagCommSq : CatCommSq (Functor.diag ConvenientSpectrum.{u}) stableLocalization
    productLocalization (Functor.diag stableCategory.{u}) where
  iso := Iso.refl _

def stableProdAdj : Functor.diag stableCategory.{u} ⊣ stableProdFunctor.{u} :=
  @Adjunction.localization _ _ _ _ _ _ _ _ _ _ spectrumProdAdj stableLocalization
    convenientStableEquivalence isStableLocalization productLocalization
    (convenientStableEquivalence.prod convenientStableEquivalence) isProductLocalization _ _ diagCommSq prodCommSq

private theorem stableProdAdj_counit (E F : ConvenientSpectrum.{u}) :
    stableProdAdj.counit.app (stableLocalization.obj E, stableLocalization.obj F) =
      ((stableProdComparison.hom.app (E, F) ≫ stableLocalization.map (spectrumFst E F)),
       (stableProdComparison.hom.app (E, F) ≫ stableLocalization.map (spectrumSnd E F))) := by
  have h := @Adjunction.localization_counit_app _ _ _ _ _ _ _ _ _ _ spectrumProdAdj
    stableLocalization convenientStableEquivalence isStableLocalization
    productLocalization (convenientStableEquivalence.prod convenientStableEquivalence)
    isProductLocalization (Functor.diag stableCategory) stableProdFunctor diagCommSq prodCommSq (E, F)
  refine h.trans ?_
  apply Prod.ext <;> change _ ≫ 𝟙 _ ≫ _ = _ <;> rw [Category.id_comp] <;> rfl

/-- Binary products of convenient spectra still satisfy their universal property
after localization at stable homotopy isomorphisms. -/
def localizedSpectrumProdIsProduct (E F : ConvenientSpectrum.{u}) :
    IsLimit (BinaryFan.mk (stableLocalization.map (spectrumFst E F))
      (stableLocalization.map (spectrumSnd E F))) := by
  let i : stableProdFunctor.obj (stableLocalization.obj E, stableLocalization.obj F) ≅
      stableLocalization.obj (spectrumProd E F) := stableProdComparison.app (E, F)
  let e (X : stableCategory.{u}) := (stableProdAdj.homEquiv X
    (stableLocalization.obj E, stableLocalization.obj F)).symm
  have he {X : stableCategory.{u}} (x : X ⟶ stableLocalization.obj (spectrumProd E F)) :
      e X (x ≫ i.inv) = (x ≫ stableLocalization.map (spectrumFst E F),
        x ≫ stableLocalization.map (spectrumSnd E F)) := by
    dsimp only [e]
    rw [Adjunction.homEquiv_symm_apply]
    change Prod.mkHom (x ≫ i.inv) (x ≫ i.inv) ≫ _ = _
    rw [stableProdAdj_counit E F]
    apply Prod.ext
    · change (x ≫ i.inv) ≫ i.hom ≫ _ = _
      simp
    · change (x ≫ i.inv) ≫ i.hom ≫ _ = _
      simp
  refine BinaryFan.IsLimit.mk _
    (fun {X} a b => (e X).symm (a, b) ≫ i.hom) ?_ ?_ ?_
  · intro X a b
    have h := he ((e X).symm (a, b) ≫ i.hom)
    rw [Category.assoc, i.hom_inv_id, Category.comp_id, Equiv.apply_symm_apply] at h
    exact (congrArg Prod.fst h).symm
  · intro X a b
    have h := he ((e X).symm (a, b) ≫ i.hom)
    rw [Category.assoc, i.hom_inv_id, Category.comp_id, Equiv.apply_symm_apply] at h
    exact (congrArg Prod.snd h).symm
  · intro X a b m h₁ h₂
    apply (cancel_mono i.inv).mp
    apply (e X).injective
    rw [he m, Category.assoc, i.hom_inv_id, Category.comp_id, Equiv.apply_symm_apply]
    exact Prod.ext h₁ h₂


theorem stableHasBinaryProducts : HasBinaryProducts stableCategory.{u} := by
  let : ∀ {X Y : stableCategory.{u}}, HasLimit (pair X Y) := fun {X Y} => by
    obtain ⟨E, rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective X
    obtain ⟨F, rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective Y
    exact ⟨⟨⟨_, localizedSpectrumProdIsProduct E F⟩⟩⟩
  exact hasBinaryProducts_of_hasLimit_pair stableCategory

end SpectrumProducts

namespace StablePreadditivity

open SpectrumProducts
open JointGeometry.StableModels.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs (suspensionFunctor)

set_option maxHeartbeats 600000

private abbrev S := suspensionFunctor.{u}
private abbrev Q := stableLocalization.{u}

section PointSet

set_option allowUnsafeReducibility true in
attribute [local reducible] ConvenientSpectrum

private def firstHalf (t : I) : I :=
  ⟨min 1 (2 * (t : ℝ)), le_min (by norm_num) (by linarith [t.2.1]), min_le_left _ _⟩

private def secondHalf (t : I) : I :=
  ⟨max 0 (2 * (t : ℝ) - 1), le_max_left _ _,
    max_le (by norm_num) (by linarith [t.2.2])⟩

private theorem continuous_firstHalf : Continuous firstHalf :=
  Continuous.subtype_mk (continuous_const.min (continuous_const.mul continuous_subtype_val)) _

private theorem continuous_secondHalf : Continuous secondHalf :=
  Continuous.subtype_mk
    (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const)) _

private theorem firstHalf_zero : firstHalf 0 = 0 := by
  apply Subtype.ext
  norm_num [firstHalf]

private theorem firstHalf_one : firstHalf 1 = 1 := by
  apply Subtype.ext
  norm_num [firstHalf]

private theorem secondHalf_zero : secondHalf 0 = 0 := by
  apply Subtype.ext
  norm_num [secondHalf]

private theorem secondHalf_one : secondHalf 1 = 1 := by
  apply Subtype.ext
  norm_num [secondHalf]

private theorem firstHalf_of_ge {t : I} (h : (1 : ℝ) ≤ 2 * (t : ℝ)) :
    firstHalf t = 1 := Subtype.ext (min_eq_left h)

private theorem secondHalf_of_le {t : I} (h : 2 * (t : ℝ) ≤ 1) :
    secondHalf t = 0 := Subtype.ext (max_eq_left (sub_nonpos.mpr h))

private def pinchCylinder (X : BasedSpace.{u}) :
    C(I × spaceProd X X, suspension X) :=
  ⟨fun p => if 2 * (p.1 : ℝ) ≤ 1 then suspMk X (firstHalf p.1) p.2.1
    else suspMk X (secondHalf p.1) p.2.2, by
    apply continuous_if_le (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      continuous_const
    · apply Continuous.continuousOn
      exact (continuous_suspMk X).comp
        ((continuous_firstHalf.comp continuous_fst).prodMk
          ((spaceFst X X).hom.continuous.comp continuous_snd))
    · apply Continuous.continuousOn
      exact (continuous_suspMk X).comp
        ((continuous_secondHalf.comp continuous_fst).prodMk
          ((spaceSnd X X).hom.continuous.comp continuous_snd))
    · intro p hp
      rw [firstHalf_of_ge hp.ge, secondHalf_of_le hp.le,
        suspMk_eq_point (Or.inr (Or.inl rfl)), suspMk_eq_point (Or.inl rfl)]⟩

/-- The pinch of the common suspension coordinate, followed by the two projections. -/
def spacePinch (X : BasedSpace.{u}) : BasedMap (suspension (spaceProd X X)) (suspension X) :=
  suspDesc (pinchCylinder X) (by
    rintro ⟨t, ⟨x,y⟩⟩ (rfl | rfl | h)
    · change (if 2 * ((0 : I) : ℝ) ≤ 1 then suspMk X (firstHalf 0) x
        else suspMk X (secondHalf 0) y) = _
      simp [firstHalf_zero]
    · change (if 2 * ((1 : I) : ℝ) ≤ 1 then suspMk X (firstHalf 1) x
        else suspMk X (secondHalf 1) y) = _
      simp [secondHalf_one]
    · change (x,y) = (X.point, X.point) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      change (if 2 * (t : ℝ) ≤ 1 then suspMk X (firstHalf t) X.point
        else suspMk X (secondHalf t) X.point) = _
      simp)

@[simp] private theorem spacePinch_mk (X : BasedSpace.{u}) (t : I) (p : spaceProd X X) :
    spacePinch X (suspMk (spaceProd X X) t p) =
      if 2 * (t : ℝ) ≤ 1 then suspMk X (firstHalf t) p.1
      else suspMk X (secondHalf t) p.2 := rfl

def spectrumPinch (E : ConvenientSpectrum.{u}) :
    S.obj (spectrumProd E E) ⟶ S.obj E :=
  ⟨⟨fun n => spacePinch (E.obj.stage n), by
    intro n t z
    induction z using Quot.ind with
    | mk p =>
      rcases p with ⟨s, x, y⟩
      change spacePinch _ (suspMk _ s
        (E.obj.structureMap n (suspMk _ t x), E.obj.structureMap n (suspMk _ t y))) =
        (suspendedSpectrum E.obj).structureMap n
          (suspMk _ t (spacePinch _ (suspMk _ s (x,y))))
      erw [spacePinch_mk, spacePinch_mk]
      split <;> rfl⟩⟩

private theorem spectrumPinch_natural {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :
    S.map (spectrumProdFunctor.map (Prod.mkHom f f)) ≫ spectrumPinch F =
      spectrumPinch E ≫ S.map f := by
  apply ObjectProperty.hom_ext
  apply SpectrumMap.ext
  intro n z
  induction z using Quot.ind with
  | mk p =>
    rcases p with ⟨s,x,y⟩
    change spacePinch _ (suspMk _ s (f.hom.level n x, f.hom.level n y)) =
      suspMap (f.hom.level n) (spacePinch _ (suspMk _ s (x,y)))
    erw [spacePinch_mk, spacePinch_mk]
    split <;> rfl

private def constantMap (X Y : BasedSpace.{u}) : BasedMap X Y :=
  ⟨ContinuousMap.const _ Y.point, rfl⟩

private def zeroSpectrumMap (E F : ConvenientSpectrum.{u}) : E ⟶ F :=
  ⟨⟨fun n => constantMap _ _, fun n t _ => by
    change (F.obj.stage (n+1)).point = F.obj.structureMap n (suspMk _ t (F.obj.stage n).point)
    rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]⟩⟩

private def reparamLevel (X : BasedSpace.{u}) (r : C(I,I))
    (hr : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1) :
    BasedMap (suspension X) (suspension X) :=
  suspDesc ⟨fun p => suspMk X (r p.1) p.2,
    (continuous_suspMk X).comp ((r.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    (by
      rintro ⟨t,x⟩ (ht | ht | hx)
      · exact suspMk_eq_point ((hr t (Or.inl ht)).imp_right Or.inl)
      · exact suspMk_eq_point ((hr t (Or.inr ht)).imp_right Or.inl)
      · exact suspMk_eq_point (Or.inr (Or.inr hx)))

private def reparam (E : ConvenientSpectrum.{u}) (r : C(I,I))
    (hr : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1) :
    S.obj E ⟶ S.obj E :=
  ⟨⟨fun _ => reparamLevel _ r hr,
    fun _ _ z => Quot.inductionOn z fun _ => rfl⟩⟩

private def reparamFamily (X : BasedSpace.{u}) (h : C(I × I,I))
    (hb : ∀ s t : I, t = 0 ∨ t = 1 → h (s,t) = 0 ∨ h (s,t) = 1) :
    C(I × suspension X, suspension X) :=
  liftInterval ⟨fun p : I × (I × X) => suspMk X (h (p.1,p.2.1)) p.2.2,
    (continuous_suspMk X).comp
      ((h.continuous.comp (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)⟩
    (by
      intro s a b hab
      have collapse (p : I × X) (hp : p.1 = 0 ∨ p.1 = 1 ∨ p.2 = X.point) :
          suspMk X (h (s,p.1)) p.2 = (suspension X).point := by
        rcases hp with hp | hp | hp
        · exact suspMk_eq_point ((hb s _ (Or.inl hp)).imp_right Or.inl)
        · exact suspMk_eq_point ((hb s _ (Or.inr hp)).imp_right Or.inl)
        · exact suspMk_eq_point (Or.inr (Or.inr hp))
      exact (collapse a hab.1).trans (collapse b hab.2).symm)

private theorem reparam_homotopy (E : ConvenientSpectrum.{u}) (r₀ r₁ : C(I,I))
    (b₀ : ∀ t : I, t = 0 ∨ t = 1 → r₀ t = 0 ∨ r₀ t = 1)
    (b₁ : ∀ t : I, t = 0 ∨ t = 1 → r₁ t = 0 ∨ r₁ t = 1)
    (h : C(I × I,I)) (hb : ∀ s t : I, t = 0 ∨ t = 1 → h (s,t) = 0 ∨ h (s,t) = 1)
    (h₀ : ∀ t, h (0,t) = r₀ t) (h₁ : ∀ t, h (1,t) = r₁ t) :
    Q.map (reparam E r₀ b₀) = Q.map (reparam E r₁ b₁) := by
  apply JointGeometry.StableModels.localized_maps_eq_of_homotopy
  refine ⟨fun n => ⟨⟨reparamFamily _ h hb, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro z
    induction z using Quot.ind with
    | mk p =>
      change suspMk _ (h (0,p.1)) p.2 = suspMk _ (r₀ p.1) p.2
      rw [h₀]
  · intro z
    induction z using Quot.ind with
    | mk p =>
      change suspMk _ (h (1,p.1)) p.2 = suspMk _ (r₁ p.1) p.2
      rw [h₁]
  · intro s z hz
    have e : z = (suspension (E.obj.stage _)).point := hz
    subst z
    change suspMk _ (h (s,0)) (E.obj.stage n).point =
      suspMk _ (r₀ 0) (E.obj.stage n).point
    simp
  · intro n s t z
    exact Quot.inductionOn z fun _ => rfl

private def interpolate (r q : C(I,I)) : C(I × I,I) :=
  ⟨fun p => ⟨(1 - (p.1 : ℝ)) * (r p.2 : ℝ) + (p.1 : ℝ) * (q p.2 : ℝ),
      add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.2.2) (r p.2).2.1)
        (mul_nonneg p.1.2.1 (q p.2).2.1), by
      calc
        _ ≤ (1 - (p.1 : ℝ)) * 1 + (p.1 : ℝ) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (r p.2).2.2 (sub_nonneg.mpr p.1.2.2))
            (mul_le_mul_of_nonneg_left (q p.2).2.2 p.1.2.1)
        _ = 1 := by ring⟩,
    Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp (r.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (continuous_subtype_val.comp (q.continuous.comp continuous_snd)))) _⟩

private theorem reparam_eq (E : ConvenientSpectrum.{u}) (r q : C(I,I))
    (br : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1)
    (bq : ∀ t : I, t = 0 ∨ t = 1 → q t = 0 ∨ q t = 1)
    (h : ∀ t : I, t = 0 ∨ t = 1 → r t = q t) :
    Q.map (reparam E r br) = Q.map (reparam E q bq) := by
  apply reparam_homotopy E r q br bq (interpolate r q)
  · intro s t ht
    have eq : interpolate r q (s,t) = r t := by
      apply Subtype.ext
      change (1 - (s : ℝ)) * (r t : ℝ) + (s : ℝ) * (q t : ℝ) = _
      rw [← h t ht]
      ring
    rw [eq]
    exact br t ht
  · intro t
    apply Subtype.ext
    simp [interpolate]
  · intro t
    apply Subtype.ext
    simp [interpolate]

private def reflect (E : ConvenientSpectrum.{u}) : S.obj E ⟶ S.obj E :=
  reparam E ⟨unitInterval.symm, unitInterval.continuous_symm⟩
    (by rintro _ (rfl | rfl) <;> simp [unitInterval.symm_zero, unitInterval.symm_one])

private theorem reparam_id (E : ConvenientSpectrum.{u}) :
    reparam E (ContinuousMap.id I) (fun _ h => h) = 𝟙 (S.obj E) := by
  apply ObjectProperty.hom_ext
  exact SpectrumMap.ext fun _ z => Quot.inductionOn z fun _ => rfl

private theorem pinch_left_unit (E : ConvenientSpectrum.{u}) :
    Q.map (S.map (spectrumPair (𝟙 E) (zeroSpectrumMap E E)) ≫ spectrumPinch E) =
      𝟙 (Q.obj (S.obj E)) := by
  let r : C(I,I) := ⟨firstHalf, continuous_firstHalf⟩
  let br : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1 := by
    rintro _ (rfl | rfl)
    · exact Or.inl firstHalf_zero
    · exact Or.inr firstHalf_one
  have h : S.map (spectrumPair (𝟙 E) (zeroSpectrumMap E E)) ≫ spectrumPinch E =
      reparam E r br := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    induction z using Quot.ind with
    | mk p =>
      change spacePinch _ (suspMk _ p.1 (p.2,(E.obj.stage n).point)) =
        suspMk _ (firstHalf p.1) p.2
      erw [spacePinch_mk]
      split
      · rfl
      · rename_i hn
        rw [firstHalf_of_ge (le_of_not_ge hn), suspMk_eq_point (Or.inr (Or.inr rfl)),
          suspMk_eq_point (Or.inr (Or.inl rfl))]
  rw [h, reparam_eq E r (ContinuousMap.id I) br (fun _ h => h) (by
    rintro _ (rfl | rfl)
    · exact firstHalf_zero
    · exact firstHalf_one), reparam_id]
  exact Q.map_id _

private theorem pinch_right_unit (E : ConvenientSpectrum.{u}) :
    Q.map (S.map (spectrumPair (zeroSpectrumMap E E) (𝟙 E)) ≫ spectrumPinch E) =
      𝟙 (Q.obj (S.obj E)) := by
  let r : C(I,I) := ⟨secondHalf, continuous_secondHalf⟩
  let br : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1 := by
    rintro _ (rfl | rfl)
    · exact Or.inl secondHalf_zero
    · exact Or.inr secondHalf_one
  have h : S.map (spectrumPair (zeroSpectrumMap E E) (𝟙 E)) ≫ spectrumPinch E =
      reparam E r br := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    induction z using Quot.ind with
    | mk p =>
      change spacePinch _ (suspMk _ p.1 ((E.obj.stage n).point,p.2)) =
        suspMk _ (secondHalf p.1) p.2
      erw [spacePinch_mk]
      split
      · rename_i hn
        rw [secondHalf_of_le hn, suspMk_eq_point (Or.inr (Or.inr rfl)),
          suspMk_eq_point (Or.inl rfl)]
      · rfl
  rw [h, reparam_eq E r (ContinuousMap.id I) br (fun _ h => h) (by
    rintro _ (rfl | rfl)
    · exact secondHalf_zero
    · exact secondHalf_one), reparam_id]
  exact Q.map_id _


/-- Traverse the first axis forward and the second axis backward. -/
private def reversePairCylinder (X : BasedSpace.{u}) (h : UCompactlyGeneratedSpace.{u} X) :
    C(I × X, suspension (spaceProd X X)) :=
  ⟨fun p => if 2 * (p.1 : ℝ) ≤ 1 then suspMk (spaceProd X X) (firstHalf p.1) (p.2,X.point)
    else suspMk (spaceProd X X) (unitInterval.symm (secondHalf p.1)) (X.point,p.2), by
    apply continuous_if_le (continuous_const.mul (continuous_subtype_val.comp continuous_fst))
      continuous_const
    · exact ((continuous_suspMk _).comp
        ((continuous_firstHalf.comp continuous_fst).prodMk
          ((spacePair h (BasedMap.id X) (constantMap X X)).hom.continuous.comp
            continuous_snd))).continuousOn
    · exact ((continuous_suspMk _).comp
        ((unitInterval.continuous_symm.comp (continuous_secondHalf.comp continuous_fst)).prodMk
          ((spacePair h (constantMap X X) (BasedMap.id X)).hom.continuous.comp
            continuous_snd))).continuousOn
    · intro p hp
      change suspMk (spaceProd X X) (firstHalf p.1) (p.2,X.point) =
        suspMk (spaceProd X X) (unitInterval.symm (secondHalf p.1)) (X.point,p.2)
      erw [firstHalf_of_ge hp.ge, secondHalf_of_le hp.le, unitInterval.symm_zero]
      exact (suspMk_eq_point (Or.inr (Or.inl rfl))).trans
        (suspMk_eq_point (Or.inr (Or.inl rfl))).symm⟩

private def reversePairLevel (X : BasedSpace.{u}) (h : UCompactlyGeneratedSpace.{u} X) :
    BasedMap (suspension X) (suspension (spaceProd X X)) :=
  suspDesc (reversePairCylinder X h) (by
    rintro ⟨t,x⟩ (rfl | rfl | rfl)
    · change (if 2 * ((0 : I) : ℝ) ≤ 1 then suspMk (spaceProd X X) (firstHalf 0) (x,X.point)
          else suspMk (spaceProd X X) (unitInterval.symm (secondHalf 0)) (X.point,x)) = _
      simp [firstHalf_zero]
      exact suspMk_eq_point (Or.inl rfl)
    · change (if 2 * ((1 : I) : ℝ) ≤ 1 then suspMk (spaceProd X X) (firstHalf 1) (x,X.point)
          else suspMk (spaceProd X X) (unitInterval.symm (secondHalf 1)) (X.point,x)) = _
      simp [secondHalf_one, unitInterval.symm_one]
      exact suspMk_eq_point (Or.inl rfl)
    · change (if 2 * (t : ℝ) ≤ 1 then
          suspMk (spaceProd X X) (firstHalf t) (X.point,X.point)
          else suspMk (spaceProd X X) (unitInterval.symm (secondHalf t)) (X.point,X.point)) = _
      split <;> exact suspMk_eq_point (Or.inr (Or.inr rfl)))

private theorem reversePair_mk (X : BasedSpace.{u}) (h : UCompactlyGeneratedSpace.{u} X)
    (t : I) (x : X) :
    reversePairLevel X h (suspMk X t x) =
      if 2 * (t : ℝ) ≤ 1 then suspMk (spaceProd X X) (firstHalf t) (x,X.point)
      else suspMk (spaceProd X X) (unitInterval.symm (secondHalf t)) (X.point,x) := rfl

private def reversePair (E : ConvenientSpectrum.{u}) :
    S.obj E ⟶ S.obj (spectrumProd E E) :=
  ⟨⟨fun n => reversePairLevel _ (E.property n).1, by
    intro n t z
    induction z using Quot.ind with
    | mk p =>
      change reversePairLevel _ (E.property (n+1)).1
          (suspMk _ p.1 (E.obj.structureMap n (suspMk _ t p.2))) =
        (suspendedSpectrum (spectrumProd E E).obj).structureMap n
          (suspMk _ t (reversePairLevel _ (E.property n).1 (suspMk _ p.1 p.2)))
      erw [reversePair_mk, reversePair_mk]
      have h : E.obj.structureMap n (suspMk _ t (E.obj.stage n).point) =
          (E.obj.stage (n+1)).point := by
        rw [suspMk_eq_point (Or.inr (Or.inr rfl)), BasedMap.point_eq]
      split
      · exact congrArg (fun y : E.obj.stage (n+1) =>
          suspMk (spaceProd (E.obj.stage (n+1)) _) (firstHalf p.1)
            (E.obj.structureMap n (suspMk _ t p.2), y)) h.symm
      · exact congrArg (fun y : E.obj.stage (n+1) =>
          suspMk (spaceProd (E.obj.stage (n+1)) _) (unitInterval.symm (secondHalf p.1))
            (y, E.obj.structureMap n (suspMk _ t p.2))) h.symm⟩⟩

private theorem reversePair_fst (E : ConvenientSpectrum.{u}) :
    Q.map (reversePair E ≫ S.map (spectrumFst E E)) = 𝟙 (Q.obj (S.obj E)) := by
  let r : C(I,I) := ⟨firstHalf, continuous_firstHalf⟩
  let br : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1 := by
    rintro _ (rfl | rfl)
    · exact Or.inl firstHalf_zero
    · exact Or.inr firstHalf_one
  have h : reversePair E ≫ S.map (spectrumFst E E) = reparam E r br := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    induction z using Quot.ind with
    | mk p =>
      change suspMap (spaceFst _ _)
        (reversePairLevel _ (E.property n).1 (suspMk _ p.1 p.2)) =
        suspMk _ (firstHalf p.1) p.2
      erw [reversePair_mk]
      split
      · rfl
      · rename_i hn
        rw [firstHalf_of_ge (le_of_not_ge hn)]
        exact (suspMk_eq_point (Or.inr (Or.inr rfl))).trans
          (suspMk_eq_point (Or.inr (Or.inl rfl))).symm
  rw [h, reparam_eq E r (ContinuousMap.id I) br (fun _ ht => ht) (by
    rintro _ (rfl | rfl)
    · exact firstHalf_zero
    · exact firstHalf_one), reparam_id]
  exact Q.map_id _

private theorem reversePair_snd (E : ConvenientSpectrum.{u}) :
    Q.map (reversePair E ≫ S.map (spectrumSnd E E)) = Q.map (reflect E) := by
  let r : C(I,I) := ⟨unitInterval.symm ∘ secondHalf,
    unitInterval.continuous_symm.comp continuous_secondHalf⟩
  let br : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1 := by
    rintro _ (rfl | rfl)
    · apply Or.inr
      change unitInterval.symm (secondHalf 0) = 1
      rw [secondHalf_zero, unitInterval.symm_zero]
    · apply Or.inl
      change unitInterval.symm (secondHalf 1) = 0
      rw [secondHalf_one, unitInterval.symm_one]
  have h : reversePair E ≫ S.map (spectrumSnd E E) = reparam E r br := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    induction z using Quot.ind with
    | mk p =>
      change suspMap (spaceSnd _ _)
        (reversePairLevel _ (E.property n).1 (suspMk _ p.1 p.2)) =
        suspMk _ (unitInterval.symm (secondHalf p.1)) p.2
      erw [reversePair_mk]
      split
      · rename_i hn
        rw [secondHalf_of_le hn, unitInterval.symm_zero]
        exact (suspMk_eq_point (Or.inr (Or.inr rfl))).trans
          (suspMk_eq_point (Or.inr (Or.inl rfl))).symm
      · rfl
  rw [h]
  apply reparam_eq
  rintro _ (rfl | rfl)
  · exact congrArg unitInterval.symm secondHalf_zero
  · exact congrArg unitInterval.symm secondHalf_one

/-- The suspension coordinate of the pinch composed with the two axis traversals. -/
private def retrace (t : I) : I :=
  ⟨min (firstHalf (firstHalf t) : ℝ) (secondHalf (unitInterval.symm (secondHalf t)) : ℝ),
    le_min (firstHalf (firstHalf t)).2.1 (secondHalf (unitInterval.symm (secondHalf t))).2.1,
    (min_le_left _ _).trans (firstHalf (firstHalf t)).2.2⟩

private theorem retrace_left {t : I} (ht : 2 * (t : ℝ) ≤ 1) :
    retrace t = firstHalf (firstHalf t) := by
  apply Subtype.ext
  change min _ ((secondHalf (unitInterval.symm (secondHalf t)) : I) : ℝ) = _
  rw [secondHalf_of_le ht, unitInterval.symm_zero, secondHalf_one]
  exact min_eq_left (firstHalf (firstHalf t)).2.2

private theorem retrace_right {t : I} (ht : 1 ≤ 2 * (t : ℝ)) :
    retrace t = secondHalf (unitInterval.symm (secondHalf t)) := by
  apply Subtype.ext
  change min ((firstHalf (firstHalf t) : I) : ℝ) _ = _
  rw [firstHalf_of_ge ht, firstHalf_one]
  exact min_eq_right (secondHalf (unitInterval.symm (secondHalf t))).2.2

private theorem retrace_zero : retrace 0 = 0 := by
  rw [retrace_left (by norm_num : 2 * ((0 : I) : ℝ) ≤ 1), firstHalf_zero, firstHalf_zero]

private theorem retrace_one : retrace 1 = 0 := by
  rw [retrace_right (by norm_num : 1 ≤ 2 * ((1 : I) : ℝ)), secondHalf_one,
    unitInterval.symm_one, secondHalf_zero]

private theorem reversePair_cancel (E : ConvenientSpectrum.{u}) :
    Q.map (reversePair E ≫ spectrumPinch E) = Q.map (zeroSpectrumMap (S.obj E) (S.obj E)) := by
  let r : C(I,I) := ⟨retrace, Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_firstHalf.comp continuous_firstHalf)).min
      (continuous_subtype_val.comp (continuous_secondHalf.comp
        (unitInterval.continuous_symm.comp continuous_secondHalf)))) _⟩
  let br : ∀ t : I, t = 0 ∨ t = 1 → r t = 0 ∨ r t = 1 := by
    rintro _ (rfl | rfl)
    · exact Or.inl retrace_zero
    · exact Or.inl retrace_one
  have h : reversePair E ≫ spectrumPinch E = reparam E r br := by
    apply ObjectProperty.hom_ext
    apply SpectrumMap.ext
    intro n z
    induction z using Quot.ind with
    | mk p =>
      change spacePinch _ (reversePairLevel _ (E.property n).1 (suspMk _ p.1 p.2)) =
        suspMk _ (retrace p.1) p.2
      erw [reversePair_mk]
      split
      · rename_i ht
        erw [spacePinch_mk, retrace_left ht]
        split
        · rfl
        · rename_i h
          rw [firstHalf_of_ge (le_of_not_ge h)]
          exact (suspMk_eq_point (Or.inr (Or.inr rfl))).trans
            (suspMk_eq_point (Or.inr (Or.inl rfl))).symm
      · rename_i ht
        erw [spacePinch_mk, retrace_right (le_of_not_ge ht)]
        split
        · rename_i h
          rw [secondHalf_of_le h]
          exact (suspMk_eq_point (Or.inr (Or.inr rfl))).trans
            (suspMk_eq_point (Or.inl rfl)).symm
        · rfl
  have hz : reparam E (ContinuousMap.const I 0) (fun _ _ => Or.inl rfl) =
      zeroSpectrumMap (S.obj E) (S.obj E) := by
    apply ObjectProperty.hom_ext
    exact SpectrumMap.ext fun _ z => Quot.inductionOn z fun _ => suspMk_eq_point (Or.inl rfl)
  rw [h, reparam_eq E r (ContinuousMap.const I 0) br (fun _ _ => Or.inl rfl) (by
    rintro _ (rfl | rfl)
    · exact retrace_zero
    · exact retrace_one), hz]

end PointSet

section Localization

local instance : Q.IsLocalization convenientStableEquivalence.{u} := by
  unfold Q stableLocalization
  infer_instance

local instance : convenientStableEquivalence.{u}.ContainsIdentities where
  id_mem E j := (stablePiFunctor j).map_isIso (𝟙 E.obj)

private abbrev QQ := Q.prod Q

local instance : QQ.IsLocalization
    (convenientStableEquivalence.{u}.prod convenientStableEquivalence.{u}) :=
  Functor.IsLocalization.prod _ _ _ _

private def strictZeroNat :
    QQ ⋙ CategoryTheory.Prod.fst stableCategory.{u} stableCategory.{u} ⟶
      QQ ⋙ CategoryTheory.Prod.snd stableCategory.{u} stableCategory.{u} where
  app X := Q.map (zeroSpectrumMap X.1 X.2)
  naturality X Y f := by
    change Q.map f.1 ≫ Q.map (zeroSpectrumMap Y.1 Y.2) =
      Q.map (zeroSpectrumMap X.1 X.2) ≫ Q.map f.2
    erw [← Q.map_comp, ← Q.map_comp]
    congr 1
    apply ObjectProperty.hom_ext
    exact SpectrumMap.ext fun n _ => (f.2.hom.level n).point_eq.symm

private def stableZeroNat :
    CategoryTheory.Prod.fst stableCategory.{u} stableCategory.{u} ⟶
      CategoryTheory.Prod.snd stableCategory.{u} stableCategory.{u} :=
  (Localization.fullyFaithfulWhiskeringLeft QQ
    (convenientStableEquivalence.prod convenientStableEquivalence) stableCategory).preimage strictZeroNat

local instance stableZeros : HasZeroMorphisms stableCategory.{u} where
  zero X Y := ⟨stableZeroNat.app (X,Y)⟩
  comp_zero {X Y} f Z := by
    have eq := stableZeroNat.naturality (Prod.mkHom f (𝟙 Z))
    change f ≫ stableZeroNat.app (Y,Z) = stableZeroNat.app (X,Z) ≫ 𝟙 Z at eq
    exact eq.trans (Category.comp_id _)
  zero_comp X {Y Z} f := by
    have eq := stableZeroNat.naturality (Prod.mkHom (𝟙 X) f)
    change 𝟙 X ≫ stableZeroNat.app (X,Z) = stableZeroNat.app (X,Y) ≫ f at eq
    exact eq.symm.trans (Category.id_comp _)

private theorem localized_zero (E F : ConvenientSpectrum.{u}) :
    Q.map (zeroSpectrumMap E F) = (0 : Q.obj E ⟶ Q.obj F) := by
  let L := Localization.fullyFaithfulWhiskeringLeft QQ
    (convenientStableEquivalence.prod convenientStableEquivalence) stableCategory
  exact (congrArg (fun t => t.app (E,F)) (L.map_preimage strictZeroNat)).symm

private abbrev square : stableCategory.{u} ⥤ stableCategory.{u} :=
  Functor.diag stableCategory ⋙ stableProdFunctor

private def projection₁ (X Y : stableCategory.{u}) : stableProdFunctor.obj (X,Y) ⟶ X :=
  (stableProdAdj.counit.app (X,Y)).1

private def projection₂ (X Y : stableCategory.{u}) : stableProdFunctor.obj (X,Y) ⟶ Y :=
  (stableProdAdj.counit.app (X,Y)).2

private def stableProduct (X Y : stableCategory.{u}) :
    IsLimit (BinaryFan.mk (projection₁ X Y) (projection₂ X Y)) := by
  let e (Z : stableCategory.{u}) := stableProdAdj.homEquiv Z (X,Y)
  have h (Z : stableCategory.{u}) (f : Z ⟶ stableProdFunctor.obj (X,Y)) :
      (e Z).symm f = (f ≫ projection₁ X Y, f ≫ projection₂ X Y) := by
    dsimp only [e]
    rw [Adjunction.homEquiv_symm_apply]
    rfl
  refine BinaryFan.IsLimit.mk _ (fun {Z} f g => e Z (f,g)) ?_ ?_ ?_
  · intro Z f g
    exact (congrArg Prod.fst ((h Z _).symm.trans ((e Z).symm_apply_apply (f,g))))
  · intro Z f g
    exact (congrArg Prod.snd ((h Z _).symm.trans ((e Z).symm_apply_apply (f,g))))
  · intro Z f g m h₁ h₂
    apply (e Z).symm.injective
    rw [h Z, Equiv.symm_apply_apply]
    exact Prod.ext h₁ h₂

private abbrev pairStable {X Y Z : stableCategory.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Z ⟶ stableProdFunctor.obj (X,Y) :=
  BinaryFan.IsLimit.lift (stableProduct X Y) f g

@[reassoc, simp] private theorem pairStable_fst {X Y Z : stableCategory.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) :
    pairStable f g ≫ projection₁ X Y = f := BinaryFan.IsLimit.lift_fst (stableProduct X Y) _ _

@[reassoc, simp] private theorem pairStable_snd {X Y Z : stableCategory.{u}}
    (f : Z ⟶ X) (g : Z ⟶ Y) :
    pairStable f g ≫ projection₂ X Y = g := BinaryFan.IsLimit.lift_snd (stableProduct X Y) _ _

private theorem pairStable_ext {X Y Z : stableCategory.{u}} {f g : Z ⟶ stableProdFunctor.obj (X,Y)}
    (h₁ : f ≫ projection₁ X Y = g ≫ projection₁ X Y)
    (h₂ : f ≫ projection₂ X Y = g ≫ projection₂ X Y) : f = g :=
  BinaryFan.IsLimit.hom_ext (stableProduct X Y) h₁ h₂

private theorem comp_pairStable {V X Y Z : stableCategory.{u}} (a : V ⟶ Z) (f : Z ⟶ X)
    (g : Z ⟶ Y) : a ≫ pairStable f g = pairStable (a ≫ f) (a ≫ g) := by
  apply pairStable_ext <;> simp

@[reassoc] private theorem square_map_fst {X Y : stableCategory.{u}} (f : X ⟶ Y) :
    square.map f ≫ projection₁ Y Y = projection₁ X X ≫ f := by
  exact congrArg Prod.fst (stableProdAdj.counit.naturality (Prod.mkHom f f))

@[reassoc] private theorem square_map_snd {X Y : stableCategory.{u}} (f : X ⟶ Y) :
    square.map f ≫ projection₂ Y Y = projection₂ X X ≫ f := by
  exact congrArg Prod.snd (stableProdAdj.counit.naturality (Prod.mkHom f f))

private theorem pairStable_square {X Y Z : stableCategory.{u}} (f g : Z ⟶ X) (k : X ⟶ Y) :
    pairStable f g ≫ square.map k = pairStable (f ≫ k) (g ≫ k) := by
  apply pairStable_ext
  · erw [Category.assoc, square_map_fst, pairStable_fst_assoc, pairStable_fst]
  · erw [Category.assoc, square_map_snd, pairStable_snd_assoc, pairStable_snd]

private abbrev strictSquare : ConvenientSpectrum.{u} ⥤ ConvenientSpectrum.{u} :=
  Functor.diag ConvenientSpectrum ⋙ spectrumProdFunctor

private def squareComparison : Q ⋙ square ≅ strictSquare ⋙ Q :=
  NatIso.ofComponents (fun E => stableProdComparison.app (E,E)) (by
    intro E F f
    exact stableProdComparison.hom.naturality (Prod.mkHom f f))

private theorem strictPair_compare {X Y Z : ConvenientSpectrum.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) :
    Q.map (spectrumPair f g) ≫ (stableProdComparison.app (X,Y)).inv =
      pairStable (Q.map f) (Q.map g) := by
  have eq := stableProdAdj_counit X Y
  have h₁ : projection₁ (Q.obj X) (Q.obj Y) =
      (stableProdComparison.app (X,Y)).hom ≫ Q.map (spectrumFst X Y) := congrArg Prod.fst eq
  have h₂ : projection₂ (Q.obj X) (Q.obj Y) =
      (stableProdComparison.app (X,Y)).hom ≫ Q.map (spectrumSnd X Y) := congrArg Prod.snd eq
  apply pairStable_ext
  · rw [pairStable_fst, Category.assoc, h₁, Iso.inv_hom_id_assoc]
    erw [← Q.map_comp]
    rfl
  · rw [pairStable_snd, Category.assoc, h₂, Iso.inv_hom_id_assoc]
    erw [← Q.map_comp]
    rfl

variable (e : stableCategory.{u} ≌ stableCategory.{u}) (i : S ⋙ Q ≅ Q ⋙ e.functor)

private def strictMult : (strictSquare ⋙ Q) ⟶ Q where
  app E := e.functor.preimage
    (i.inv.app (strictSquare.obj E) ≫ Q.map (spectrumPinch E) ≫ i.hom.app E)
  naturality {E F} f := by
    apply e.functor.map_injective
    simp only [Functor.map_comp, Functor.map_preimage]
    change (Q ⋙ e.functor).map (strictSquare.map f) ≫ _ =
      (i.inv.app _ ≫ Q.map (spectrumPinch E) ≫ i.hom.app E) ≫
        (Q ⋙ e.functor).map f
    rw [i.inv.naturality_assoc]
    simp only [Category.assoc]
    rw [← i.hom.naturality]
    change i.inv.app _ ≫ Q.map (S.map (strictSquare.map f)) ≫ Q.map (spectrumPinch F) ≫ _ =
      i.inv.app _ ≫ Q.map (spectrumPinch E) ≫ Q.map (S.map f) ≫ _
    erw [← Q.map_comp_assoc, ← Q.map_comp_assoc, spectrumPinch_natural]
    rfl

/-- Descend the multiplication by the universal property of localization. -/
private def stableMult : square.{u} ⟶ 𝟭 stableCategory.{u} :=
  (Localization.fullyFaithfulWhiskeringLeft Q convenientStableEquivalence stableCategory).preimage
    (squareComparison.hom ≫ strictMult e i)

private theorem stableMult_localized (E : ConvenientSpectrum.{u}) :
    (stableMult e i).app (Q.obj E) =
      squareComparison.hom.app E ≫ (strictMult e i).app E := by
  let L := Localization.fullyFaithfulWhiskeringLeft Q convenientStableEquivalence stableCategory
  have h : ((Functor.whiskeringLeft _ _ _).obj Q).map (stableMult e i) =
      (squareComparison.hom ≫ strictMult e i :
        Q ⋙ square ⟶ Q ⋙ 𝟭 stableCategory) :=
    L.map_preimage (X := square) (Y := 𝟭 stableCategory) (squareComparison.hom ≫ strictMult e i)
  exact congrArg (fun t => t.app E) h

private theorem multiply_localized {E F : ConvenientSpectrum.{u}}
    (a b : F ⟶ E) :
    e.functor.map (pairStable (Q.map a) (Q.map b) ≫ (stableMult e i).app (Q.obj E)) =
      i.inv.app F ≫ Q.map (S.map (spectrumPair a b) ≫ spectrumPinch E) ≫ i.hom.app E := by
  erw [stableMult_localized, ← strictPair_compare]
  have h : (stableProdComparison.app (E,E)).inv ≫ squareComparison.hom.app E = 𝟙 _ :=
    (stableProdComparison.app (E,E)).inv_hom_id
  simp only [Category.assoc, reassoc_of% h]
  rw [Functor.map_comp]
  simp only [strictMult, Functor.map_preimage]
  change (Q ⋙ e.functor).map (spectrumPair a b) ≫ _ = _
  erw [i.inv.naturality_assoc]
  change i.inv.app F ≫ Q.map (S.map (spectrumPair a b)) ≫ _ = _
  erw [Q.map_comp]
  simp only [Category.assoc]

private theorem stableMult_left (X : stableCategory.{u}) :
    pairStable (𝟙 X) 0 ≫ (stableMult e i).app X = 𝟙 X := by
  obtain ⟨E, rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective X
  apply e.functor.map_injective
  change e.functor.map (pairStable (𝟙 (Q.obj E)) 0 ≫ (stableMult e i).app (Q.obj E)) = _
  erw [← Q.map_id, ← localized_zero, multiply_localized, pinch_left_unit]
  simp
  exact (e.functor.map_id (Q.obj E)).symm

private theorem stableMult_right (X : stableCategory.{u}) :
    pairStable 0 (𝟙 X) ≫ (stableMult e i).app X = 𝟙 X := by
  obtain ⟨E, rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective X
  apply e.functor.map_injective
  change e.functor.map (pairStable 0 (𝟙 (Q.obj E)) ≫ (stableMult e i).app (Q.obj E)) = _
  erw [← Q.map_id, ← localized_zero, multiply_localized, pinch_right_unit]
  simp
  exact (e.functor.map_id (Q.obj E)).symm

private def stableSum {X Y : stableCategory.{u}} (f g : X ⟶ Y) : X ⟶ Y :=
  pairStable f g ≫ (stableMult e i).app Y

private theorem stableSum_comp {X Y Z : stableCategory.{u}} (f g : X ⟶ Y) (k : Y ⟶ Z) :
    stableSum e i f g ≫ k = stableSum e i (f ≫ k) (g ≫ k) := by
  unfold stableSum
  rw [Category.assoc]
  have h : (stableMult e i).app Y ≫ k = square.map k ≫ (stableMult e i).app Z :=
    ((stableMult e i).naturality k).symm
  rw [h, ← Category.assoc, pairStable_square]

private theorem comp_stableSum {W X Y : stableCategory.{u}} (k : W ⟶ X) (f g : X ⟶ Y) :
    k ≫ stableSum e i f g = stableSum e i (k ≫ f) (k ≫ g) := by
  unfold stableSum
  rw [← Category.assoc, comp_pairStable]

private theorem stableSum_zero {X Y : stableCategory.{u}} (f : X ⟶ Y) :
    stableSum e i f 0 = f := by
  have h := congrArg (fun k => f ≫ k) (stableMult_left e i Y)
  change f ≫ stableSum e i (𝟙 Y) 0 = f ≫ 𝟙 Y at h
  simpa only [comp_stableSum, comp_zero, Category.comp_id] using h

private theorem zero_stableSum {X Y : stableCategory.{u}} (f : X ⟶ Y) :
    stableSum e i 0 f = f := by
  have h := congrArg (fun k => f ≫ k) (stableMult_right e i Y)
  change f ≫ stableSum e i 0 (𝟙 Y) = f ≫ 𝟙 Y at h
  simpa only [comp_stableSum, comp_zero, Category.comp_id] using h

/-- Naturality and the two product projections give interchange on every Hom set. -/
private theorem stableSum_interchange {X Y : stableCategory.{u}} (a b c d : X ⟶ Y) :
    stableSum e i (stableSum e i a b) (stableSum e i c d) =
      stableSum e i (stableSum e i a c) (stableSum e i b d) := by
  have pairSum : stableSum e i (pairStable a c) (pairStable b d) =
      pairStable (stableSum e i a b) (stableSum e i c d) := by
    apply pairStable_ext <;> simp only [stableSum_comp, pairStable_fst, pairStable_snd]
  change pairStable (stableSum e i a b) (stableSum e i c d) ≫ (stableMult e i).app Y = _
  rw [← pairSum, stableSum_comp]
  rfl

private theorem stableSum_assoc {X Y : stableCategory.{u}} (a b c : X ⟶ Y) :
    stableSum e i (stableSum e i a b) c = stableSum e i a (stableSum e i b c) := by
  simpa only [stableSum_zero, zero_stableSum] using stableSum_interchange e i a b 0 c

private theorem stableSum_comm {X Y : stableCategory.{u}} (a b : X ⟶ Y) :
    stableSum e i a b = stableSum e i b a := by
  simpa only [stableSum_zero, zero_stableSum] using stableSum_interchange e i 0 a b 0

private theorem exists_stableInverse (X : stableCategory.{u}) :
    ∃ n : X ⟶ X, stableSum e i (𝟙 X) n = 0 := by
  obtain ⟨E, rfl⟩ := (Localization.Construction.objEquiv convenientStableEquivalence).surjective X
  change ∃ n : Q.obj E ⟶ Q.obj E, stableSum e i (𝟙 _) n = 0
  let v : Q.obj E ⟶ Q.obj (spectrumProd E E) := e.functor.preimage
    (i.inv.app E ≫ Q.map (reversePair E) ≫ i.hom.app (spectrumProd E E))
  let k := e.functor.preimage (i.inv.app E ≫ Q.map (reflect E) ≫ i.hom.app E)
  refine ⟨k, ?_⟩
  have project {F : ConvenientSpectrum.{u}} (p : spectrumProd E E ⟶ F) :
      e.functor.map (v ≫ Q.map p) =
        i.inv.app E ≫ Q.map (reversePair E ≫ S.map p) ≫ i.hom.app F := by
    rw [Functor.map_comp]
    simp only [v, Functor.map_preimage, Category.assoc]
    change i.inv.app E ≫ Q.map (reversePair E) ≫ i.hom.app (spectrumProd E E) ≫
        (Q ⋙ e.functor).map p = _
    erw [← i.hom.naturality, ← Q.map_comp_assoc]
  have first : v ≫ Q.map (spectrumFst E E) = 𝟙 (Q.obj E) := by
    apply e.functor.map_injective
    erw [project, reversePair_fst]
    simp
  have second : v ≫ Q.map (spectrumSnd E E) = k := by
    apply e.functor.map_injective
    erw [project, reversePair_snd]
    exact (e.functor.map_preimage _).symm
  let c := stableProdComparison.app (E,E)
  have pair : pairStable (𝟙 (Q.obj E)) k = v ≫ c.inv := by
    have eq := stableProdAdj_counit E E
    have h₁ : projection₁ (Q.obj E) (Q.obj E) = c.hom ≫ Q.map (spectrumFst E E) :=
      congrArg Prod.fst eq
    have h₂ : projection₂ (Q.obj E) (Q.obj E) = c.hom ≫ Q.map (spectrumSnd E E) :=
      congrArg Prod.snd eq
    apply pairStable_ext
    · rw [pairStable_fst, Category.assoc, h₁, Iso.inv_hom_id_assoc, first]
    · rw [pairStable_snd, Category.assoc, h₂, Iso.inv_hom_id_assoc, second]
  unfold stableSum
  rw [pair, stableMult_localized]
  have h : c.inv ≫ squareComparison.hom.app E = 𝟙 _ := c.inv_hom_id
  simp only [Category.assoc, reassoc_of% h]
  apply e.functor.map_injective
  rw [Functor.map_comp]
  simp only [v, strictMult, Functor.map_preimage, Category.assoc]
  have hi : i.hom.app (spectrumProd E E) ≫ i.inv.app (strictSquare.obj E) = 𝟙 _ :=
    i.hom_inv_id_app (spectrumProd E E)
  simp only [reassoc_of% hi]
  erw [← Q.map_comp_assoc, reversePair_cancel, localized_zero, zero_comp, comp_zero]
  -- Fullness represents the zero endomorphism of the suspended object.
  let z : Q.obj E ⟶ Q.obj E := e.functor.preimage 0
  calc
    0 = e.functor.map (0 : Q.obj E ⟶ Q.obj E) ≫ e.functor.map z := by
      rw [show e.functor.map z = 0 from e.functor.map_preimage 0, comp_zero]
    _ = e.functor.map ((0 : Q.obj E ⟶ Q.obj E) ≫ z) := (e.functor.map_comp _ _).symm
    _ = e.functor.map 0 := by rw [zero_comp]

@[instance_reducible] private def stableHomGroup (X Y : stableCategory.{u}) : AddCommGroup (X ⟶ Y) where
  add := stableSum e i
  add_assoc := stableSum_assoc e i
  zero := 0
  zero_add := zero_stableSum e i
  add_zero := stableSum_zero e i
  add_comm := stableSum_comm e i
  neg f := f ≫ Classical.choose (exists_stableInverse e i Y)
  neg_add_cancel f := by
    change stableSum e i (f ≫ Classical.choose (exists_stableInverse e i Y)) f = 0
    rw [stableSum_comm]
    calc
      stableSum e i f (f ≫ Classical.choose (exists_stableInverse e i Y)) =
          f ≫ stableSum e i (𝟙 Y) (Classical.choose (exists_stableInverse e i Y)) := by
        rw [comp_stableSum, Category.comp_id]
      _ = 0 := by
        rw [Classical.choose_spec (exists_stableInverse e i Y), comp_zero]
  nsmul := @nsmulRec _ ⟨0⟩ ⟨stableSum e i⟩
  zsmul := @zsmulRec _ ⟨0⟩ ⟨stableSum e i⟩
    ⟨fun f => f ≫ Classical.choose (exists_stableInverse e i Y)⟩
    (@nsmulRec _ ⟨0⟩ ⟨stableSum e i⟩)

/-- In the stable localization, addition induced by suspension pinch makes
composition bilinear. -/
theorem existsPreadditive : Nonempty (Preadditive stableCategory.{u}) := by
  obtain ⟨c⟩ := JointGeometry.StableModels.SuspensionStableComparison.suspensionLocalizationIso.{u}
  obtain ⟨b⟩ := JointGeometry.StableModels.stableShiftEquivalence_forward.{u}
  let e := JointGeometry.StableModels.stableShiftEquivalence.{u}
  let i : S ⋙ Q ≅ Q ⋙ e.functor := c ≪≫ b
  exact ⟨{
    homGroup := stableHomGroup e i
    add_comp := fun _ _ _ => stableSum_comp e i
    comp_add := fun _ _ _ => comp_stableSum e i }⟩

end Localization
end StablePreadditivity
end JointGeometry.EM
