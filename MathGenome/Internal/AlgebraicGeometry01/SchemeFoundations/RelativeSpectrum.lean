import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeSpectrum
import Mathlib.Algebra.Category.Ring.Constructions

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace SchemeFoundations.RelativeSpectrum

open Specs.SchemeFoundations.RelativeSpectrum
open Specs.SchemeFoundations.QuasiCoherentAffineTest
open Specs.SchemeFoundations.AssociatedAffineSheaves

noncomputable section

set_option linter.style.haveILetI false

def relativeSpectrum_conditional : relativeSpectrumType.{u} :=
  Specs.SchemeFoundations.RelativeSpectrum.relativeSpectrum

variable {S : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem sections_isPushout (tensor : algebra_tensor_restriction.{u})
    (B : QCAlgebra S) {U V : S.affineOpens} (h : U ≤ V) :
    IsPushout (ringRes h) (algebraSections B.obj V.1).hom
      (algebraSections B.obj U.1).hom (algebraRes B.obj h) := by
  obtain ⟨e, he⟩ := tensor S B.obj B.property V.1 U.1 V.2 U.2 h
  letI := (ringRes h).hom.toAlgebra
  letI := (algebraSections B.obj V.1).hom.hom.toAlgebra
  letI := (algebraSections B.obj U.1).hom.hom.toAlgebra
  refine (CommRingCat.isPushout_tensorProduct Γ(S, V.1) Γ(S, U.1)
    (algebraSections B.obj V.1).right).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso
      (by simp; rfl) (by simp; rfl) ?_ ?_
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro s
    change e (s ⊗ₜ 1) = (algebraSections B.obj U.1).hom s
    rw [he, map_one, mul_one]
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro b
    change e (1 ⊗ₜ b) = algebraRes B.obj h b
    rw [he, map_one, one_mul]

set_option backward.isDefEq.respectTransparency false in
private theorem chartBase_equifibered (tensor : algebra_tensor_restriction.{u}) (B : QCAlgebra S) :
    (chartBase B.obj).Equifibered := by
  intro U V h
  have hp := isPullback_SpecMap_of_isPushout _ _ _ _ (sections_isPushout tensor B h.le)
  refine (hp.of_iso (Iso.refl _) U.2.isoSpec.symm (Iso.refl _) V.2.isoSpec.symm
    (by rfl) (by simp [chartDiagram]) ?_ (by rfl)).flip
  change Spec.map (ringRes h.le) ≫ V.2.isoSpec.inv = U.2.isoSpec.inv ≫ S.homOfLE h.le
  rw [← cancel_epi U.2.isoSpec.hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [U.2.isoSpec_hom, Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc,
    ← V.2.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]

theorem relativeSpectrum_gluing_conditional (tensor : algebra_tensor_restriction.{u}) :
    relativeSpectrum_gluing.{u} := by
  intro S B
  let d : S.directedAffineCover.RelativeGluingData :=
    ⟨chartDiagram B.obj, chartBase B.obj, chartBase_equifibered tensor B⟩
  letI : ∀ {i j : S.directedAffineCover.I₀} (f : i ⟶ j),
      IsOpenImmersion (d.functor.map f) := fun {_ _} f =>
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (d.equifibered f).flip inferInstance
  letI : (d.functor ⋙ Scheme.forget).IsLocallyDirected :=
    Scheme.isLocallyDirected_of_equifibered_of_injective d.natTrans d.equifibered
      (fun f => (d.functor.map f).injective)
  apply Classical.epsilon_spec_aux ⟨Over.mk (𝟙 S)⟩
    (fun P => Nonempty (Gluing B.obj P))
  refine ⟨Over.mk d.toBase, ⟨?_⟩⟩
  exact ⟨(colimit.cocone d.functor).ι, colimit.isColimit d.functor,
    d.isPullback_natTrans_ι_toBase⟩

/-- The affine adjunction in coordinates on an open subscheme. -/
private def sectionEquiv {X : Scheme.{u}} (U : X.Opens) (R : CommRingCat.{u}) :
    (U.toScheme ⟶ Spec R) ≃ (R ⟶ Γ(X, U)) :=
  ((ΓSpec.adjunction.homEquiv U.toScheme (op R)).symm.trans (opEquiv _ _)).trans
    (Iso.homCongr (Iso.refl _) U.topIso)

private theorem sectionEquiv_apply {X : Scheme.{u}} (U : X.Opens) {R : CommRingCat.{u}}
    (k : U.toScheme ⟶ Spec R) :
    sectionEquiv U R k = (Scheme.ΓSpecIso R).inv ≫ k.appTop ≫ U.topIso.hom := by
  let a : R ⟶ Γ(U.toScheme, ⊤) := ((ΓSpec.adjunction.homEquiv U.toScheme (op R)).symm k).unop
  have hk : (ΓSpec.adjunction.homEquiv U.toScheme (op R)) a.op = k :=
    (ΓSpec.adjunction.homEquiv _ _).apply_symm_apply k
  have h := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (X := U.toScheme) a
  rw [hk] at h
  change a ≫ U.topIso.hom = _
  rw [← h, Category.assoc]

private theorem sectionEquiv_specMap {X : Scheme.{u}} (U : X.Opens) {R R' : CommRingCat.{u}}
    (k : U.toScheme ⟶ Spec R') (r : R ⟶ R') :
    sectionEquiv U R (k ≫ Spec.map r) = r ≫ sectionEquiv U R' k := by
  simp only [sectionEquiv_apply, Scheme.Hom.comp_appTop, ← Category.assoc,
    ← Scheme.ΓSpecIso_inv_naturality]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionEquiv_resLE {X Y : Scheme.{u}} (f : X ⟶ Y)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) {R : CommRingCat.{u}}
    (k : U.toScheme ⟶ Spec R) :
    sectionEquiv V R (f.resLE U V e ≫ k) =
      sectionEquiv U R k ≫ f.appLE U V e := by
  rw [sectionEquiv_apply, sectionEquiv_apply, Scheme.Hom.comp_appTop]
  have h : (f.resLE U V e).appTop = U.topIso.hom ≫ f.appLE U V e ≫ V.topIso.inv :=
    Scheme.Hom.resLE_app_top f e
  rw [h]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionEquiv_homOfLE {X : Scheme.{u}} {U V : X.Opens}
    (e : U ≤ V) {R : CommRingCat.{u}} (k : V.toScheme ⟶ Spec R) :
    sectionEquiv U R (X.homOfLE e ≫ k) = sectionEquiv V R k ≫ ringRes e := by
  convert sectionEquiv_resLE (𝟙 X) V U e k using 2
  · rw [Scheme.Hom.resLE_id]
  · unfold Scheme.Hom.appLE
    rw [Scheme.Hom.id_app, Category.id_comp]

private theorem sectionEquiv_toSpecΓ {X : Scheme.{u}} (U : X.Opens) :
    sectionEquiv U Γ(X, U) U.toSpecΓ = 𝟙 _ := by
  simp only [sectionEquiv_apply, Scheme.Opens.toSpecΓ_appTop, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id]

private theorem sectionEquiv_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens) :
    sectionEquiv (f ⁻¹ᵁ U) Γ(Y, U) ((f ∣_ U) ≫ U.toSpecΓ) = f.app U := by
  rw [← Scheme.Hom.resLE_eq_morphismRestrict f (U := U), sectionEquiv_resLE,
    sectionEquiv_toSpecΓ, Category.id_comp, Scheme.Hom.appLE_eq_app]

private abbrev testOpen (T : Over S) (U : S.affineOpens) : T.left.Opens :=
  T.hom ⁻¹ᵁ U.1

private theorem testOpen_mono (T : Over S) {U V : S.affineOpens} (h : U ≤ V) :
    testOpen T U ≤ testOpen T V :=
  ((TopologicalSpace.Opens.map T.hom.base).map (homOfLE h)).le

set_option backward.isDefEq.respectTransparency false in
private theorem chart_mono {B : AlgebraSheaf S} {P : Over S} (G : Gluing B P)
    (U : S.affineOpens) : Mono (G.ι.app U) :=
  haveI : IsOpenImmersion (G.ι.app U) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) (G.isPullback U) inferInstance
  inferInstance

set_option backward.isDefEq.respectTransparency false in
private def liftToChart {B : AlgebraSheaf S} {P T : Over S} (G : Gluing B P) (g : T ⟶ P)
    (U : S.affineOpens) : (testOpen T U).toScheme ⟶ (chartDiagram B).obj U :=
  (G.isPullback U).lift (T.hom ∣_ U.1) ((testOpen T U).ι ≫ g.left) (by simp [Over.w])

@[reassoc (attr := simp)]
private theorem liftToChart_base {B : AlgebraSheaf S} {P T : Over S} (G : Gluing B P)
    (g : T ⟶ P) (U : S.affineOpens) :
    liftToChart G g U ≫ (chartBase B).app U = T.hom ∣_ U.1 := by
  exact (G.isPullback U).lift_fst _ _ _

@[reassoc (attr := simp)]
private theorem liftToChart_ι {B : AlgebraSheaf S} {P T : Over S} (G : Gluing B P)
    (g : T ⟶ P) (U : S.affineOpens) :
    liftToChart G g U ≫ G.ι.app U = (testOpen T U).ι ≫ g.left := by
  exact (G.isPullback U).lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem liftToChart_transition {B : AlgebraSheaf S} {P T : Over S} (G : Gluing B P)
    (g : T ⟶ P) {U V : S.affineOpens} (i : U ⟶ V) :
    liftToChart G g U ≫ (chartDiagram B).map i =
      T.left.homOfLE (testOpen_mono T i.le) ≫ liftToChart G g V := by
  letI := chart_mono G V
  have h : (chartDiagram B).map i ≫ G.ι.app V = G.ι.app U := by
    simp
  rw [← cancel_mono (G.ι.app V), Category.assoc, h]
  simp

private theorem affineBasis (S : Scheme.{u}) :
    TopologicalSpace.Opens.IsBasis (Set.range (fun U : S.affineOpens => U.1)) := by
  rw [Subtype.range_coe]
  exact S.isBasis_affineOpens

set_option backward.isDefEq.respectTransparency false in
private def sectionMapOnBasis {B : AlgebraSheaf S} {P T : Over S}
    (G : Gluing B P) (g : T ⟶ P) :
    (inducedFunctor (fun U : S.affineOpens => U.1)).op ⋙ B.right.obj ⟶
      (inducedFunctor (fun U : S.affineOpens => U.1)).op ⋙ (testAlgebra T).right.obj where
  app U := sectionEquiv (testOpen T U.unop) _ (liftToChart G g U.unop)
  naturality U V i := by
    let j : (show S.affineOpens from V.unop) ⟶ (show S.affineOpens from U.unop) :=
      homOfLE i.unop.hom.le
    change algebraRes B j.le ≫ sectionEquiv _ _ (liftToChart G g V.unop) =
      sectionEquiv _ _ (liftToChart G g U.unop) ≫ ringRes (testOpen_mono T j.le)
    rw [← sectionEquiv_specMap, ← sectionEquiv_homOfLE]
    exact congrArg (sectionEquiv (testOpen T V.unop) _) (liftToChart_transition G g j)

set_option backward.isDefEq.respectTransparency false in
private def toAlgebraMap {B : AlgebraSheaf S} {P T : Over S}
    (G : Gluing B P) (g : T ⟶ P) : B ⟶ testAlgebra T :=
  Under.homMk ⟨TopCat.Sheaf.restrictHomEquivHom B.right.obj (testAlgebra T).right
    (affineBasis S) (sectionMapOnBasis G g)⟩ (by
      apply CategoryTheory.Sheaf.hom_ext
      apply TopCat.Sheaf.hom_ext _ _ (affineBasis S)
      intro U
      change (algebraSections B U.1).hom ≫
        (TopCat.Sheaf.restrictHomEquivHom B.right.obj (testAlgebra T).right
          (affineBasis S) (sectionMapOnBasis G g)).app (op U.1) = T.hom.app U.1
      rw [TopCat.Sheaf.extend_hom_app]
      change (algebraSections B U.1).hom ≫ sectionEquiv (testOpen T U) _ (liftToChart G g U) = _
      rw [← sectionEquiv_specMap, ← sectionEquiv_morphismRestrict T.hom U.1]
      congr 1
      rw [← liftToChart_base G g U, Category.assoc]
      simp [chartBase, ← U.2.isoSpec_hom])

private theorem toAlgebraMap_app {B : AlgebraSheaf S} {P T : Over S}
    (G : Gluing B P) (g : T ⟶ P) (U : S.affineOpens) :
    (toAlgebraMap G g).right.hom.app (op U.1) =
      sectionEquiv (testOpen T U) _ (liftToChart G g U) :=
  TopCat.Sheaf.extend_hom_app _ _ _ _ _

private def chartOfAlgebra {B : AlgebraSheaf S} {T : Over S} (a : B ⟶ testAlgebra T)
    (U : S.affineOpens) : (testOpen T U).toScheme ⟶ (chartDiagram B).obj U :=
  (sectionEquiv (testOpen T U) _).symm (a.right.hom.app (op U.1))

@[simp]
private theorem sectionEquiv_chartOfAlgebra {B : AlgebraSheaf S} {T : Over S}
    (a : B ⟶ testAlgebra T) (U : S.affineOpens) :
    sectionEquiv (testOpen T U) _ (chartOfAlgebra a U) = a.right.hom.app (op U.1) :=
  Equiv.apply_symm_apply _ _

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem chartOfAlgebra_base {B : AlgebraSheaf S} {T : Over S}
    (a : B ⟶ testAlgebra T) (U : S.affineOpens) :
    chartOfAlgebra a U ≫ (chartBase B).app U = T.hom ∣_ U.1 := by
  rw [← cancel_mono U.2.isoSpec.hom]
  change (chartOfAlgebra a U ≫ _) ≫ U.2.isoSpec.hom = _
  apply (sectionEquiv (testOpen T U) Γ(S, U.1)).injective
  change sectionEquiv _ _ ((chartOfAlgebra a U ≫
    (Spec.map (algebraSections B U.1).hom ≫ U.2.isoSpec.inv)) ≫ U.2.isoSpec.hom) =
    sectionEquiv _ _ ((T.hom ∣_ U.1) ≫ U.1.toSpecΓ)
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, sectionEquiv_specMap,
    sectionEquiv_chartOfAlgebra, sectionEquiv_morphismRestrict]
  exact NatTrans.congr_app
    (congrArg (fun k : S.sheaf ⟶ (testAlgebra T).right => k.hom) (Under.w a)) (op U.1)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem chartOfAlgebra_transition {B : AlgebraSheaf S} {T : Over S}
    (a : B ⟶ testAlgebra T) {U V : S.affineOpens} (i : U ⟶ V) :
    T.left.homOfLE (testOpen_mono T i.le) ≫ chartOfAlgebra a V =
      chartOfAlgebra a U ≫ (chartDiagram B).map i := by
  apply (sectionEquiv (testOpen T U) _).injective
  change sectionEquiv _ _ (T.left.homOfLE _ ≫ chartOfAlgebra a V) =
    sectionEquiv _ _ (chartOfAlgebra a U ≫ Spec.map (algebraRes B i.le))
  rw [sectionEquiv_specMap, sectionEquiv_homOfLE, sectionEquiv_chartOfAlgebra,
    sectionEquiv_chartOfAlgebra]
  exact (a.right.hom.naturality (homOfLE (show U.1 ≤ V.1 from i.le)).op).symm

private abbrev testCover (T : Over S) : T.left.OpenCover := S.directedAffineCover.pullback₁ T.hom

private def testCoverIso (T : Over S) (U : S.affineOpens) :
    (testCover T).X U ≅ (testOpen T U).toScheme :=
  pullbackRestrictIsoRestrict T.hom U.1

@[reassoc (attr := simp)]
private theorem testCoverIso_hom_ι (T : Over S) (U : S.affineOpens) :
    (testCoverIso T U).hom ≫ (testOpen T U).ι = (testCover T).f U :=
  pullbackRestrictIsoRestrict_hom_ι T.hom U.1

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem testCoverIso_transition (T : Over S) {U V : S.affineOpens} (i : U ⟶ V) :
    (testCover T).trans i ≫ (testCoverIso T V).hom =
      (testCoverIso T U).hom ≫ T.left.homOfLE (testOpen_mono T i.le) := by
  rw [← cancel_mono (testOpen T V).ι]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem testChart_transition {B : AlgebraSheaf S} {P T : Over S} (G : Gluing B P)
    (a : B ⟶ testAlgebra T) {U V : (testCover T).I₀} (i : U ⟶ V) :
    (testCover T).trans i ≫ ((testCoverIso T V).hom ≫ chartOfAlgebra a V ≫ G.ι.app V) =
      (testCoverIso T U).hom ≫ chartOfAlgebra a U ≫ G.ι.app U := by
  rw [testCoverIso_transition_assoc T i, chartOfAlgebra_transition_assoc a i]
  simp

set_option backward.isDefEq.respectTransparency false in
private def fromAlgebraMap {B : AlgebraSheaf S} {P T : Over S} (G : Gluing B P)
    (a : B ⟶ testAlgebra T) : T ⟶ P :=
  (testCover T).glueMorphismsOverOfLocallyDirected
    (fun U => (testCoverIso T U).hom ≫ chartOfAlgebra a U ≫ G.ι.app U)
    (testChart_transition G a)
    (by
      intro U
      rw [Category.assoc, Category.assoc, ← (G.isPullback U).w, chartOfAlgebra_base_assoc]
      simp)

set_option backward.isDefEq.respectTransparency false in
private theorem liftToChart_fromAlgebraMap {B : AlgebraSheaf S} {P T : Over S}
    (G : Gluing B P) (a : B ⟶ testAlgebra T) (U : S.affineOpens) :
    liftToChart G (fromAlgebraMap G a) U = chartOfAlgebra a U := by
  letI := chart_mono G U
  rw [← cancel_mono (G.ι.app U), liftToChart_ι, ← cancel_epi (testCoverIso T U).hom,
    ← Category.assoc, testCoverIso_hom_ι]
  unfold fromAlgebraMap
  exact (testCover T).map_glueMorphismsOverOfLocallyDirected_left _ (testChart_transition G a) _ U

set_option backward.isDefEq.respectTransparency false in
private theorem toAlgebraMap_fromAlgebraMap {B : AlgebraSheaf S} {P T : Over S}
    (G : Gluing B P) (a : B ⟶ testAlgebra T) : toAlgebraMap G (fromAlgebraMap G a) = a := by
  apply Under.UnderMorphism.ext
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (affineBasis S)
  intro U
  rw [toAlgebraMap_app, liftToChart_fromAlgebraMap, sectionEquiv_chartOfAlgebra]

set_option backward.isDefEq.respectTransparency false in
private theorem toAlgebraMap_injective {B : AlgebraSheaf S} {P T : Over S}
    (G : Gluing B P) : Function.Injective (toAlgebraMap (T := T) G) := by
  intro f g h
  apply Over.OverMorphism.ext
  apply (testCover T).hom_ext
  intro U
  have he := NatTrans.congr_app (congrArg (fun a : B ⟶ testAlgebra T => a.right.hom) h) (op U.1)
  rw [toAlgebraMap_app, toAlgebraMap_app] at he
  have hl := (sectionEquiv (testOpen T U) _).injective he
  simpa only [liftToChart_ι, testCoverIso_hom_ι_assoc] using
    congrArg (fun k => (testCoverIso T U).hom ≫ k ≫ G.ι.app U) hl

private def restrictTestMap {T T' : Over S} (g : T ⟶ T') (U : S.affineOpens) :
    (testOpen T U).toScheme ⟶ (testOpen T' U).toScheme :=
  g.left.resLE (testOpen T' U) (testOpen T U) (by
    change T.hom ⁻¹ᵁ U.1 ≤ g.left ⁻¹ᵁ (T'.hom ⁻¹ᵁ U.1)
    rw [← Over.w g]; rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem toAlgebraMap_comp {B : AlgebraSheaf S} {P T T' : Over S} (G : Gluing B P)
    (g : T ⟶ T') (f : T' ⟶ P) :
    toAlgebraMap G (g ≫ f) = toAlgebraMap G f ≫ testAlgebraMap g := by
  apply Under.UnderMorphism.ext
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ (affineBasis S)
  intro U
  change (toAlgebraMap G (g ≫ f)).right.hom.app (op U.1) =
    (toAlgebraMap G f).right.hom.app (op U.1) ≫ g.left.appLE _ _ _
  rw [toAlgebraMap_app, toAlgebraMap_app]
  have h : testOpen T U ≤ g.left ⁻¹ᵁ testOpen T' U := by
    change T.hom ⁻¹ᵁ U.1 ≤ g.left ⁻¹ᵁ (T'.hom ⁻¹ᵁ U.1)
    rw [← Over.w g]; rfl
  change sectionEquiv (testOpen T U) _ (liftToChart G (g ≫ f) U) =
    sectionEquiv (testOpen T' U) _ (liftToChart G f U) ≫
      g.left.appLE (testOpen T' U) (testOpen T U) h
  rw [← sectionEquiv_resLE g.left (testOpen T' U) (testOpen T U) h]
  change sectionEquiv _ _ (liftToChart G (g ≫ f) U) =
    sectionEquiv _ _ (restrictTestMap g U ≫ liftToChart G f U)
  congr 1
  letI := chart_mono G U
  rw [← cancel_mono (G.ι.app U), liftToChart_ι, Category.assoc, liftToChart_ι,
    ← Category.assoc]
  simp [restrictTestMap, Over.comp_left, Category.assoc]

theorem relativeSpectrum_represents_conditional (tensor : algebra_tensor_restriction.{u}) :
    relativeSpectrum_represents.{u} := by
  intro S B
  obtain ⟨G⟩ := relativeSpectrum_gluing_conditional tensor S B
  refine ⟨{ homEquiv := fun {T} => Equiv.ofBijective (toAlgebraMap G)
              ⟨toAlgebraMap_injective G, fun a => ⟨fromAlgebraMap G a,
                toAlgebraMap_fromAlgebraMap G a⟩⟩
            homEquiv_comp := fun f g => toAlgebraMap_comp G f g }⟩

theorem relativeSpectrum_natural_algebra_conditional :
    relativeSpectrum_natural_algebra.{u} := by
  intro S B C a rB rC
  let f := rB.homEquiv.symm (a ≫ rC.homEquiv (𝟙 _))
  refine ⟨f, ?_, ?_⟩
  · intro T g
    rw [rB.homEquiv_comp, show rB.homEquiv f = _ from rB.homEquiv.apply_symm_apply _,
      rC.homEquiv_eq g]
    change (a ≫ rC.homEquiv (𝟙 _)) ≫ testAlgebraMap g =
      a ≫ rC.homEquiv (𝟙 _) ≫ testAlgebraMap g
    exact Category.assoc _ _ _
  · intro k hk
    apply rB.homEquiv.injective
    simpa [f] using hk _ (𝟙 _)

theorem relativeSpectrum_unique_conditional : relativeSpectrum_unique.{u} := by
  intro S B P r q
  let e := r.uniqueUpToIso q
  have he : ∀ (T : Over S) (g : T ⟶ _), q.homEquiv (g ≫ e.hom) = r.homEquiv g := by
    intro T g
    rw [q.homEquiv_comp, r.homEquiv_eq g]
    congr 1
    change q.homEquiv (q.homEquiv.symm (r.homEquiv (𝟙 _))) = _
    exact q.homEquiv.apply_symm_apply _
  refine ⟨e, he, ?_⟩
  intro k hk
  apply Iso.ext
  apply q.homEquiv.injective
  simpa only [Category.id_comp] using (hk _ (𝟙 _)).trans (he _ (𝟙 _)).symm

end

end SchemeFoundations.RelativeSpectrum

universe v8_closure_80a03f3b7b648960_u0
noncomputable def _root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum» : _root_.«Specs».«SchemeFoundations».«RelativeSpectrum».«relativeSpectrumType».{v8_closure_80a03f3b7b648960_u0} :=
  @_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_conditional».{v8_closure_80a03f3b7b648960_u0}
theorem _root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_gluing» : _root_.«Specs».«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_gluing».{v8_closure_80a03f3b7b648960_u0} :=
  @_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_gluing_conditional».{v8_closure_80a03f3b7b648960_u0} (@_root_.«SchemeFoundations».«QuasiCoherentAffineTest».«algebra_tensor_restriction».{v8_closure_80a03f3b7b648960_u0})
theorem _root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_natural_algebra» : _root_.«Specs».«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_natural_algebra».{v8_closure_80a03f3b7b648960_u0} :=
  @_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_natural_algebra_conditional».{v8_closure_80a03f3b7b648960_u0}
theorem _root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_represents» : _root_.«Specs».«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_represents».{v8_closure_80a03f3b7b648960_u0} :=
  @_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_represents_conditional».{v8_closure_80a03f3b7b648960_u0} (@_root_.«SchemeFoundations».«QuasiCoherentAffineTest».«algebra_tensor_restriction».{v8_closure_80a03f3b7b648960_u0})
theorem _root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_unique» : _root_.«Specs».«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_unique».{v8_closure_80a03f3b7b648960_u0} :=
  @_root_.«SchemeFoundations».«RelativeSpectrum».«relativeSpectrum_unique_conditional».{v8_closure_80a03f3b7b648960_u0}
