import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZFlat
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ZCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatHigherImageBaseChange
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Category
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open Specs.SchemeFoundations.HigherImageBaseChangeMap
open LinearAlgebraicGroups.Specs.ArithmeticCohomologyBaseChange
open Specs.GeoVolumeTwo.ZFlat (Canonical)
universe u
noncomputable section
namespace GeoVolumeTwo.ZFlat

set_option backward.isDefEq.respectTransparency false

theorem flat : Specs.GeoVolumeTwo.ZFlat.flat.{u} := by
  intro A B _ _ φ hφ X _ _ F hF q
  obtain ⟨e, he⟩ := SchemeFoundations.SeparatedCohomologyLocalization.flatBaseChange
    φ hφ X F hF q
  let L := ModuleCat.extendScalars.{u,u,u} φ
  let i := (sectionCohomologyIso X.hom q).app F
  let j := (sectionCohomologyIso ((changeBase φ).obj X).hom q).app (fibreSheaf φ X F)
  refine ⟨L.mapIso i.symm ≪≫ e ≪≫ j, ?_⟩
  have h : L.map i.hom ≫ (L.mapIso i.symm ≪≫ e ≪≫ j).hom ≫ j.inv = e.hom := by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, assoc, Iso.hom_inv_id,
      comp_id, ← L.map_comp_assoc, L.map_id, id_comp]
  unfold Canonical
  erw [h]
  exact he

theorem field : Specs.GeoVolumeTwo.ZFlat.field.{u} := by
  intro k R _ _ _
  exact flat _ ((RingHom.flat_algebraMap_iff).2 (inferInstance : Module.Flat k R))

theorem relative : Specs.GeoVolumeTwo.ZFlat.relative.{u} := by
  refine ⟨SchemeFoundations.FlatHigherImageBaseChange.flatBaseChange, ?_⟩
  intro X Y S T a f b g h q F G v
  exact SchemeFoundations.HigherImageBaseChangeMap.naturality h q v

theorem affineIdentification : Specs.GeoVolumeTwo.ZFlat.affineIdentification.{u} :=
  GeoVolumeTwo.ZCoh.localization.2.1

section Maps
open LinearAlgebraicGroups.FlatCohomology
open HomologicalComplex
open private homology_of_lifts_eq restrictHomology_natural sectionsPushforwardComplex_natural from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

set_option maxHeartbeats 1200000 in
private lemma maps_commute {A B : Type u} [CommRing A] [CommRing B]
    {X : OverRing A} {Y : OverRing B} (φ : A →+* B) (a : Y.left ⟶ X.left) [Flat a]
    (w : a ≫ X.hom = Y.hom ≫ Spec.map (CommRingCat.ofHom φ))
    {F G : X.left.Modules} {H K : Y.left.Modules}
    (v : F ⟶ G) (t : H ⟶ K) (s : F ⟶ (Scheme.Modules.pushforward a).obj H)
    (r : G ⟶ (Scheme.Modules.pushforward a).obj K)
    (hs : v ≫ r = s ≫ (Scheme.Modules.pushforward a).map t)
    (q : ℕ) {m n} (hm : IsCohomologyMap φ a w s q m) (hn : IsCohomologyMap φ a w r q n) :
    (LinearAlgebraicGroups.FlatCohomology.cohomology X q).map v ≫ n =
      m ≫ (restrict φ).map ((LinearAlgebraicGroups.FlatCohomology.cohomology Y q).map t) := by
  let P := Scheme.Modules.pushforward a
  let : P.PreservesInjectiveObjects := flatPushforwardPreservesInjectives a
  let I := injectiveResolution F
  let J := injectiveResolution G
  let U := injectiveResolution H
  let V := injectiveResolution K
  let x := InjectiveResolution.desc v J I
  let y := InjectiveResolution.desc t V U
  have hx : I.ι.f 0 ≫ x.f 0 = v ≫ J.ι.f 0 := by simp [x]
  have hy : U.ι.f 0 ≫ y.f 0 = t ≫ V.ι.f 0 := by simp [y]
  obtain ⟨l, hl⟩ := (hm I U).1
  obtain ⟨k, hk⟩ := (hn J V).1
  have h₁ : IsLift a (v ≫ r) I V (x ≫ k) := by
    change I.ι.f 0 ≫ x.f 0 ≫ k.f 0 = _
    rw [← assoc, hx, assoc, hk, assoc]
  have h₂ : IsLift a (v ≫ r) I V (l ≫ (onCochains P).map y) := by
    change I.ι.f 0 ≫ l.f 0 ≫ P.map (y.f 0) = _
    rw [← assoc, hl, assoc, ← P.map_comp, hy, hs, assoc, P.map_comp]
  have h := homology_of_lifts_eq φ a w (v ≫ r) I V q h₁ h₂
  have hL : sectionsLift φ a w (l ≫ (onCochains P).map y) =
      sectionsLift φ a w l ≫ (onCochains (restrict φ)).map ((onCochains (sections Y)).map y) := by
    simp only [sectionsLift, Functor.map_comp, assoc]
    rw [sectionsPushforwardComplex_natural φ a w]
  have hK : sectionsLift φ a w (x ≫ k) =
      (onCochains (sections X)).map x ≫ sectionsLift φ a w k := by
    simp only [sectionsLift, Functor.map_comp, assoc]
  rw [hK, hL, homologyMap_comp, homologyMap_comp] at h
  have hv := InjectiveResolution.isoRightDerivedObj_hom_naturality v I J x hx (sections X) q
  have ht := InjectiveResolution.isoRightDerivedObj_inv_naturality t U V y hy (sections Y) q
  rw [(hn J V).2 k hk, (hm I U).2 l hl]
  erw [← assoc, hv, assoc, reassoc_of% h, reassoc_of% restrictHomology_natural φ
    ((onCochains (sections Y)).map y) q]
  simp only [assoc, ← (restrict φ).map_comp]
  erw [ht]
  rfl

end Maps

set_option maxHeartbeats 1500000 in
theorem natural : Specs.GeoVolumeTwo.ZFlat.natural.{u} := by
  intro A B _ _ φ hφ X F G v q e d he hd
  let Y := (changeBase φ).obj X
  let a := fibreProjection φ X
  have hg : Flat (Spec.map (CommRingCat.ofHom φ)) := Flat.SpecMap_iff.mpr hφ
  let : Flat a := MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback X.hom (Spec.map (CommRingCat.ofHom φ))).flip hg
  let t := (modulePullback a).map v
  let L := ModuleCat.extendScalars.{u,u,u} φ
  let E := ModuleCat.extendRestrictScalarsAdj φ
  let i := sectionCohomologyIso X.hom q
  let j := sectionCohomologyIso Y.hom q
  have h : L.map (i.hom.app F) ≫ (L.map ((baseCohomology X.hom ⊤ q).map v) ≫ d.hom) ≫
      j.inv.app _ = L.map (i.hom.app F) ≫
      (e.hom ≫ (baseCohomology Y.hom ⊤ q).map t) ≫ j.inv.app _ := by
    simp only [assoc]
    erw [← L.map_comp_assoc, ← i.hom.naturality, L.map_comp, assoc, j.inv.naturality]
    rw [← assoc e.hom, ← assoc (L.map (i.hom.app F))]
    apply (E.homEquiv _ _).injective
    rw [E.homEquiv_naturality_left, E.homEquiv_naturality_right]
    exact maps_commute φ a (fibreProjection_over φ X) v t
      (fibreCoefficientMap φ X F) (fibreCoefficientMap φ X G)
      ((Scheme.Modules.pullbackPushforwardAdjunction a).unit.naturality v) q
      (fun I J => ⟨(he I J).1, fun l hl => (he I J).2 l hl⟩)
      (fun I J => ⟨(hd I J).1, fun l hl => (hd I J).2 l hl⟩)
  exact (cancel_mono (j.inv.app _)).mp ((cancel_epi (L.map (i.hom.app F))).mp h)

section Pasting
open Specs.SchemeFoundations.DerivedBaseChangePasting (mergePushforward)
open Specs.SchemeFoundations.DerivedSchemeSections (derivedPushforwardValue)
open AdvancedHomologicalAlgebra.CechToCohomology (natRightDerivedIso)
open private edge_merge from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.HigherImageBaseChangeMap

attribute [local instance] HasDerivedCategory.standard

/- Homology of a composite of two maps into derived pushforwards.
This step is independent of the geometry of the squares. -/
set_option maxHeartbeats 800000 in
private lemma edge_comp {S T U : Scheme.{u}} (g : T ⟶ S) (i : U ⟶ T)
    {D : DerivedCategory.Plus S.Modules} {E : DerivedCategory.Plus T.Modules}
    {K L : DerivedCategory.Plus U.Modules}
    (x : D ⟶ (derivedPushforwardValue g).obj E)
    (y : E ⟶ (derivedPushforwardValue i).obj K) (z : K ⟶ L) (n : ℤ) :
    let H := DerivedCategory.Plus.homologyFunctor S.Modules n
    let J := DerivedCategory.Plus.homologyFunctor T.Modules n
    let R := DerivedCategory.Plus.homologyFunctor U.Modules n
    let G := Scheme.Modules.pushforward g
    let I := Scheme.Modules.pushforward i
    let P := Scheme.Modules.pushforward (i ≫ g)
    H.map (x ≫ (derivedPushforwardValue g).map y ≫ (mergePushforward i g).hom.app K ≫
      (derivedPushforwardValue (i ≫ g)).map z) ≫ (edge P n).app L =
    H.map x ≫ (edge G n).app E ≫ G.map (J.map y ≫ (edge I n).app K) ≫
      (Scheme.Modules.pushforwardComp i g).hom.app (R.obj K) ≫ P.map (R.map z) := by
  intro H J R G I P
  have hz : H.map ((derivedPushforwardValue (i ≫ g)).map z) ≫ (edge P n).app L =
      (edge P n).app K ≫ P.map (R.map z) := (edge P n).naturality z
  have hy : H.map ((derivedPushforwardValue g).map y) ≫
      (edge G n).app ((derivedPushforwardValue i).obj K) =
      (edge G n).app E ≫ G.map (J.map y) := (edge G n).naturality y
  simp only [H.map_comp, assoc, hz, G.map_comp]
  erw [reassoc_of% edge_merge i g K n, reassoc_of% hy]

set_option maxHeartbeats 1600000 in
theorem compatibility : Specs.GeoVolumeTwo.ZFlat.compatibility.{u} := by
  intro X Y Z S T U a f b g c d i p r h k hp hr w q F
  subst p r
  let N := (modulePullback a).obj F
  let M := (modulePullback c).obj N
  let v := (Scheme.Modules.pullbackComp c a).hom.app F
  let B := Scheme.Modules.pushforward b
  let D := Scheme.Modules.pushforward d
  let G := Scheme.Modules.pushforward g
  let I := Scheme.Modules.pushforward i
  let P := Scheme.Modules.pushforward (i ≫ g)
  let R := DerivedCategory.Plus.homologyFunctor U.Modules (q : ℤ)
  let z := (derivedPushforwardValue d).map ((DerivedCategory.Plus.singleFunctor Z.Modules 0).map v)
  have hpaste := SchemeFoundations.DerivedBaseChangePasting.pastingCommutative h k w F
  change derivedComparison h F ≫ (derivedPushforwardValue g).map (derivedComparison k N) ≫
    (mergePushforward i g).hom.app _ ≫ (derivedPushforwardValue (i ≫ g)).map z =
    derivedComparison w F at hpaste
  have hc := edge_comp g i (derivedComparison h F) (derivedComparison k N) z (q : ℤ)
  dsimp only at hc
  have hv : R.map z ≫ (natRightDerivedIso D q).hom.app _ =
      (natRightDerivedIso D q).hom.app M ≫ (D.rightDerived q).map v :=
    (natRightDerivedIso D q).hom.naturality v
  have ht := (Scheme.Modules.pushforwardComp i g).hom.naturality
    ((natRightDerivedIso D q).hom.app M)
  change G.map (I.map _) ≫ _ = _ ≫ P.map _ at ht
  have hvid : (Scheme.Modules.pullbackCongr (rfl : c ≫ a = c ≫ a)).hom.app F =
      𝟙 _ := rfl
  rw [hvid, comp_id]
  simp only [eqToHom_refl, NatTrans.id_app, id_comp]
  unfold unadjointed
  simp only [assoc]
  erw [← hpaste, reassoc_of% hc]
  erw [← G.map_comp_assoc, Iso.hom_inv_id_app_assoc]
  simp only [G.map_comp, assoc]
  erw [reassoc_of% ht, ← P.map_comp, ← P.map_comp, hv]
  rfl

end Pasting
end GeoVolumeTwo.ZFlat
