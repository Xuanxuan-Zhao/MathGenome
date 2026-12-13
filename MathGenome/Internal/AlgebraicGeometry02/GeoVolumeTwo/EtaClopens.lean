import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaClopens
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaHenselStages
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.FormalFunctions
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ProperCoh
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGeometricConnectedness
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SteinFactorization
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite IsLocalRing
open Specs.SchemeFoundations.FormalFunctions
open GeoVolumeTwo.EtaHenselStages GeoVolumeTwo.Approximation
universe u
noncomputable section
namespace GeoVolumeTwo.EtaClopens
set_option backward.isDefEq.respectTransparency false
open private indicator indicator_idempotent indicator_germ thickeningIndicator
  thickeningIndicator_one thickening_clopen globalBaseMap_eq from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperGeometricConnectedness
open private finiteSections from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SteinFactorization

lemma basicClopen {X : Scheme.{u}} (b : Γ(X, ⊤)) (hb : IsIdempotentElem b) :
    IsClopen (X.basicOpen b : Set X) := by
  refine ⟨isOpen_compl_iff.mp ?_, (X.basicOpen b).isOpen⟩
  have e : (X.basicOpen b : Set X)ᶜ = X.basicOpen (1 - b) := by
    ext x
    simp only [Set.mem_compl_iff, SetLike.mem_coe, Scheme.mem_basicOpen_top]
    let g := (X.presheaf.Γgerm x).hom
    change ¬ IsUnit (g b) ↔ IsUnit (g (1 - b))
    rw [map_sub, map_one]
    by_cases h : IsUnit (g b)
    · have eq := (IsIdempotentElem.iff_eq_one_of_isUnit h).mp (hb.map g)
      simp [eq]
    · exact iff_of_true h ((isUnit_or_isUnit_one_sub_self _).resolve_left h)
  rw [e]
  exact (X.basicOpen _).isOpen

def Extends {X Y : Scheme.{u}} (i : X ⟶ Y) : Prop :=
  ∀ s : Set X, IsClopen s → ∃ t : Set Y, IsClopen t ∧ i ⁻¹' t = s

lemma finiteGlobal {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] : (globalBaseMap f).hom.Finite := by
  rw [globalBaseMap_eq]
  have h : f.appTop.hom.Finite := finiteSections f ⊤ (isAffineOpen_top _)
  exact h.comp (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso A).inv).2)

lemma liftOne (A : Type u) [CommRing A] [HenselianLocalRing A]
    (B : Type u) [CommRing B] (g : A →+* B) (hg : g.Finite)
    (J : Ideal B) (h : J = (maximalIdeal A).map g)
    (a : B ⧸ J ^ 1) (ha : IsIdempotentElem a) :
    ∃ b : B, IsIdempotentElem b ∧ Ideal.Quotient.mk (J ^ 1) b = a := by
  revert a
  let L (K : Ideal B) := ∀ a : B ⧸ K, IsIdempotentElem a → ∃ b : B, IsIdempotentElem b ∧ Ideal.Quotient.mk K b = a
  change L (J ^ 1)
  rw [pow_one,h]
  intro a ha
  let := g.toAlgebra
  have : Module.Finite A B := hg
  exact (EtaHensel.idempotents A B a ha).exists

set_option maxHeartbeats 800000 in
lemma noetherian (A : Type u) [CommRing A] [HenselianLocalRing A] [IsNoetherianRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f] :
    Extends (pullback.fst f (closed A)) := by
  classical
  let I : Ideal (CommRingCat.of A) := maximalIdeal A
  suffices h : Extends (thickeningι f I 1) by
    let L (K : Ideal (CommRingCat.of A)) := Extends (pullback.fst f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk K))))
    change L (I ^ 1) at h
    rw [pow_one] at h
    exact h
  intro s hs
  obtain ⟨e, he⟩ := FormalFunctions.formalFunctionsRing f I
  let z := thickeningIndicator f I hs
  have hid : IsIdempotentElem z := by
    apply Subtype.ext
    funext m
    exact indicator_idempotent _ (thickening_clopen f I hs m)
  let J := I.map (globalBaseMap f).hom
  let ev : structureLimit f I →+* (Γ(X, ⊤) ⧸ J ^ 1) :=
    (AdicCompletion.evalₐ J 1).toRingHom.comp e.symm.toRingHom
  obtain ⟨b,hb,h⟩ := liftOne A _ _ (finiteGlobal f) J rfl (ev z) (hid.map ev)
  have h' := he (e.symm z) 1 b h.symm
  rw [RingEquiv.apply_symm_apply] at h'
  have heq : (thickeningι f I 1).appTop b = indicator _ hs :=
    h'.symm.trans (thickeningIndicator_one f I hs)
  refine ⟨_,basicClopen b hb,?_⟩
  change ((thickeningι f I 1 ⁻¹ᵁ X.basicOpen b) : Set _) = s
  rw [Scheme.preimage_basicOpen_top,heq]
  ext x
  rw [SetLike.mem_coe,Scheme.mem_basicOpen_top]
  change IsUnit ((thickening f I 1).presheaf.Γgerm x (indicator _ hs)) ↔ _
  rw [indicator_germ]
  split <;> simp_all only [isUnit_one, not_isUnit_zero, iff_self]

open GeoVolumeTwo.Limits

lemma relativeOpen {I : Type u} [Category.{u} I] [IsCofiltered I] (D : I ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)]
    (c : Cone D) (hc : IsLimit c) {i : I} (P : Over (D.obj i))
    {U : Scheme.{u}} [CompactSpace U] (u : U ⟶ c.pt) (a : U ⟶ P.left)
    (ha : IsPullback a u P.hom (c.π.app i)) (s : Set U) (hs : IsClopen s) :
    ∃ (j : Over i) (r : U ⟶ (GeoVolumeTwo.Limits.stages D P).obj j),
      IsPullback r u (structureMap P (D.map j.hom)) (c.π.app j.left) ∧
      r ≫ projection P (D.map j.hom) = a ∧
      ∃ V : ((GeoVolumeTwo.Limits.stages D P).obj j).Opens, r ⁻¹' (V : Set _) = s := by
  let e := ha.isoPullback
  let S : (stageCone D c P).pt.Opens := ⟨_,hs.2.preimage e.inv.continuous⟩
  have : CompactSpace (pullback (C := Scheme) P.hom (c.π.app i)) :=
    (e.hom.homeomorph).compactSpace
  obtain ⟨j,V,_,hv⟩ := exists_preimage_eq _ _ (stageLimit D c P hc) S
    (hs.1.preimage e.inv.continuous).isCompact
  let p := (stageCone D c P).π.app j
  refine ⟨j,e.hom ≫ p,?_,?_,V,?_⟩
  · refine (stageSquare D c P j).of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [p]) ?_ (by simp) (by simp)
    change pullback.snd _ _ ≫ 𝟙 _ = e.inv ≫ u
    rw [Category.comp_id,Iso.eq_inv_comp]
    exact ha.isoPullback_hom_snd
  · rw [Category.assoc,show p ≫ projection P (D.map j.hom) = pullback.fst _ _ from
      pullback.lift_fst _ _ _]
    exact ha.isoPullback_hom_fst
  · change e.hom ⁻¹' (p ⁻¹ᵁ V).carrier = s
    rw [show p ⁻¹ᵁ V = S from hv]
    change (e.hom ≫ e.inv) ⁻¹' s = s
    rw [Iso.hom_inv_id]
    rfl

variable {A : Type u} [CommRing A] [HenselianLocalRing A]

lemma fieldClopen (D : System A) (i : Finset A) {U V : Scheme.{u}} [CompactSpace U]
    (u : U ⟶ Spec (.of (ResidueField A)))
    (v : V ⟶ Spec (.of (ResidueField (D.obj i).B)))
    (a : U ⟶ V) (ha : IsPullback a u v (sp (ResidueField.map (D.obj i).leg)))
    (s : Set U) (hs : IsClopen s) :
    ∃ (j : Finset A) (h : i ≤ j)
      (r : U ⟶ pullback v (sp (ResidueField.map (D.map h)))),
      IsPullback r u (pullback.snd _ _) (sp (ResidueField.map (D.obj j).leg)) ∧
      r ≫ pullback.fst _ _ = a ∧ ∃ t, IsClopen t ∧ r ⁻¹' t = s := by
  let B := D.fields.op ⋙ Scheme.Spec
  let c := Scheme.Spec.mapCone D.fieldCone.op
  have hc : IsLimit c := isLimitOfPreserves Scheme.Spec D.fieldColimit.op
  have (j : (Finset A)ᵒᵖ) : IsAffine (B.obj j) := by
    change IsAffine (Spec (.of (ResidueField (D.obj j.unop).B)))
    infer_instance
  let P : Over (B.obj (op i)) := Over.mk v
  obtain ⟨j,r,hr,er,T,hT⟩ := relativeOpen B c hc P u a ha s hs
  refine ⟨j.left.unop,leOfHom j.hom.unop,r,hr,er,T.carrier,⟨?_,T.isOpen⟩,hT⟩
  let b := sp (ResidueField.map (D.obj j.left.unop).leg)
  obtain ⟨hd,hsu⟩ := fieldMap (K := ResidueField A) (L := ResidueField (D.obj j.left.unop).B) b
  have : Flat r := MorphismProperty.of_isPullback (P := @Flat) hr.flip hd
  have : Surjective r := MorphismProperty.of_isPullback (P := @Surjective) hr.flip hsu
  have : QuasiCompact r := MorphismProperty.of_isPullback (P := @QuasiCompact) hr.flip
    (show QuasiCompact b from inferInstance)
  change r ⁻¹' T.carrier = s at hT
  rw [← (Flat.isQuotientMap_of_surjective r).isClosed_preimage,hT]
  exact hs.1

set_option maxHeartbeats 1000000 in
lemma fromModel (D : System A) (i : Finset A) {Y Z : Scheme.{u}}
    (u : Y ⟶ Spec (.of A)) [IsProper u]
    (v : Z ⟶ Spec (D.obj i).B) [IsProper v]
    (q : Y ⟶ Z) (hq : IsPullback q u v (sp (D.obj i).leg)) :
    Extends (pullback.fst u (closed A)) := by
  intro s hs
  have : CompactSpace (pullback (C := Scheme) u (closed A)) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.snd u (closed A))
  let B := (D.obj i).B
  obtain ⟨a,ea,ha⟩ := closedSquare (D.obj i).leg hq
  obtain ⟨j,h,r,hr,er,T,hT,eT⟩ := fieldClopen D i (pullback.snd u (closed A))
    (pullback.snd v (closed B)) a ha s hs
  let C := (D.obj j).B
  let w := pullback.snd v (sp (D.map h))
  have hw : IsProper w := by unfold w; infer_instance
  have H : IsPullback (pullback.fst v (sp (D.map h))) w v (sp (D.map h)) :=
    IsPullback.of_hasPullback _ _
  have e : sp (D.obj j).leg ≫ sp (D.map h) = sp (D.obj i).leg := by
    unfold sp
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (D.comm h))
  let k := H.lift q (u ≫ sp (D.obj j).leg) (by rw [Category.assoc,e,hq.w])
  obtain ⟨t,et,ht⟩ := closedSquare (D.map h) H
  obtain ⟨hr',ert⟩ := transportFiber ht hr
  have ec := fiberCompatibility (k := k) (H.lift_fst _ _ _) (H.lift_snd _ _ _) H
    (r := r ≫ ht.isoPullback.inv) (by rw [← et,← Category.assoc,ert,er,ea]) hr'.w
  obtain ⟨W,hW,eW⟩ := noetherian C w _ (hT.preimage ht.isoPullback.hom.continuous)
  refine ⟨_,hW.preimage k.continuous,?_⟩
  change (pullback.fst u (closed A) ≫ k) ⁻¹' W = s
  rw [← ec]
  change (r ≫ ht.isoPullback.inv) ⁻¹' (pullback.fst w (closed C) ⁻¹' W) = s
  rw [eW]
  change ((r ≫ ht.isoPullback.inv) ≫ ht.isoPullback.hom) ⁻¹' T = s
  rw [Category.assoc,Iso.inv_hom_id,Category.comp_id,eT]

lemma reflectsInclusion {Y : Scheme.{u}} (u : Y ⟶ Spec (.of A)) [IsProper u]
    {s t : Set Y} (hs : IsClopen s) (ht : IsClopen t)
    (h : pullback.fst u (closed A) ⁻¹' s ⊆ pullback.fst u (closed A) ⁻¹' t) :
    s ⊆ t := by
  intro x hx
  by_contra hn
  have hc := u.isClosedMap (s \ t) (hs.1.inter ht.2.isClosed_compl)
  obtain ⟨y,hy,ey⟩ := (specializes_closedPoint (u x)).mem_closed hc
    (show u x ∈ u '' (s \ t) from ⟨x,⟨hx,hn⟩,rfl⟩)
  have hy' : y ∈ Set.range (pullback.fst u (closed A)) := by
    rw [Scheme.Pullback.range_fst]
    exact ⟨closedPoint (ResidueField A),(comap_closedPoint (residue A)).trans ey.symm⟩
  obtain ⟨z,rfl⟩ := hy'
  exact hy.2 (h (a := z) hy.1)

theorem restriction : Specs.GeoVolumeTwo.EtaClopens.restriction.{u} := by
  intro A _ _ Y f _ _
  have : IsProper (line A).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
  let u := f ≫ (line A).hom
  have : IsProper u := by unfold u; infer_instance
  constructor
  · intro s t e
    have eq : pullback.fst u (closed A) ⁻¹' (s : Set Y) =
        pullback.fst u (closed A) ⁻¹' (t : Set Y) :=
      congrArg (fun V : Clopens (special (D := A) f) => V.carrier) e
    exact Clopens.ext (Set.Subset.antisymm (reflectsInclusion u s.isClopen t.isClopen eq.le)
      (reflectsInclusion u t.isClopen s.isClopen eq.ge))
  · intro s
    obtain ⟨D⟩ := EtaHenselStages.stages A
    obtain ⟨i,Z,g,l,q,hg,_,hl,hq⟩ := models A D f
    have : IsProper (line (D.obj i).B).hom := SchemeFoundations.ProperProjectiveSpace.isProper _ 1
    obtain ⟨t,ht,et⟩ := fromModel D i u (g ≫ (line (D.obj i).B).hom) q
      (hq.paste_vert hl) _ s.isClopen
    exact ⟨⟨t,ht⟩,Clopens.ext et⟩

end GeoVolumeTwo.EtaClopens
