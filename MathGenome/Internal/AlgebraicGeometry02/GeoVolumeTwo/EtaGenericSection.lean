import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaNormalRecovery
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaGenericSection
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaFormalCover
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.RingTheory.Etale.Pi

open AlgebraicGeometry CategoryTheory Limits IsLocalRing AdvCommAlg
open scoped TensorProduct nonZeroDivisors
universe u
noncomputable section
namespace GeoVolumeTwo.EtaGenericSection
open EtaPuncturedSections EtaFormalCover EtaNormalRecovery
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

lemma transport {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) (h : Etale Y.hom) : Etale X.hom := by
  rw [← Over.w e.hom]
  infer_instance

/-- A flat morphism induces a faithfully flat map on the local rings at each point. -/
lemma descend {S T : Scheme.{u}} (Y : Over S) (c : T ⟶ S) [Flat c]
    (h : Etale (structureMap Y c)) (p : T) :
    Etale (structureMap Y (S.fromSpecStalk (c p))) := by
  let g := Spec.map (c.stalkMap p)
  have hf : (c.stalkMap p).hom.FaithfullyFlat := by
    algebraize [(c.stalkMap p).hom]
    exact @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap c p) (c.toLRSHom.prop p)
  obtain ⟨hf,hs⟩ := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hf
  have : Flat g := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hf
  have : Surjective g := (surjective_iff g).mpr hs
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @Etale)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := g)
    ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have e := (baseChangeComp g (S.fromSpecStalk (c p))).symm.app Y ≪≫
    (eqToIso (by rw [show g ≫ S.fromSpecStalk (c p) = T.fromSpecStalk p ≫ c from
      Scheme.SpecMap_stalkMap_fromSpecStalk c]) :
      (baseChange (g ≫ S.fromSpecStalk (c p))).obj Y ≅
      (baseChange (T.fromSpecStalk p ≫ c)).obj Y) ≪≫
    (baseChangeComp (T.fromSpecStalk p) c).app Y
  exact transport e (MorphismProperty.pullback_snd _ _ h)

lemma recoveredOpen {D A : Type u} [CommRing D] [IsLocalRing D] [CommRing A]
    (f : D →+* A) (h : Recovered f) :
    IsIso (sp f ⁻¹ᵁ punctured D).ι.appTop := by
  have e : sp f ⁻¹ᵁ punctured D =
      ⨆ d : maximalIdeal D, PrimeSpectrum.basicOpen (f d) := by
    apply TopologicalSpace.Opens.ext
    apply Set.ext
    intro p
    change (PrimeSpectrum.comap f p ≠ closedPoint D) ↔ (p : PrimeSpectrum A) ∈ (⨆ d : maximalIdeal D, PrimeSpectrum.basicOpen (f d))
    rw [TopologicalSpace.Opens.mem_iSup]
    change _ ↔ ∃ d : maximalIdeal D, d.val ∉ (PrimeSpectrum.comap f p).asIdeal
    have hl := IsLocalRing.le_maximalIdeal
      (PrimeSpectrum.comap f p).isPrime.ne_top
    constructor
    · intro hn
      by_contra! he
      exact hn (PrimeSpectrum.ext (le_antisymm hl (fun d hd => he ⟨d,hd⟩)))
    · rintro ⟨d,hd⟩ he
      rw [he] at hd
      exact hd d.property
  suffices ∀ U : (Spec (.of A)).Opens, fullSections A U → IsIso U.ι.appTop by
    rw [e]
    exact this _ h
  intro U hu
  rw [Scheme.Opens.ι_appTop, ConcreteCategory.isIso_iff_bijective]
  have htop := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv
  rw [← Function.Bijective.of_comp_iff _ htop]
  change fullSections A (U.ι ''ᵁ ⊤)
  simpa using hu

/-- Recover an isomorphism over an affine base from its restriction by taking global sections. -/
lemma extendIso {S : Scheme.{u}} [IsAffine S] (X Y : Over S)
    [IsAffine X.left] [IsAffine Y.left] (W : S.Opens)
    [IsIso (projection X W.ι).appTop] [IsIso (projection Y W.ι).appTop]
    (e : (baseChange W.ι).obj X ≅ (baseChange W.ι).obj Y) :
    Nonempty (X ≅ Y) := by
  let a := (Over.forget _).mapIso e
  let b := asIso (projection Y W.ι).appTop ≪≫ asIso a.hom.appTop ≪≫
    (asIso (projection X W.ι).appTop).symm
  have hb : Y.hom.appTop ≫ b.hom = X.hom.appTop := by
    have he : a.hom ≫ projection Y W.ι ≫ Y.hom = projection X W.ι ≫ X.hom := by
      unfold projection
      rw [pullback.condition, pullback.condition, ← Category.assoc,
        show a.hom ≫ pullback.snd Y.hom W.ι = pullback.snd X.hom W.ι from Over.w e.hom]
    have hh := congrArg Scheme.Hom.appTop he
    simp only [Scheme.Hom.comp_appTop] at hh
    simp only [b,Iso.trans_hom,asIso_hom,Iso.symm_hom,asIso_inv]
    simp only [← Category.assoc] at hh ⊢
    rw [hh, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  refine ⟨Over.isoMk (X.left.isoSpec ≪≫ Scheme.Spec.mapIso b.op ≪≫ Y.left.isoSpec.symm) ?_⟩
  rw [← cancel_mono S.toSpecΓ, Category.assoc, Scheme.toSpecΓ_naturality,
    Scheme.toSpecΓ_naturality]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Scheme.isoSpec, asIso_hom,
    asIso_inv, IsIso.inv_hom_id_assoc]
  change X.left.toSpecΓ ≫ Spec.map b.hom ≫ Spec.map Y.hom.appTop = _
  rw [← Spec.map_comp, hb]

lemma projectionIso {S : Scheme.{u}} (X : Over S) (W : S.Opens)
    (h : IsIso (X.hom ⁻¹ᵁ W).ι.appTop) : IsIso (projection X W.ι).appTop := by
  unfold projection
  rw [← pullbackRestrictIsoRestrict_hom_ι, Scheme.Hom.comp_appTop]
  infer_instance

lemma compareRecovered {S : Scheme.{u}} (X Y : Over S) (e : X ≅ Y) (W : S.Opens)
    (h : IsIso (projection X W.ι).appTop) : IsIso (projection Y W.ι).appTop := by
  have eq : projection Y W.ι = ((baseChange W.ι).map e.inv).left ≫
      projection X W.ι ≫ e.hom.left := by simp [projection,baseChange]
  rw [eq, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  infer_instance

lemma finiteSp (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] [Module.Finite R A] :
    IsFinite (sp (algebraMap R A)) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

lemma etaleSheets (R I : Type u) [CommRing R] [Finite I] :
    Etale (sheets R I).hom :=
  (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (inferInstance : Algebra.Etale R (I → R)))

lemma tubeEtale {D B : Type u} [CommRing D] [IsLocalRing D] [CommRing B] [Algebra D B]
    (c : B →ₐ[D] PowerSeries D) (Y : SchemeOverRing B)
    (h : Etale (structureMap Y (sp (algebraMap D B) ⁻¹ᵁ punctured D).ι)) :
    Etale (structureMap ((baseChange (sp c.toRingHom)).obj Y) (tube D).ι) := by
  let W := sp (algebraMap D B) ⁻¹ᵁ punctured D
  have le : tube D ≤ sp c.toRingHom ⁻¹ᵁ W := by
    unfold W
    rw [← Scheme.Hom.comp_preimage, sp, sp, ← Spec.map_comp]
    have e : CommRingCat.ofHom (algebraMap D B) ≫ CommRingCat.ofHom c.toRingHom =
        CommRingCat.ofHom (PowerSeries.C (R := D)) := by
      ext x : 2
      exact c.commutes x
    rw [e]
    exact le_rfl
  let g := (sp c.toRingHom).resLE W (tube D) le
  have eq : (tube D).ι ≫ sp c.toRingHom = g ≫ W.ι :=
    (Scheme.Hom.resLE_comp_ι _ le).symm
  exact transport ((baseChangeComp (tube D).ι (sp c.toRingHom)).symm.app Y ≪≫
    eqToIso (congrArg (fun f => (baseChange f).obj Y) eq) ≪≫
    (baseChangeComp g W.ι).app Y) (MorphismProperty.pullback_snd _ _ h)

/-- Identify the preimage of the tube on the affine tensor product model. -/
lemma tensorRecovered {D B N : Type u} [CommRing D] [IsLocalRing D] [CommRing B]
    [Algebra D B] [CommRing N] [Algebra B N] (c : B →ₐ[D] PowerSeries D)
    (h : letI := c.toRingHom.toAlgebra
         Recovered ((algebraMap N (N ⊗[B] PowerSeries D)).comp
          ((algebraMap B N).comp (algebraMap D B)))) :
    IsIso (projection ((baseChange (sp c.toRingHom)).obj
      (Over.mk (sp (algebraMap B N)))) (tube D).ι).appTop := by
  let := c.toRingHom.toAlgebra
  let i : PowerSeries D →+* N ⊗[B] PowerSeries D := Algebra.TensorProduct.includeRight.toRingHom
  have sq := isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_tensorProduct B N (PowerSeries D))
  let Z := Over.mk (sp i)
  let Y := Over.mk (sp (algebraMap B N))
  let e : Z ≅ (baseChange (sp c.toRingHom)).obj Y :=
    Over.isoMk sq.isoPullback sq.isoPullback_hom_snd
  apply compareRecovered _ _ e
  apply projectionIso
  change IsIso (sp i ⁻¹ᵁ sp (PowerSeries.C (R := D)) ⁻¹ᵁ punctured D).ι.appTop
  rw [← Scheme.Hom.comp_preimage, show sp i ≫ sp PowerSeries.C =
    sp ((algebraMap N (N ⊗[B] PowerSeries D)).comp
          ((algebraMap B N).comp (algebraMap D B))) from ?_]
  · exact recoveredOpen _ h
  unfold sp
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (congrArg i (c.commutes x).symm).trans
    (congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of (N ⊗[B] PowerSeries D) =>
      f (algebraMap D B x)) (CommRingCat.isPushout_tensorProduct B N (PowerSeries D)).w.symm)

/-- On the generic fibre of U the iterated pullback used in the splitting
hypothesis is the pullback of the original cover along the given section. -/
def genericSectionIso {D B : Type u} [CommRing D] [IsDomain D] [IsLocalRing D]
    [CommRing B] [Algebra D B] (r : B →ₐ[D] D) (c : B →ₐ[D] PowerSeries D)
    (hr : PowerSeries.constantCoeff.comp c.toRingHom = r.toRingHom)
    (Y : SchemeOverRing B) :
    let k := sp (algebraMap D (FractionRing D))
    (genericZero D).obj ((baseChange (sp c.toRingHom)).obj Y) ≅
      (baseChange (pullback.snd (punctured D).ι k ≫ k ≫ sp r.toRingHom)).obj Y := by
  let k := sp (algebraMap D (FractionRing D))
  let j := pullback.fst (punctured D).ι k
  have w : j ≫ zero D ≫ (tube D).ι ≫ sp c.toRingHom =
      pullback.snd (punctured D).ι k ≫ k ≫ sp r.toRingHom := by
    have e : zero D ≫ (tube D).ι = (punctured D).ι ≫ sp PowerSeries.constantCoeff :=
      Scheme.Hom.resLE_comp_ι _ _
    rw [← Category.assoc (zero D), e, Category.assoc (punctured D).ι,
      show sp PowerSeries.constantCoeff ≫ sp c.toRingHom = sp r.toRingHom by
        unfold sp
        rw [← Spec.map_comp, ← hr]
        rfl]
    exact pullback.condition_assoc _
  exact (baseChange j).mapIso ((baseChange (zero D)).mapIso
      ((baseChangeComp (tube D).ι (sp c.toRingHom)).symm.app Y)) ≪≫
    (baseChange j).mapIso ((baseChangeComp (zero D) ((tube D).ι ≫ sp c.toRingHom)).symm.app Y) ≪≫
    (baseChangeComp j (zero D ≫ (tube D).ι ≫ sp c.toRingHom)).symm.app Y ≪≫
    eqToIso (congrArg (fun f => (baseChange f).obj Y) w)

lemma zeroSplit (D : Type u) [CommRing D] [IsLocalRing D] [IsDomain D]
    [IsIntegrallyClosed D] [IsNoetherianRing D] (hd : 2 ≤ ringKrullDim D)
    (X Y : Over (punctured D).toScheme)
    [IsFinite X.hom] [Etale X.hom] [IsFinite Y.hom] [Etale Y.hom]
    (e : let j := pullback.fst (punctured D).ι (sp (algebraMap D (FractionRing D)))
         (baseChange j).obj X ≅ (baseChange j).obj Y) : Nonempty (X ≅ Y) := by
  have hn : maximalIdeal D ≠ ⊥ := by
    intro h
    rw [← maximalIdeal_height_eq_ringKrullDim, h, Ideal.height_bot] at hd
    norm_num at hd
  have : Nonempty (punctured D).toScheme := by
    refine ⟨⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum D), ?_⟩⟩
    exact fun h => hn (congrArg PrimeSpectrum.asIdeal h.symm)
  have := isIntegral_of_isOpenImmersion (punctured D).ι
  let j := pullback.fst (punctured D).ι (sp (algebraMap D (FractionRing D)))
  have : IsIso j.fromNormalization := EtaNormalCover.genericClosed D (punctured D).ι
    (fun x => (EtaNormalCover.smoothLocal D _ (punctured D).ι x).1)
  have : IsFinite (Scheme.Etale.mk X.hom).hom := inferInstanceAs (IsFinite X.hom)
  have : IsFinite (Scheme.Etale.mk Y.hom).hom := inferInstanceAs (IsFinite Y.hom)
  obtain ⟨b,-⟩ := EtaNormalCover.descendIso j (Scheme.Etale.mk X.hom)
    (Scheme.Etale.mk Y.hom) (MorphismProperty.Over.isoMk
      ((Over.forget _).mapIso e) (Over.w e.hom))
  exact ⟨(Scheme.Etale.forget _).mapIso b⟩

lemma formalSplit (D : Type u) [CommRing D] [IsLocalRing D] [IsDomain D]
    [IsIntegrallyClosed D] [IsNoetherianRing D] (hd : 2 ≤ ringKrullDim D)
    (dep : 2 ≤ Depth.depth D D)
    (X Y : SchemeOverRing (PowerSeries D))
    [IsFinite X.hom] [IsFinite Y.hom]
    [Etale (structureMap X (tube D).ι)] [Etale (structureMap Y (tube D).ι)]
    [IsIso (projection X (tube D).ι).appTop] [IsIso (projection Y (tube D).ι).appTop]
    (e : (genericZero D).obj X ≅ (genericZero D).obj Y) : Nonempty (X ≅ Y) := by
  let A := (baseChange (tube D).ι).obj X
  let B := (baseChange (tube D).ι).obj Y
  have : IsFinite A.hom := MorphismProperty.pullback_snd _ _ (inferInstance : IsFinite X.hom)
  have : IsFinite B.hom := MorphismProperty.pullback_snd _ _ (inferInstance : IsFinite Y.hom)
  obtain ⟨fa,ea,⟨a⟩⟩ := fromZero D dep A
  obtain ⟨fb,eb,⟨b⟩⟩ := fromZero D dep B
  obtain ⟨i⟩ := zeroSplit D hd ((baseChange (zero D)).obj A) ((baseChange (zero D)).obj B) e
  have : IsAffine X.left := isAffine_of_isAffineHom X.hom
  have : IsAffine Y.left := isAffine_of_isAffineHom Y.hom
  exact extendIso X Y (tube D) (a ≪≫ (baseChange (project D)).mapIso i ≪≫ b.symm)

lemma sheetsRecovered (D I : Type u) [CommRing D] [IsDomain D] [IsIntegrallyClosed D]
    [IsNoetherianRing D] [IsLocalRing D] [Finite I] (hd : 2 ≤ ringKrullDim D)
    [Module.Flat D (PowerSeries D)] :
    IsIso (projection (sheets (PowerSeries D) I) (tube D).ι).appTop := by
  have : Module.Flat D (I → PowerSeries D) :=
    Module.Flat.trans D (PowerSeries D) (I → PowerSeries D)
  apply projectionIso
  change IsIso (sp (algebraMap (PowerSeries D) (I → PowerSeries D)) ⁻¹ᵁ
    sp (PowerSeries.C (R := D)) ⁻¹ᵁ punctured D).ι.appTop
  rw [← Scheme.Hom.comp_preimage, sp, sp, ← Spec.map_comp]
  apply recoveredOpen (algebraMap D (I → PowerSeries D))
  exact allFlat D D hd ((RegDepth.normal_iff_integrallyClosed D).mpr inferInstance)
    (fun d h => mem_nonZeroDivisors_of_ne_zero h) (I → PowerSeries D)

set_option maxHeartbeats 1800000 in
theorem split : Specs.GeoVolumeTwo.EtaGenericSection.split.{u} := by
  intro D B C _ _ _ _ _ _ _ _ _ _ _ _ _ hd hc r c _ hf P hp q Y X W he I fi hs
  let N := integralClosure B C
  have fn : Module.Finite B N := EtaNormalCover.Chart.finite hc
  have fy : IsFinite Y.hom := finiteSp B N
  have fx : IsFinite X.hom := MorphismProperty.pullback_snd _ _ fy
  have ex : Etale (structureMap X (tube D).ι) := tubeEtale c Y he
  let Z := sheets (PowerSeries D) I
  have fz : IsFinite Z.hom := finiteSp (PowerSeries D) (I → PowerSeries D)
  have ez : Etale Z.hom := etaleSheets _ _
  have ez' : Etale (structureMap Z (tube D).ι) := MorphismProperty.pullback_snd _ _ ez
  let := c.toRingHom.toAlgebra
  have : Module.Flat B (PowerSeries D) := hf
  have : IsScalarTower D B (PowerSeries D) := IsScalarTower.of_algebraMap_eq
    (fun x => (c.commutes x).symm)
  have : Module.Flat D (PowerSeries D) := Module.Flat.trans D B _
  have rx : IsIso (projection X (tube D).ι).appTop :=
    tensorRecovered (N := N) c ((recovery D B C hd hc).2.2 (PowerSeries D))
  have rz : IsIso (projection Z (tube D).ι).appTop := sheetsRecovered D I hd
  have dep : 2 ≤ Depth.depth D D := by
    have hb := RegDepth.depth_bound D
    rw [min_eq_left hd] at hb
    exact WithBot.coe_le_coe.mp hb
  obtain ⟨e⟩ := formalSplit D hd dep X Z hs.some
  have : Flat (sp c.toRingHom) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hf
  exact ⟨⟨e⟩, descend Y (sp c.toRingHom) (transport e ez) ⟨P,hp⟩⟩

end GeoVolumeTwo.EtaGenericSection
