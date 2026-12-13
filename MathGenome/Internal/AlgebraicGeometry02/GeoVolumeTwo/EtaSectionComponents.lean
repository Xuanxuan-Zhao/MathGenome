import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSectionComponents
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaComponentField
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaGenericIntegral
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaSmoothNormal
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open CommRingCat TensorProduct
universe u
noncomputable section
namespace GeoVolumeTwo.EtaSectionComponents
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X S Y T : Scheme.{u}}

lemma section_apply {f : X ⟶ S} {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) (z : S) :
    f (s z) = z := by rw [← Scheme.Hom.comp_apply, hs]; rfl

def liftSec {f : X ⟶ S} {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) (g : T ⟶ S) :
    T ⟶ pullback f g :=
  pullback.lift (g ≫ s) (𝟙 _) (by simp [hs])

lemma fiberEq {f : X ⟶ S} {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) (z : S)
    (a : f.fiber z) (ha : f.fiberι z a = s z) :
    f.fiberι z ⁻¹' sectionComponents f s = connectedComponent a := by
  have h (x : f.fiber z) : f (f.fiberι z x) = z :=
    (f.range_fiberι z).le ⟨x,rfl⟩
  have e : f.fiberι z ⁻¹' sectionComponents f s =
      f.fiberι z ⁻¹' connectedComponentIn (f ⁻¹' {z}) (s z) := by
    ext x
    simp only [sectionComponents, Set.mem_preimage, Set.mem_ofPred_eq, h]
  rw [e]
  apply Set.Subset.antisymm
  · apply IsPreconnected.subset_connectedComponent _ (by
      rw [Set.mem_preimage, ha]
      exact mem_connectedComponentIn (show s z ∈ f ⁻¹' {z} from section_apply hs z))
    rw [← (f.fiberι z).isEmbedding.isInducing.isPreconnected_image,
      Set.image_preimage_eq_of_subset (by rw [f.range_fiberι]; exact connectedComponentIn_subset ..)]
    exact isPreconnected_connectedComponentIn
  · rw [← Set.image_subset_iff]
    apply (isPreconnected_connectedComponent.image _ (f.fiberι z).continuous.continuousOn
      ).subset_connectedComponentIn ⟨a,mem_connectedComponent,ha⟩
    exact Set.image_subset_iff.mpr fun x _ => h x

lemma fiberData {f : X ⟶ S} [IsAffineHom f] [Smooth f] {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) (z : S) :
    ∃ U : (f.fiber z).Opens, (U : Set (f.fiber z)) = f.fiberι z ⁻¹' sectionComponents f s ∧
      IsClosed (U : Set (f.fiber z)) ∧ GeometricallyIntegral (U.ι ≫ f.fiberToSpecResidueField z) := by
  let t : Spec (S.residueField z) ⟶ f.fiber z := liftSec hs (S.fromSpecResidueField z)
  have ht : t ≫ f.fiberToSpecResidueField z = 𝟙 _ := pullback.lift_snd ..
  have ha : f.fiberι z (t (IsLocalRing.closedPoint (S.residueField z))) = s z := by
    rw [← Scheme.Hom.comp_apply, show t ≫ f.fiberι z = _ from pullback.lift_fst ..]
    simp
  have : Smooth (Over.mk (f.fiberToSpecResidueField z)).hom := by
    change Smooth (pullback.snd f _)
    infer_instance
  have : IsAffine (Over.mk (f.fiberToSpecResidueField z)).left := inferInstanceAs (IsAffine (f.fiber z))
  obtain ⟨U,hU,hc,_,hi,_⟩ := EtaComponentField.component
    (k := S.residueField z) (Over.mk (f.fiberToSpecResidueField z)) t ht
  exact ⟨U, hU.trans (fiberEq hs z _ ha).symm, hc, hi⟩

lemma fieldData {f : X ⟶ S} [IsAffineHom f] [Smooth f] {s : S ⟶ X} (hs : s ≫ f = 𝟙 _)
    {K : Type u} [Field K] {p : Y ⟶ X} {q : Y ⟶ Spec (.of K)} {g : Spec (.of K) ⟶ S}
    (h : IsPullback p q f g) :
    ∃ V : Y.Opens, (V : Set Y) = p ⁻¹' sectionComponents f s ∧
      IsClosed (V : Set Y) ∧ IsIntegral V.toScheme := by
  obtain ⟨⟨z,r⟩,rfl⟩ := (Scheme.SpecToEquivOfField K S).symm.surjective g
  change IsPullback p q f (Spec.map r ≫ S.fromSpecResidueField z) at h
  let l : Y ⟶ f.fiber z := pullback.lift p (q ≫ Spec.map r) (by rw [Category.assoc, h.w])
  have e : l ≫ f.fiberι z = p := pullback.lift_fst ..
  have hl : IsPullback l q (f.fiberToSpecResidueField z) (Spec.map r) :=
    .of_right (by change IsPullback (l ≫ f.fiberι z) q f _; rw [e]; exact h) (pullback.lift_snd ..)
      (.of_hasPullback f (S.fromSpecResidueField z))
  obtain ⟨U,hU,hc,hi⟩ := fiberData hs z
  refine ⟨l ⁻¹ᵁ U, ?_, hc.preimage l.continuous,
    hi.geometrically_isIntegral (Spec.map r) _ _ ((isPullback_morphismRestrict l U).paste_vert hl)⟩
  change l ⁻¹' (U : Set _) = _
  rw [hU, ← Set.preimage_comp, ← e]
  rfl

lemma section_mem {f : X ⟶ S} {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) (z : S) :
    s z ∈ sectionComponents f s := by
  simp only [sectionComponents, Set.mem_ofPred_eq, section_apply hs]
  exact mem_connectedComponentIn (section_apply hs z)

lemma base_change {f : X ⟶ S} [IsAffineHom f] [Smooth f] {s : S ⟶ X} (hs : s ≫ f = 𝟙 _)
    {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (h : IsPullback p q f g)
    {t : T ⟶ Y} (ht : t ≫ q = 𝟙 _) (he : t ≫ p = g ≫ s) :
    p ⁻¹' sectionComponents f s = sectionComponents q t := by
  ext y
  let z := q y
  let a := (q.fiberHomeo z).symm ⟨t z, section_apply ht z⟩
  have ha : q.fiberι z a = t z := q.fiberι_fiberHomeo_symm .. 
  obtain ⟨V,hV,hc,hi⟩ := fieldData (Y := q.fiber z) (p := q.fiberι z ≫ p) hs
    ((IsPullback.of_hasPullback q (T.fromSpecResidueField z)).paste_horiz h)
  have hm : a ∈ (V : Set (q.fiber z)) := by
    rw [hV]
    change p (q.fiberι z a) ∈ sectionComponents f s
    rw [ha, ← Scheme.Hom.comp_apply, he]
    exact section_mem hs _
  have hv : (V : Set (q.fiber z)) = connectedComponent a :=
    Set.Subset.antisymm ((isConnected_iff_connectedSpace.mpr
      (inferInstance : ConnectedSpace V.toScheme)).subset_connectedComponent hm)
      ((show IsClopen (V : Set (q.fiber z)) from ⟨hc,V.isOpen⟩).connectedComponent_subset hm)
  rw [← q.fiberι_asFiber y]
  change q.asFiber y ∈ (q.fiberι z ≫ p) ⁻¹' sectionComponents f s ↔
    q.asFiber y ∈ q.fiberι z ⁻¹' sectionComponents q t
  rw [← hV, hv, fiberEq ht z a ha]

lemma geometric {f : X ⟶ S} [IsAffineHom f] [Smooth f] {s : S ⟶ X} (hs : s ≫ f = 𝟙 _)
    (U : X.Opens) (hu : (U : Set X) = sectionComponents f s) :
    GeometricallyConnected (U.ι ≫ f) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ g => ?_⟩
  obtain ⟨V,hV,_,hi⟩ := fieldData hs (.of_hasPullback f g)
  have e : V = pullback.fst f g ⁻¹ᵁ U := by
    ext x
    exact Set.ext_iff.mp (hV.trans (congrArg (Set.preimage _) hu.symm)) x
  subst V
  have h := (isPullback_morphismRestrict (pullback.fst f g) U).paste_vert
    (IsPullback.of_hasPullback f g)
  exact h.isoPullback.hom.homeomorph.connectedSpace_iff.mp inferInstance




variable {R A : Type u} [CommRing R] [CommRing A]
abbrev π (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] :=
  Spec.map (ofHom (algebraMap R A))

lemma affineModel [IsAffine X] (f : X ⟶ Spec (.of R)) [Smooth f] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (_ : Algebra.Smooth R A)
      (e : X ≅ Spec (.of A)), e.hom ≫ π R A = f := by
  let r := Spec.preimage (X.isoSpec.inv ≫ f)
  let := r.hom.toAlgebra
  have e : π R Γ(X, ⊤) = X.isoSpec.inv ≫ f := Spec.map_preimage _
  have h : Smooth (Spec.map (ofHom (algebraMap R Γ(X, ⊤)))) := by
    rw [show Spec.map _ = _ from e]; infer_instance
  exact ⟨Γ(X, ⊤), inferInstance, inferInstance,
    RingHom.smooth_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h), X.isoSpec,
    by rw [e]; simp⟩

lemma specSmooth [Algebra R A] [Algebra.Smooth R A] : Smooth (π R A) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)

lemma affinePair [IsAffine X] {W : Set X} (hW : IsOpen W) {x y : X} (hx : x ∈ W) (hy : y ∈ W) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ y ∈ U ∧ (U : Set X) ⊆ W := by
  obtain ⟨I,hI⟩ := (Scheme.eq_zeroLocus_of_isClosed_of_isAffine X _).mp hW.isClosed_compl
  rw [← X.toSpecΓ_preimage_zeroLocus] at hI
  have hn (z : X) (hz : z ∈ W) : ¬ I ≤ (X.toSpecΓ z).asIdeal :=
    fun h => (show z ∈ Wᶜ by rw [hI]; exact h) hz
  obtain ⟨a,ha,h⟩ := Set.not_subset.mp (mt Ideal.subset_union.mp (not_or.mpr ⟨hn x hx,hn y hy⟩))
  refine ⟨X.basicOpen a, (isAffineOpen_top X).basicOpen a, ?_, ?_, ?_⟩
  · rw [← Scheme.toSpecΓ_preimage_basicOpen]
    exact fun e => h (.inl e)
  · rw [← Scheme.toSpecΓ_preimage_basicOpen]
    exact fun e => h (.inr e)
  · rw [← Scheme.toSpecΓ_preimage_basicOpen]
    intro z hz
    by_contra hz'
    have hm : z ∈ Wᶜ := hz'
    rw [hI] at hm
    exact hz (hm ha)


def η (R : Type u) [CommRing R] [IsDomain R] : Spec (.of R) := (⟨⊥, inferInstance⟩ : PrimeSpectrum R)

lemma map_eta [IsDomain R] [IsDomain A] (r : R →+* A) (hr : Function.Injective r) :
    Spec.map (ofHom r) (η A) = η R :=
  PrimeSpectrum.ext (Ideal.comap_bot_of_injective r hr)

lemma map_field [IsDomain R] (K : Type u) [Field K] [Algebra R K]
    (h : Function.Injective (algebraMap R K)) (x : Spec (.of K)) :
    π R K x = η R := by
  rw [Subsingleton.elim x (η K)]
  exact map_eta _ h

lemma fieldIso [Algebra R A] {f : X ⟶ Spec (.of R)} (e : X ≅ Spec (.of A))
    (he : e.hom ≫ π R A = f) (K : Type u) [Field K] [Algebra R K] :
    IsIntegral (pullback f (π R K)) ↔ IsDomain (K ⊗[R] A) := by
  have h : IsPullback e.hom f (π R A) (𝟙 _) := .of_horiz_isIso ⟨by simp [he]⟩
  have p := (IsPullback.of_hasPullback f (π R K)).paste_horiz h
  rw [Category.comp_id] at p
  let i := p.isoPullback ≪≫ pullbackSymmetry _ _ ≪≫ pullbackSpecIso R K A
  rw [← affine_isIntegral_iff (.of (K ⊗[R] A))]
  exact ⟨fun _ => IsIntegral.of_isIso i.hom, fun _ => IsIntegral.of_isIso i.inv⟩

lemma shrink [IsDomain R] [IsNoetherianRing R] [IsAffine X]
    (f : X ⟶ Spec (.of R)) [Smooth f]
    (h : ∀ (K : Type u) [Field K] [Algebra R K], Function.Injective (algebraMap R K) →
      IsIntegral (pullback f (π R K))) :
    ∃ W : Set (Spec (.of R)), IsOpen W ∧ η R ∈ W ∧
      ∀ z ∈ W, _root_.IsPreconnected (f ⁻¹' {z}) := by
  obtain ⟨A,_,_,_,e,he⟩ := affineModel f
  obtain ⟨r,hr,hg⟩ := EtaGenericIntegral.genericIntegral R A
    fun K _ _ hK => (fieldIso e he K).mp (h K hK)
  refine ⟨(PrimeSpectrum.basicOpen r : Set (PrimeSpectrum R)), PrimeSpectrum.isOpen_basicOpen,
    hr, fun z hz => ?_⟩
  let p : Ideal R := PrimeSpectrum.asIdeal z
  have : p.IsPrime := PrimeSpectrum.isPrime z
  let K := p.ResidueField
  have hm : algebraMap R K r ≠ 0 := by
    rw [Ne, Ideal.algebraMap_residueField_eq_zero]
    exact hz
  have := (fieldIso e he K).mpr (hg K hm)
  have hconn := isConnected_range (pullback.fst f (π R K)).continuous
  have hrange : Set.range (π R K) = {z} := by
    rw [Set.range_eq_singleton_iff]
    intro x
    rw [Subsingleton.elim x (η K)]
    apply PrimeSpectrum.ext
    exact (RingHom.ker_eq_comap_bot _).symm.trans (Ideal.ker_algebraMap_residueField p)
  rw [Scheme.Pullback.range_fst, hrange] at hconn
  exact hconn.2


lemma genericOpen [IsDomain R] [IsNoetherianRing R] [IsAffine X]
    {f : X ⟶ Spec (.of R)} [Smooth f] {s t : Spec (.of R) ⟶ X}
    (hs : s ≫ f = 𝟙 _) (ht : t ≫ f = 𝟙 _) (h : t (η R) ∈ sectionComponents f s) :
    ∃ W : Set (Spec (.of R)), IsOpen W ∧ η R ∈ W ∧ W ⊆ t ⁻¹' sectionComponents f s := by
  obtain ⟨V,hV,_,_⟩ := fiberData hs (η R)
  obtain ⟨O,ho,he⟩ := (f.fiberι (η R)).isEmbedding.isInducing.isOpen_iff.mp V.isOpen
  have iffO (x : X) (hx : f x = η R) : x ∈ O ↔ x ∈ sectionComponents f s := by
    obtain ⟨y,rfl⟩ := (f.range_fiberι (η R)).ge (show x ∈ f ⁻¹' {η R} from hx)
    exact Set.ext_iff.mp (he.trans hV) y
  obtain ⟨U,hu,us,ut,uo⟩ := affinePair ho
    ((iffO _ (section_apply hs _)).mpr (section_mem hs _))
    ((iffO _ (section_apply ht _)).mpr h)
  have : IsAffine U.toScheme := hu
  have hg (K : Type u) [Field K] [Algebra R K] (hk : Function.Injective (algebraMap R K)) :
      IsIntegral (pullback (U.ι ≫ f) (π R K)) := by
    let g := π R K
    let p := pullback.fst f g
    obtain ⟨L,hl,_,hi⟩ := fieldData hs (.of_hasPullback f g)
    have le : p ⁻¹ᵁ U ≤ L := by
      intro x hx
      rw [← SetLike.mem_coe, hl]
      apply (iffO (p x) _).mp (uo hx)
      rw [← Scheme.Hom.comp_apply, show p ≫ f = _ from pullback.condition]
      exact map_field K hk _
    have : Nonempty (p ⁻¹ᵁ U).toScheme := by
      let a := liftSec hs g (η K)
      refine ⟨⟨a, show p a ∈ U from ?_⟩⟩
      dsimp only [a]
      rw [← Scheme.Hom.comp_apply, show liftSec hs g ≫ p = g ≫ s from pullback.lift_fst ..,
        Scheme.Hom.comp_apply, show g (η K) = η R from map_field K hk _]
      exact us
    have := isIntegral_of_isOpenImmersion ((pullback f g).homOfLE le)
    exact IsIntegral.of_isIso ((isPullback_morphismRestrict p U).paste_vert
      (.of_hasPullback f g)).isoPullback.hom
  obtain ⟨W,hw,hwη,hconn⟩ := shrink (U.ι ≫ f) hg
  refine ⟨W ∩ s ⁻¹' (U : Set X) ∩ t ⁻¹' (U : Set X),
    (hw.inter (U.isOpen.preimage s.continuous)).inter (U.isOpen.preimage t.continuous),
    ⟨⟨hwη,us⟩,ut⟩, ?_⟩
  rintro z ⟨⟨hz,hz₁⟩,hz₂⟩
  simp only [Set.mem_preimage, sectionComponents, Set.mem_ofPred_eq, section_apply ht]
  apply ((hconn z hz).image U.ι U.ι.continuous.continuousOn).subset_connectedComponentIn
    ⟨⟨s z,hz₁⟩,section_apply hs z,rfl⟩ _
    ⟨⟨t z,hz₂⟩,section_apply ht z,rfl⟩
  rintro _ ⟨a,ha,rfl⟩
  exact ha


lemma normalGeneric [IsDomain R] [IsIntegrallyClosed R] [IsAffine X]
    (f : X ⟶ Spec (.of R)) [Smooth f] {x y : X}
    (hx : f x = η R) (hy : f y = η R) (h : y ∈ connectedComponent x) :
    y ∈ connectedComponentIn (f ⁻¹' {η R}) x := by
  obtain ⟨A,_,_,_,e,he⟩ := affineModel f
  let K := FractionRing R
  let p := π A (A ⊗[R] K)
  have hr : Set.range p = (π R A) ⁻¹' {η R} := by
    have hp : (pullbackSpecIso R A K).inv ≫ pullback.fst (π R A) (π R K) = p :=
      pullbackSpecIso_inv_fst ..
    rw [← hp, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (show Set.range (pullbackSpecIso R A K).inv = Set.univ from (pullbackSpecIso R A K).inv.homeomorph.surjective.range_eq), Set.image_univ,
      Scheme.Pullback.range_fst, Set.range_eq_singleton_iff.mpr
        (map_field K (IsFractionRing.injective R K))]
  have hxy : e.hom y ∈ connectedComponent (e.hom x) :=
    e.hom.continuous.image_connectedComponent_subset x ⟨y,h,rfl⟩
  obtain ⟨a,ha⟩ := (EtaSmoothNormal.connected_components R A).mapsTo
    (Set.mem_range_self (e.hom x))
  have hc : _root_.IsPreconnected (p ⁻¹' connectedComponent (e.hom x)) := by
    rw [show p ⁻¹' connectedComponent (e.hom x) = connectedComponent a from ha.symm]
    exact isPreconnected_connectedComponent
  have hm (z : X) (hz : f z = η R) (hz' : e.hom z ∈ connectedComponent (e.hom x)) :
      z ∈ (p ≫ e.inv) '' (p ⁻¹' connectedComponent (e.hom x)) := by
    obtain ⟨w,hw⟩ := hr.ge (show e.hom z ∈ π R A ⁻¹' {η R} by
      rw [Set.mem_preimage, ← Scheme.Hom.comp_apply, he, hz]; rfl)
    refine ⟨w, show p w ∈ _ from hw.symm ▸ hz', ?_⟩
    rw [Scheme.Hom.comp_apply, hw, ← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl
  apply (hc.image _ (p ≫ e.inv).continuous.continuousOn).subset_connectedComponentIn
    (hm x hx mem_connectedComponent) _ (hm y hy hxy)
  rintro _ ⟨w,_,rfl⟩
  have he' : e.inv ≫ f = π R A := by rw [← he]; simp
  rw [Set.mem_preimage, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, he']
  exact hr.le ⟨w,rfl⟩

lemma normalSections [IsDomain R] [IsIntegrallyClosed R] [IsAffine X]
    {f : X ⟶ Spec (.of R)} [Smooth f] {s t : Spec (.of R) ⟶ X}
    (hs : s ≫ f = 𝟙 _) (ht : t ≫ f = 𝟙 _) {z : Spec (.of R)}
    (h : t z ∈ sectionComponents f s) : t (η R) ∈ sectionComponents f s := by
  simp only [sectionComponents, Set.mem_ofPred_eq, section_apply ht] at h ⊢
  apply normalGeneric f (section_apply hs _) (section_apply ht _)
  have hm : t z ∈ connectedComponent (s z) :=
    isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn (show s z ∈ f ⁻¹' {z} from section_apply hs z)) h
  rw [connectedComponent_eq ((isConnected_range s.continuous).subset_connectedComponent
    (Set.mem_range_self (η R)) (Set.mem_range_self z)), connectedComponent_eq hm]
  exact (isConnected_range t.continuous).subset_connectedComponent
    (Set.mem_range_self z) (Set.mem_range_self _)


lemma lift_mem {f : X ⟶ S} [IsAffineHom f] [Smooth f] {s t : S ⟶ X}
    (hs : s ≫ f = 𝟙 _) (ht : t ≫ f = 𝟙 _) (g : T ⟶ S) (z : T) :
    liftSec ht g z ∈ sectionComponents (pullback.snd f g) (liftSec hs g) ↔
      t (g z) ∈ sectionComponents f s := by
  rw [← base_change hs (.of_hasPullback f g)
    (show liftSec hs g ≫ pullback.snd f g = _ from pullback.lift_snd ..)
    (pullback.lift_fst ..), Set.mem_preimage, ← Scheme.Hom.comp_apply,
    show liftSec ht g ≫ pullback.fst f g = g ≫ t from pullback.lift_fst ..]
  rfl

lemma genericSections [IsDomain R] [IsAffine X]
    {f : X ⟶ Spec (.of R)} [Smooth f] {s t : Spec (.of R) ⟶ X}
    (hs : s ≫ f = 𝟙 _) (ht : t ≫ f = 𝟙 _) {z : Spec (.of R)}
    (h : t z ∈ sectionComponents f s) : t (η R) ∈ sectionComponents f s := by
  let N := integralClosure R (FractionRing R)
  have : IsIntegrallyClosed N := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing R)
  have hinj : Function.Injective (algebraMap R N) := by
    intro a b hab
    apply IsFractionRing.injective R (FractionRing R)
    exact congrArg (fun x : N => x.val) hab
  have hle : Ideal.under R (⊥ : Ideal N) ≤ PrimeSpectrum.asIdeal z :=
    (Ideal.comap_bot_of_injective _ hinj).le.trans bot_le
  obtain ⟨Q,_,hp,he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral _ _ hle
  let w : Spec (.of N) := (⟨Q,hp⟩ : PrimeSpectrum N)
  have hw : π R N w = z := PrimeSpectrum.ext he
  have hm := (lift_mem hs ht (π R N) w).mpr (hw.symm ▸ h)
  have h' := normalSections (f := pullback.snd f (π R N)) (s := liftSec hs (π R N))
    (t := liftSec ht (π R N)) (pullback.lift_snd ..) (pullback.lift_snd ..) hm
  have := (lift_mem hs ht (π R N) (η N)).mp h'
  rwa [show π R N (η N) = η R from map_eta _ hinj] at this

variable {f : X ⟶ S}

lemma openCriterion {α : Type u} [TopologicalSpace α] [NoetherianSpace α]
    (U : Set α) (h : ∀ Z : Set α, IsClosed Z → IsIrreducible Z → (Z ∩ U).Nonempty →
      ∃ C : Set α, IsClosed C ∧ C ⊂ Z ∧ Z \ U ⊆ C) : IsOpen U := by
  suffices ∀ Z : Closeds α, IsClosed ((Z : Set α) \ U) by
    apply isClosed_compl_iff.mp
    rw [show Uᶜ = ((⊤ : Closeds α) : Set α) \ U by ext; simp]
    exact this ⊤
  intro Z
  apply wellFounded_lt.induction Z; clear Z
  intro Z ih
  by_cases hn : ((Z : Set α) ∩ U).Nonempty
  · by_cases hi : IsPreirreducible (Z : Set α)
    · obtain ⟨C,hc,hl,hs⟩ := h Z Z.isClosed ⟨hn.mono Set.inter_subset_left,hi⟩ hn
      rw [show (Z : Set α) \ U = C \ U from Set.Subset.antisymm
        (fun _ a => ⟨hs a,a.2⟩) (Set.sdiff_subset_sdiff_left hl.1)]
      exact ih ⟨C,hc⟩ ⟨hl.1,hl.2⟩
    · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at hi
      obtain ⟨A,B,ha,hb,hab,na,nb⟩ := hi
      lift A to Closeds α using ha
      lift B to Closeds α using hb
      have e : (Z ⊓ A) ⊔ (Z ⊓ B) = Z := by rw [← inf_sup_left]; exact inf_eq_left.mpr hab
      have hh := (ih (Z ⊓ A) (inf_lt_left.mpr (show ¬ Z ≤ A from na))).union (ih (Z ⊓ B) (inf_lt_left.mpr (show ¬ Z ≤ B from nb)))
      rwa [← Set.union_sdiff_distrib, ← Closeds.coe_sup, e] at hh
  · rw [show (Z : Set α) \ U = Z from Set.Subset.antisymm Set.sdiff_subset (fun x hx => ⟨hx,fun h => hn ⟨x,hx,h⟩⟩)]
    exact Z.isClosed

lemma testDomain [IsAffine X] [IsAffineHom f] [Smooth f] {s : S ⟶ X} (hs : s ≫ f = 𝟙 _)
    [IsDomain R] [IsNoetherianRing R] (a : Spec (.of R) ⟶ X)
    (h : (a ⁻¹' sectionComponents f s).Nonempty) :
    ∃ W : Set (Spec (.of R)), IsOpen W ∧ (W.Nonempty) ∧ W ⊆ a ⁻¹' sectionComponents f s := by
  let g := a ≫ f
  let t := pullback.lift a (𝟙 _) (by simp [g] : a ≫ f = 𝟙 _ ≫ g)
  have ht : t ≫ pullback.snd f g = 𝟙 _ := pullback.lift_snd ..
  have hl : liftSec hs g ≫ pullback.snd f g = 𝟙 _ := pullback.lift_snd ..
  have e (z : Spec (.of R)) : t z ∈ sectionComponents (pullback.snd f g) (liftSec hs g) ↔
      a z ∈ sectionComponents f s := by
    rw [← base_change hs (.of_hasPullback f g) hl (pullback.lift_fst ..),
      Set.mem_preimage, ← Scheme.Hom.comp_apply, show t ≫ pullback.fst f g = a from pullback.lift_fst ..]
  obtain ⟨z,hz⟩ := h
  obtain ⟨W,ho,hm,hw⟩ := genericOpen hl ht (genericSections hl ht ((e z).mpr hz))
  exact ⟨W,ho,⟨_,hm⟩,fun x hx => (e x).mp (hw hx)⟩


lemma noethOpen [IsAffine X] [IsLocallyNoetherian X] [IsAffineHom f] [Smooth f]
    {s : S ⟶ X} (hs : s ≫ f = 𝟙 _) : IsOpen (sectionComponents f s) := by
  let B := Γ(X, ⊤)
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian ⟨⊤,isAffineOpen_top X⟩
  let U := X.isoSpec.inv ⁻¹' sectionComponents f s
  suffices IsOpen U from X.isoSpec.inv.homeomorph.isQuotientMap.isOpen_preimage.mp this
  have : NoetherianSpace (Spec (.of B)) := inferInstance
  apply openCriterion
  intro Z hz hi hn
  let p := hi.genericPoint
  let I : Ideal B := PrimeSpectrum.asIdeal p
  have : I.IsPrime := PrimeSpectrum.isPrime p
  let D := B ⧸ I
  let b := Spec.map (ofHom (Ideal.Quotient.mk I))
  have hr : Set.range b = Z := by
    rw [← (hi.isGenericPoint_genericPoint hz).def]
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) =
      closure ({p} : Set (PrimeSpectrum B))
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      PrimeSpectrum.closure_singleton]
  have hb : Topology.IsClosedEmbedding b :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  obtain ⟨x,hx,hx'⟩ := hn
  obtain ⟨y,rfl⟩ := hr.ge hx
  obtain ⟨W,hw,⟨z,hz⟩,hw'⟩ := testDomain hs (b ≫ X.isoSpec.inv) ⟨y,hx'⟩
  refine ⟨b '' Wᶜ, hb.isClosedMap _ hw.isClosed_compl,
    ⟨(Set.image_subset_range _ _).trans hr.le, fun h => ?_⟩, ?_⟩
  · obtain ⟨a,ha,he⟩ := h (hr.le (Set.mem_range_self z))
    exact ha (hb.injective he ▸ hz)
  · rintro x ⟨hx,hx'⟩
    obtain ⟨a,rfl⟩ := hr.ge hx
    exact ⟨a,fun ha => hx' (hw' ha),rfl⟩


/-- Use the diagonal as universal section. This avoids descending a chosen
section along the ring approximation. -/
lemma diagonalOpen [IsAffine X] [IsAffine S] [IsLocallyNoetherian S] [Smooth f]
    {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (h : IsPullback p q f g)
    {s : T ⟶ Y} (hs : s ≫ q = 𝟙 _) : IsOpen (sectionComponents q s) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsLocallyNoetherian (pullback f f) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd f f)
  let a := s ≫ p
  have ha : a ≫ f = g := by unfold a; rw [Category.assoc,h.w,← Category.assoc,hs,Category.id_comp]
  let l := pullback.lift p (q ≫ a) (by rw [Category.assoc, ha,h.w] : p ≫ f = (q ≫ a) ≫ f)
  have hl : IsPullback l q (pullback.snd f f) a := by
    apply IsPullback.of_right _ (pullback.lift_snd ..) (.of_hasPullback f f)
    rw [pullback.lift_fst,ha]
    exact h
  have e : s ≫ l = a ≫ pullback.diagonal f := by
    apply pullback.hom_ext
    · simp [l,a]
    · simp [l, reassoc_of% hs]
  rw [← base_change (pullback.diagonal_snd f) hl hs e]
  exact (noethOpen (pullback.diagonal_snd f)).preimage l.continuous

lemma approximation [IsAffine X] [IsAffine S] (f : X ⟶ S) [Smooth f] :
    ∃ (Y T : Scheme.{u}) (_ : IsAffine Y) (_ : IsAffine T) (_ : IsLocallyNoetherian T)
      (g : Y ⟶ T) (_ : Smooth g) (a : X ⟶ Y) (b : S ⟶ T), IsPullback a f g b := by
  let A := Γ(S, ⊤)
  let B := Γ(X, ⊤)
  let _alg : Algebra A B := f.appTop.hom.toAlgebra
  have : Algebra.Smooth A B := RingHom.smooth_algebraMap.mp
    (show f.appTop.hom.Smooth from HasRingHomProperty.appTop _ f (show Smooth f from inferInstance))
  obtain ⟨R,C,_,_,hR,hC,⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  have : Algebra.FiniteType ℤ R := ⟨R.fg_top.mpr hR⟩
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℤ R
  let i := GeoVolumeTwo.Limits.affineObjectIso R A C B e.symm
  let j : Spec (.of B) ≅ pullback (π R C) (π R A) := (Over.forget _).mapIso i.symm
  have hj : j.hom ≫ pullback.snd (π R C) (π R A) = π A B := Over.w i.inv
  have h₁ : IsPullback X.isoSpec.hom f (π A B) S.isoSpec.hom :=
    .of_horiz_isIso ⟨Scheme.isoSpec_hom_naturality f⟩
  have h₂ : IsPullback (j.hom ≫ pullback.fst (π R C) (π R A)) (π A B)
      (π R C) (π R A) := by
    refine .of_iso_pullback ⟨?_⟩ j rfl hj
    rw [Category.assoc, pullback.condition, ← Category.assoc, hj]
  exact ⟨_,_,inferInstance,inferInstance,inferInstance,π R C,specSmooth,_,_,h₁.paste_horiz h₂⟩

theorem components : Specs.GeoVolumeTwo.EtaSectionComponents.components.{u} := by
  intro X S _ _ f _ s hs
  obtain ⟨Y,T,_,_,_,g,_,a,b,h⟩ := approximation f
  let U : X.Opens := ⟨sectionComponents f s, diagonalOpen h hs⟩
  exact ⟨U,rfl,geometric hs U rfl,fun _ _ _ hp _ ht he => base_change hs hp ht he⟩

end GeoVolumeTwo.EtaSectionComponents

