import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DescendResolution
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PointSteps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Regrings
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.SurfaceModels
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (IsRegularScheme pointIdeal)
open Specs.SchemeFoundations.IntegralSchemeNormalization
open SchemeFoundations.NormalizationAffineComparison
open SchemeFoundations.NormalizationDominantFactorization
universe u
noncomputable section
namespace GeoVolumeTwo.DescendResolution
variable {X S Y T : Scheme.{u}}

lemma regular_of_cover (j : T ⟶ Y) [Flat j] [Surjective j] [IsLocallyNoetherian Y]
    (h : IsRegularScheme T) : IsRegularScheme Y := by
  intro y
  obtain ⟨x,rfl⟩ := j.surjective y
  let := (j.stalkMap x).hom.toAlgebra
  have : IsLocalHom (j.stalkMap x).hom := j.toLRSHom.prop x
  have : Module.Flat (Y.presheaf.stalk (j x)) (T.presheaf.stalk x) := Flat.stalkMap j x
  have := h x
  exact Regrings.regularDescent _ (T.presheaf.stalk x) this


abbrev resMap (A : Type u) [CommRing A] [IsLocalRing A] :=
  CommRingCat.ofHom (residue A)

lemma residuePushout {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A]
    [IsLocalRing B] (φ : A →+* B) [IsLocalHom φ]
    (h : maximalIdeal B = (maximalIdeal A).map φ) :
    IsPushout (resMap A) (CommRingCat.ofHom φ)
      (CommRingCat.ofHom (ResidueField.map φ)) (resMap B) := by
  let d (s : PushoutCocone (resMap A) (CommRingCat.ofHom φ)) :
      CommRingCat.of (ResidueField B) ⟶ s.pt :=
    CommRingCat.ofHom (Ideal.Quotient.lift (maximalIdeal B) s.inr.hom (by
      have hk : maximalIdeal B ≤ RingHom.ker s.inr.hom := by
        rw [h, Ideal.map_le_iff_le_comap, RingHom.comap_ker]
        change maximalIdeal A ≤ RingHom.ker (CommRingCat.ofHom φ ≫ s.inr).hom
        rw [← s.condition]
        intro x hx
        change s.inl.hom (residue A x) = 0
        rw [show residue A x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
      exact fun _ hx => hk hx))
  refine ⟨⟨rfl⟩, ⟨PushoutCocone.IsColimit.mk _ d ?_ (fun _ => rfl) ?_⟩⟩
  · intro s
    ext x
    obtain ⟨a,rfl⟩ := residue_surjective (R := A) x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition.symm) a
  · intro s m _ hm
    ext x
    obtain ⟨b,rfl⟩ := residue_surjective (R := B) x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hm) b

variable {A B : Type u} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
abbrev sp (φ : A →+* B) := Spec.map (CommRingCat.ofHom φ)

lemma fieldSquare (φ : A →+* B) [IsLocalHom φ]
    (hm : maximalIdeal B = (maximalIdeal A).map φ)
    (hr : Function.Bijective (ResidueField.map φ))
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ Spec (.of A))
    (ha : a (closedPoint K) = closedPoint A) :
    ∃ b, IsPullback (𝟙 _) b a (sp φ) := by
  let r := CommRingCat.ofHom (ResidueField.map φ)
  have : IsIso r := (ConcreteCategory.isIso_iff_bijective _).mpr hr
  let l := (Spec.preimage a).hom
  have : IsLocalHom l := (isLocalHom_iff_comap_closedPoint l).mpr (by
    change Spec.map (Spec.preimage a) (closedPoint K) = _
    rw [Spec.map_preimage, ha])
  let c := sp (ResidueField.lift l)
  have hc : c ≫ Spec.map (resMap A) = a := by
    rw [show c ≫ Spec.map (resMap A) = Spec.map (Spec.preimage a) from
      (Spec.map_comp _ _).symm, Spec.map_preimage]
  have h : IsPullback (𝟙 _) (c ≫ inv (Spec.map r)) c (Spec.map r) :=
    .of_horiz_isIso ⟨by simp⟩
  have hb := h.paste_vert (isPullback_SpecMap_of_isPushout _ _ _ _ (residuePushout φ hm))
  rw [hc] at hb
  exact ⟨_,hb⟩

/-- Over the closed point the extension of scalars preserves each residue
field point. Quotient topology descends closedness, and the kernel of the
pulled-back immersion is the ideal of the given point. -/
lemma pointComparison {φ : A →+* B} [IsLocalHom φ]
    (hm : maximalIdeal B = (maximalIdeal A).map φ)
    (hr : Function.Bijective (ResidueField.map φ))
    {f : Y ⟶ Spec (.of A)} {t : T ⟶ Spec (.of B)} {j : T ⟶ Y}
    [Flat j] [Surjective j] [QuasiCompact j]
    (h : IsPullback j t f (sp φ)) (x : T) (hx : IsClosed ({x} : Set T))
    (ht : t x = closedPoint B) :
    f (j x) = closedPoint A ∧ IsClosed ({j x} : Set Y) ∧
    (pointIdeal Y (j x)).comap j = pointIdeal T x := by
  have hp : f (j x) = closedPoint A := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply, ht]
    exact comap_closedPoint φ
  let a := Y.fromSpecResidueField (j x)
  obtain ⟨b,hb⟩ := fieldSquare φ hm hr (K := Y.residueField (j x)) (a ≫ f) (by
    change f (Y.fromSpecResidueField (j x) _) = _
    exact (congrArg f (Y.fromSpecResidueField_apply (j x) (closedPoint _))).trans hp)
  have w : a ≫ f = b ≫ sp φ := by simpa using hb.w
  let i := h.lift a b w
  have hi : IsPullback (𝟙 _) i a j := by
    apply IsPullback.of_bot _ _ h
    · unfold i
      rw [IsPullback.lift_snd]
      exact hb
    · rw [Category.id_comp]
      exact (h.lift_fst _ _ _).symm
  let d := Spec.map (j.residueFieldMap x)
  let q := T.fromSpecResidueField x
  have hd : d ≫ a = q ≫ j := j.SpecMap_residueFieldMap_fromSpecResidueField x
  have hdq : d ≫ i = q := by
    have hh := hi.lift_fst d q hd
    rw [Category.comp_id] at hh
    rw [← hh, hi.lift_snd]
  have he : i (closedPoint (Y.residueField (j x))) = x := by
    rw [Subsingleton.elim (closedPoint (Y.residueField (j x)))
      (d (closedPoint (T.residueField x)))]
    change (d ≫ i) _ = x
    rw [hdq]
    exact T.fromSpecResidueField_apply _ _
  have hc : IsClosed ({j x} : Set Y) := by
    apply (Flat.isQuotientMap_of_surjective j).isCoinducing.isClosed_preimage.mp
    rw [← Scheme.range_fromSpecResidueField, ← Scheme.Pullback.range_fst]
    let e := hi.flip.isoPullback
    have er : Set.range (pullback.fst j a) = {x} := by
      ext z
      constructor
      · rintro ⟨p,rfl⟩
        obtain ⟨u,rfl⟩ := e.hom.surjective p
        rw [← Scheme.Hom.comp_apply, show e = hi.flip.isoPullback from rfl, hi.flip.isoPullback_hom_fst]
        exact (congrArg i (Subsingleton.elim u _)).trans he
      · rintro rfl
        exact ⟨e.hom (closedPoint _), by
          change (hi.flip.isoPullback.hom ≫ pullback.fst j a) (closedPoint (Y.residueField (j z))) = z
          rw [hi.flip.isoPullback_hom_fst]; exact he⟩
    rw [er]
    exact hx
  refine ⟨hp,hc,?_⟩
  have : IsClosedImmersion a := isClosed_singleton_iff_isClosedImmersion.mp hc
  change a.ker.comap j = q.ker
  rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso hi.flip.isoPullback.hom, hi.flip.isoPullback_hom_fst]
  apply le_antisymm
  · rw [← hdq]
    exact Scheme.Hom.le_ker_comp _ _
  · have hh := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
      (Y.residueField (j x)) T i
    change (T.fromSpecResidueField x).ker ≤ i.ker
    conv => lhs; rw [← he]
    have aux : ∀ {Z : Scheme.{u}} (v : Spec (Y.residueField (j x)) ⟶ Z) (g : Z ⟶ T), v ≫ g = i → g.ker ≤ i.ker := by
      intro Z v g hg; rw [← hg]; exact Scheme.Hom.le_ker_comp _ _
    exact aux _ _ hh

lemma integral_of_cover (j : T ⟶ Y) [Flat j] [Surjective j] [IsIntegral T] :
    IsIntegral Y := by
  have : IrreducibleSpace Y := Function.Surjective.irreducibleSpace j.continuous j.surjective
  have : ∀ y : Y, _root_.IsReduced (Y.presheaf.stalk y) := by
    intro y
    obtain ⟨x,rfl⟩ := j.surjective y
    let := (j.stalkMap x).hom.toAlgebra
    have hf : (j.stalkMap x).hom.FaithfullyFlat :=
      @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
        (Flat.stalkMap j x) (j.toLRSHom.prop x)
    exact isReduced_of_injective _ hf.injective
  have := isReduced_of_isReduced_stalk Y
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

open private blowup_isProper from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FactoringThroughTargetPointBlowup

open private flat_fromSpecStalk from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.PrincipalDivisorsOnProperIntegralCurves
open private genericStalkMap_normalization_isIso from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
/-- Pull back the generic point of Y through its normalization. Its inverse
image W in P is dense by going down along the flat projection to the
normalization. The map W to T is a flat preimmersion, so all its points
specialize from the unique lift of the generic point of T. -/
lemma integralPull [IsIntegral Y] [IsIntegral T] (j : T ⟶ Y) [Flat j]
    (hn : (pullback (fromNormalization Y) j).IsNormal) :
    IsIntegral (pullback (fromNormalization Y) j) := by
  let N := normalization Y
  let v := fromNormalization Y
  let P := pullback v j
  let r := pullback.fst v j
  let s := pullback.snd v j
  let a := genericPointMorphism Y
  let b := a.toNormalization
  have : IsIntegral N := integral_normalization Y
  have : Flat a := flat_fromSpecStalk Y (genericPoint Y)
  have : Flat b := MorphismProperty.of_isPullback (genericPullback Y).flip (inferInstance : Flat a)
  have : Surjective v := ⟨surjective_fromNormalization Y⟩
  have : Nonempty ↥P := ⟨(s.surjective (genericPoint T)).choose⟩
  let W := pullback b r
  let k := pullback.snd b r
  let l := k ≫ s
  have hw := (IsPullback.of_hasPullback b r).paste_vert
    (IsPullback.of_hasPullback v j)
  have hw' : IsPullback (pullback.fst b r) l a j := by
    change IsPullback _ _ (b ≫ v) _ at hw
    rw [show b ≫ v = a from a.toNormalization_fromNormalization] at hw
    exact hw
  have : Flat l := MorphismProperty.of_isPullback hw' inferInstance
  have : IsPreimmersion l := MorphismProperty.of_isPullback hw' inferInstance
  have cover (p : P) : ∃ w : W, k w ⤳ p := by
    obtain ⟨q,hq,hqr⟩ := Flat.generalizingMap r (genericPoint_specializes (r p))
    have hq' : q ∈ Set.range k := by
      rw [show k = pullback.snd b r from rfl, Scheme.Pullback.range_snd, Set.mem_preimage, hqr]
      obtain ⟨z,_,hz⟩ := Flat.generalizingMap b
        (genericPoint_specializes (b (closedPoint Y.functionField)))
      exact ⟨z,hz⟩
    obtain ⟨w,rfl⟩ := hq'
    exact ⟨w,hq⟩
  obtain ⟨w,_⟩ := cover (Classical.arbitrary P)
  obtain ⟨u,_,hu⟩ := Flat.generalizingMap l (genericPoint_specializes (l w))
  have hd : closure ({k u} : Set P) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨z,hz⟩ := cover p
    obtain ⟨z',hz',he⟩ := Flat.generalizingMap l (genericPoint_specializes (l z))
    have : z' = u := l.isEmbedding.injective (he.trans hu.symm)
    subst z'
    exact ((hz'.map k.continuous).trans hz).mem_closure
  have : IrreducibleSpace P := (irreducibleSpace_def _).mpr (by change IsIrreducible (Set.univ : Set P); rw [← hd]; exact isIrreducible_singleton.closure)
  have : ∀ p : P, _root_.IsReduced (P.presheaf.stalk p) := fun p => by
    have : IsDomain (P.presheaf.stalk p) := (hn p).1
    infer_instance
  have := isReduced_of_isReduced_stalk P
  exact isIntegral_of_irreducibleSpace_of_isReduced P

open scoped TensorProduct
open CommutativeAlgebraNotes.Excellence

lemma normalSpec {R : Type u} [CommRing R] [IsNoetherianRing R]
    (h : AdvCommAlg.Normality.IsNormal R) : (Spec (.of R)).IsNormal := by
  intro x
  have := (h x).1
  have := (h x).2
  let e := (Spec.stalkIso (.of R) x).commRingCatIsoToRingEquiv
  exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩

section
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower
variable [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]

omit [IsLocalRing A] [IsLocalRing B] in
lemma tensorNormal (reg : RegularMap A B (algebraMap A B))
    (C : Type u) [CommRing C] [IsDomain C] [IsIntegrallyClosed C]
    [Algebra A C] [Algebra.FiniteType A C] :
    (Spec (.of (B ⊗[A] C))).IsNormal := by
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
  have : IsNoetherianRing (B ⊗[A] C) := Algebra.FiniteType.isNoetherianRing B _
  exact normalSpec (Regrings.normalAscent C (B ⊗[A] C)
    (Regrings.regularBaseChange A B C (B ⊗[A] C) reg)
    ((RegDepth.normal_iff_integrallyClosed C).mpr inferInstance))

omit [IsLocalRing A] [IsLocalRing B] in
lemma normalBase [IsIntegral Y] (hy : Y.IsNormal)
    (reg : RegularMap A B (algebraMap A B))
    {f : Y ⟶ Spec (.of A)} [LocallyOfFiniteType f]
    {t : T ⟶ Spec (.of B)} {j : T ⟶ Y}
    (h : IsPullback j t f (sp (algebraMap A B))) : T.IsNormal := by
  intro x
  obtain ⟨_, ⟨U, hu, rfl⟩, hx, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (j x)) isOpen_univ
  have : Nonempty U := ⟨⟨_,hx⟩⟩
  have := isIntegrallyClosed_sections hy U hu
  let C := Γ(Y,U)
  let i := hu.fromSpec
  have : IsOpenImmersion i := hu.isOpenImmersion_fromSpec
  let a := Spec.preimage (i ≫ f)
  let := a.hom.toAlgebra
  have ha : LocallyOfFiniteType (Spec.map a) := by
    unfold a
    rw [Spec.map_preimage]
    infer_instance
  have : Algebra.FiniteType A C := show a.hom.FiniteType from HasRingHomProperty.Spec_iff.mp ha
  have hn := tensorNormal reg C
  have hs := isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A B C).flip
  let l := Spec.map (CommRingCat.ofHom (S := B ⊗[A] C) Algebra.TensorProduct.includeRight.toRingHom)
  let m := Spec.map (CommRingCat.ofHom (S := B ⊗[A] C) Algebra.TensorProduct.includeLeftRingHom)
  change IsPullback l m (Spec.map a) (sp (algebraMap A B)) at hs
  unfold a at hs
  rw [Spec.map_preimage] at hs
  have w : (l ≫ i) ≫ f = m ≫ sp (algebraMap A B) := by rw [Category.assoc, hs.w]
  let g := h.lift (l ≫ i) m w
  have hg : IsPullback l g i j := by
    apply IsPullback.of_bot _ _ h
    · unfold g
      rw [IsPullback.lift_snd]
      exact hs
    · exact (h.lift_fst _ _ _).symm
  have : IsOpenImmersion g := MorphismProperty.of_isPullback hg inferInstance
  have hx' : x ∈ Set.range (pullback.snd i j) := by
    rw [Scheme.Pullback.range_snd, Set.mem_preimage, hu.range_fromSpec]
    exact hx
  obtain ⟨p,rfl⟩ := hx'
  rw [← hg.isoPullback_inv_snd, Scheme.Hom.comp_apply]
  let z := hg.isoPullback.inv p
  let e := (asIso (g.stalkMap z)).commRingCatIsoToRingEquiv
  have := (hn z).1
  have := (hn z).2
  exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩
end

open SchemeFoundations.Specs.IntegralCurves (map_genericPoint genericStalkMap)
open private isIso_stalkMap_of_restrict from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)

lemma presentation [IsIntegral Y] [IsIntegral T] (hy : SurfacePresentation Y)
    (g : T ⟶ Y) [LocallyOfFiniteType g] [IsDominant g]
    (hi : IsIso (g.stalkMap (genericPoint T))) : SurfacePresentation T := by
  have := SurfaceModels.noetherian hy
  obtain ⟨hd,R,hr,D,d,hd',s,hs⟩ := hy
  exact ⟨ModelDimension.birational g hd (map_genericPoint g)
    ((ConcreteCategory.isIso_iff_bijective _).mp hi),R,hr,D,d,hd',g ≫ s,inferInstance⟩

lemma blowPresentation [IsIntegral Y] (hy : SurfacePresentation Y)
    (I : Y.IdealSheafData) [IsIntegral (blowup Y I).left] :
    SurfacePresentation (blowup Y I).left := by
  have := SurfaceModels.noetherian hy
  have hn : I.support ≠ ⊤ := by
    intro he
    have hi := Scheme.IdealSheafData.support_eq_top_iff.mp he
    have h : IsEmpty (blowup Y I).left := hi.symm ▸ Blowup.universal.2.2.1 Y
    exact h.false (genericPoint _)
  have := (SchemeFoundations.SmoothSurfaceComponents.integralBlowup I hn).2
  have := blowup_isProper Y I
  have := Blowup.universal.2.1 Y I
  apply presentation hy (blowup Y I).hom
  apply isIso_stalkMap_of_restrict _ I.support.compl
  rw [map_genericPoint]
  intro h
  apply hn
  apply top_unique
  intro x _
  exact (genericPoint_specializes x).mem_closed I.support.isClosed h

lemma normPresentation [IsIntegral Y] (hy : SurfacePresentation Y)
    [IsIntegral (normalization Y)] : SurfacePresentation (normalization Y) := by
  have := SurfaceModels.finite hy
  have : Surjective (fromNormalization Y) := ⟨surjective_fromNormalization Y⟩
  have h := genericStalkMap_normalization_isIso Y
  unfold genericStalkMap at h
  rw [isIso_comp_left_iff] at h
  exact presentation hy _ h

lemma normalizationBase [IsIntegral Y] [IsIntegral T] (j : T ⟶ Y) [Flat j] [Surjective j]
    (hn : (pullback (fromNormalization Y) j).IsNormal) :
    ∃ i, IsPullback i (fromNormalization T) (fromNormalization Y) j := by
  let P := pullback (fromNormalization Y) j
  let r := pullback.fst (fromNormalization Y) j
  let s := pullback.snd (fromNormalization Y) j
  let a := fromNormalization T
  have : IsIntegral P := integralPull j hn
  have : IsIntegral (normalization T) := integral_normalization T
  have : Surjective (fromNormalization Y) := ⟨surjective_fromNormalization Y⟩
  have : Surjective a := ⟨surjective_fromNormalization T⟩
  obtain ⟨i,hi,_⟩ := existsUnique_factorization_of_isIntegral (normal_normalization T) (a ≫ j)
  obtain ⟨k,hk,uk⟩ := existsUnique_factorization_of_isIntegral hn s
  let l := pullback.lift i a hi
  have hl : l ≫ s = a := pullback.lift_snd _ _ _
  have hl' : l ≫ r = i := pullback.lift_fst _ _ _
  have hk' : k ≫ i = r := by
    apply (existsUnique_factorization_of_isIntegral hn (s ≫ j)).unique
    · rw [Category.assoc, hi, ← Category.assoc, hk]
    · exact pullback.condition
  have hkl : k ≫ l = 𝟙 P := by
    apply pullback.hom_ext
    · change (k ≫ l) ≫ r = 𝟙 P ≫ r
      rw [Category.assoc, hl', hk', Category.id_comp]
    · change (k ≫ l) ≫ s = 𝟙 P ≫ s
      rw [Category.assoc, hl, hk, Category.id_comp]
  have hlk : l ≫ k = 𝟙 _ := by
    apply (existsUnique_factorization_of_isIntegral (normal_normalization T) a).unique
    · rw [Category.assoc, hk, hl]
    · exact Category.id_comp _
  exact ⟨i, IsPullback.of_iso_pullback ⟨hi⟩ ⟨l,k,hlk,hkl⟩ hl' hl⟩

lemma blowBase {j : T ⟶ Y} [Flat j] (p : Y) (x : T)
    (h : (pointIdeal Y p).comap j = pointIdeal T x) :
    ∃ i, IsPullback i (pointBlowup T x).hom (pointBlowup Y p).hom j := by
  obtain ⟨_,_,_,_,_,_,_,h'⟩ := Blowup.baseChange.1 (pointIdeal Y p) j
  suffices ∃ i, IsPullback i (blowup T (imageIdeal (pointIdeal Y p) j)).hom
      (pointBlowup Y p).hom j by
    unfold imageIdeal at this
    rw [h] at this
    exact this
  exact ⟨h'.choose,h'.choose_spec.1.2⟩

section
variable [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]
  [IsLocalHom (algebraMap A B)] [Module.Flat A B]

lemma cover (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.Flat A B] :
    Flat (sp (algebraMap A B)) ∧ Surjective (sp (algebraMap A B)) :=
  (flat_and_surjective_SpecMap_iff _).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (Regrings.localFaithfullyFlat A B))

/-- Base change the finite normalization, prove normality on affine charts,
and identify it with the normalization upstairs by dominant factorization. -/
lemma normStep (reg : RegularMap A B (algebraMap A B))
    [IsIntegral Y] [IsIntegral T] (hy : SurfacePresentation Y)
    {f : Y ⟶ Spec (.of A)} [LocallyOfFiniteType f]
    {t : T ⟶ Spec (.of B)} {j : T ⟶ Y}
    (h : IsPullback j t f (sp (algebraMap A B))) :
    ∃ i, IsPullback i (fromNormalization T ≫ t) (fromNormalization Y ≫ f)
      (sp (algebraMap A B)) := by
  have : Flat j := MorphismProperty.of_isPullback h.flip (cover A B).1
  have : Surjective j := MorphismProperty.of_isPullback h.flip (cover A B).2
  have := SurfaceModels.finite hy
  have := integral_normalization Y
  have h' := (IsPullback.of_hasPullback (fromNormalization Y) j).paste_vert h
  have hn := normalBase (normal_normalization Y) reg h'
  obtain ⟨i,hi⟩ := normalizationBase j hn
  exact ⟨i,hi.paste_vert h⟩

variable [IsDomain A] [IsDomain B]

def Descended (A : Type u) [CommRing A] [IsDomain A] [IsLocalRing A]
    [Algebra A B] (t : T ⟶ Spec (.of B)) (n : ℕ) : Prop :=
  ∃ (Y : Scheme.{u}) (f : Y ⟶ Spec (.of A)) (j : T ⟶ Y),
    PointSequence (Spec (.of A)) {closedPoint A} true Y f n ∧
    IsPullback j t f (sp (algebraMap A B)) ∧
    IsIntegral Y ∧ SurfacePresentation Y ∧ LocallyOfFiniteType f

omit [IsDomain B] in
lemma normalized (reg : RegularMap A B (algebraMap A B))
    (hm : maximalIdeal B = (maximalIdeal A).map (algebraMap A B))
    (hr : Function.Bijective (ResidueField.map (algebraMap A B)))
    {n : ℕ} {t : T ⟶ Spec (.of B)} (ht : Descended A t n)
    (x : T) (hx : IsClosed ({x} : Set T)) (hxt : t x = closedPoint B)
    [IsIntegral (pointBlowup T x).left] :
    Descended A (fromNormalization (pointBlowup T x).left ≫
      (pointBlowup T x).hom ≫ t) (n+1) := by
  obtain ⟨Y,f,j,⟨C,hc⟩,h,hY,hy,hf⟩ := ht
  have : Flat j := MorphismProperty.of_isPullback h.flip (cover A B).1
  have : Surjective j := MorphismProperty.of_isPullback h.flip (cover A B).2
  have : QuasiCompact j := MorphismProperty.of_isPullback h.flip
    (inferInstance : QuasiCompact (sp (algebraMap A B)))
  obtain ⟨hp,hcl,he⟩ := pointComparison hm hr h x hx hxt
  obtain ⟨i,hi⟩ := blowBase _ _ he
  have : Flat i := MorphismProperty.of_isPullback hi.flip inferInstance
  have : Surjective i := MorphismProperty.of_isPullback hi.flip inferInstance
  have hZ := integral_of_cover i
  have := SurfaceModels.noetherian hy
  have := blowup_isProper Y (pointIdeal Y (j x))
  have hz := blowPresentation hy (pointIdeal Y (j x))
  obtain ⟨l,hl⟩ := normStep reg hz (hi.paste_vert h)
  have := integral_normalization (pointBlowup Y (j x)).left
  have := SurfaceModels.finite hz
  exact ⟨_,_,l,⟨_,hc.normalized (j x) hcl hp⟩,hl,inferInstance,normPresentation hz,
    inferInstance⟩

lemma chain (reg : RegularMap A B (algebraMap A B))
    (hm : maximalIdeal B = (maximalIdeal A).map (algebraMap A B))
    (hr : Function.Bijective (ResidueField.map (algebraMap A B)))
    (ha : SurfacePresentation (Spec (.of A)))
    {n : ℕ} {t : T ⟶ Spec (.of B)} {C} {b}
    (hc : PointChain (Spec (.of B)) {closedPoint B} b T t n C) :
    b = true → Descended A t n := by
  induction hc with
  | nil b =>
    intro _
    exact ⟨_,_,sp (algebraMap A B),⟨_,.nil _⟩,.of_id_snd,inferInstance,ha,inferInstance⟩
  | ordinary => simp
  | normalized prev x hx hxt ih =>
    intro _
    exact normalized reg hm hr (ih rfl) x hx hxt
  | transport prev e ih =>
    intro hb
    obtain ⟨Y,f,j,hc,h,hy,hs,hf⟩ := ih hb
    refine ⟨Y,f,e.hom ≫ j,hc,?_,hy,hs,hf⟩
    exact h.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
end

theorem descend : Specs.GeoVolumeTwo.DescendResolution.descend.{u} := by
  intro k A _ _ _ _ _ _ _ _ _ hd B _ _ T t n hs ht
  have : IsNoetherianRing B :=
    P103.Ch07.CompletedNoetherian.completed_noetherian A (maximalIdeal A)
  have reg := Regrings.regularCompletion A
    (Regrings.excellentConsequences A (Regrings.excellentFieldAlgebra k A)).2.2
  have ha := (SurfaceModels.affine _ (.field k) A hd).1
  obtain ⟨C,hc⟩ := hs
  obtain ⟨Y,f,j,hf,h,_,hy,_⟩ := chain reg AdicCompletion.maximalIdeal_eq_map
    (AdicCompletion.residueField_map_bijective A) ha hc rfl
  have : Flat j := MorphismProperty.of_isPullback h.flip (cover A B).1
  have : Surjective j := MorphismProperty.of_isPullback h.flip (cover A B).2
  have := SurfaceModels.noetherian hy
  exact ⟨Y,f,j,hf,h,regular_of_cover j ht⟩

end GeoVolumeTwo.DescendResolution
