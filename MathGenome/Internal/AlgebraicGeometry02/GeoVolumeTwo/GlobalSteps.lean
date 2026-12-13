import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GlobalSteps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.PointSteps
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SmoothSurfaceComponents
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.BlowupOfIdeal
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open SchemeFoundations.NormalizationAffineComparison
open SchemeFoundations.NormalizationDominantFactorization
open SchemeFoundations.RegularSurfacePointBlowupGlobalization
open private fromSpecStalk_flat isIso_stalkMap_of_flat_preimmersion
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RegularSurfacePointBlowupGlobalization

universe u
noncomputable section
namespace GeoVolumeTwo.GlobalSteps
variable {X Y T : Scheme.{u}}

theorem fibre : Specs.GeoVolumeTwo.GlobalSteps.fibre.{u} := by
  intro X Y T z hz f g j h
  have : IsPreimmersion j := MorphismProperty.of_isPullback h.flip inferInstance
  have lift (y : Y) (hy : f y = z) : ∃! p : T, j p = y := by
    obtain ⟨p, hp, _⟩ := Scheme.exists_preimage_of_isPullback h y
      (closedPoint (X.presheaf.stalk z)) (hy.trans Scheme.fromSpecStalk_closedPoint.symm)
    exact ⟨p, hp, fun q hq => j.isEmbedding.injective (hq.trans hp.symm)⟩
  refine ⟨⟨_, (IsPullback.of_hasPullback g (Spec.map (X.residue z))).paste_horiz h⟩, lift, ?_⟩
  intro p hp hc
  have he : f (j p) = z := by
    rw [← Scheme.Hom.comp_apply, h.w, Scheme.Hom.comp_apply, hp, Scheme.fromSpecStalk_closedPoint]
  refine ⟨he, ?_⟩
  obtain ⟨s, hs, eq⟩ := j.isEmbedding.isInducing.isClosed_iff.mp hc
  have e : ({j p} : Set Y) = s ∩ f ⁻¹' {z} := by
    ext y
    constructor
    · rintro rfl
      exact ⟨show p ∈ j ⁻¹' s by rw [eq]; exact Set.mem_singleton p, he⟩
    · rintro ⟨hy, hy'⟩
      obtain ⟨q, rfl, _⟩ := lift y hy'
      have hq : q ∈ j ⁻¹' s := hy
      rw [eq] at hq
      exact congrArg j (show q = p from hq)
  rw [e]
  exact hs.inter (hz.preimage f.continuous)

theorem blow : Specs.GeoVolumeTwo.GlobalSteps.blow.{u} := by
  intro Y T j _ _ p hp
  have : IsClosedImmersion (Y.fromSpecResidueField (j p)) :=
    isClosed_singleton_iff_isClosedImmersion.mp hp
  have : IsIso (j.residueFieldMap p) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    refine ⟨(j.residueFieldMap p).hom.injective, fun b => ?_⟩
    obtain ⟨a, rfl⟩ := T.residue_surjective p b
    obtain ⟨x, rfl⟩ := j.stalkMap_surjective p a
    exact ⟨Y.residue (j p) x, DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Scheme.residue_residueFieldMap j p)) x⟩
  have sq : IsPullback (Spec.map (j.residueFieldMap p)) (T.fromSpecResidueField p)
      (Y.fromSpecResidueField (j p)) j :=
    .of_horiz_isIso_mono ⟨j.SpecMap_residueFieldMap_fromSpecResidueField p⟩
  have e : imageIdeal (pointIdeal Y (j p)) j = pointIdeal T p := by
    unfold imageIdeal pointIdeal
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← Scheme.Hom.ker_comp_of_isIso sq.flip.isoPullback.hom, sq.flip.isoPullback_hom_fst]
  suffices ∃ i, IsPullback i (blowup T (imageIdeal (pointIdeal Y (j p)) j)).hom
      (pointBlowup Y (j p)).hom j by rwa [e] at this
  obtain ⟨_, _, _, _, _, _, _, i, hi, _⟩ := Blowup.baseChange.1 (pointIdeal Y (j p)) j
  exact ⟨i, hi.2⟩

private lemma genericLift [IsIntegral Y] [Nonempty T] (j : T ⟶ Y) [Flat j] :
    ∃ t, j t = genericPoint Y := by
  obtain ⟨t, _, ht⟩ := Flat.generalizingMap j
    (genericPoint_specializes (j (Classical.arbitrary T)))
  exact ⟨t, ht⟩

private lemma flatIntegral [IsIntegral Y] [Nonempty T] (j : T ⟶ Y)
    [Flat j] [IsPreimmersion j] : IsIntegral T := by
  obtain ⟨t, ht⟩ := genericLift j
  have hg : IsGenericPoint t Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro x
    rw [← j.isEmbedding.isInducing.specializes_iff, ht]
    exact iff_of_true (genericPoint_specializes _) trivial
  have : IrreducibleSpace T := (irreducibleSpace_def _).mpr hg.isIrreducible
  have : IsReduced T := by
    have (x : T) : _root_.IsReduced (T.presheaf.stalk x) := by
      have := isIso_stalkMap_of_flat_preimmersion j x
      let e := (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv
      exact isReduced_of_injective e.symm.toRingHom e.symm.injective
    exact isReduced_of_isReduced_stalk _
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private lemma normalOfStalkIso [IsIntegral T] (j : T ⟶ Y)
    (h : ∀ x, IsIso (j.stalkMap x)) (hn : Y.IsNormal) : T.IsNormal := by
  intro x
  let : IsDomain (Y.presheaf.stalk (j x)) := (hn _).1
  let : IsIntegrallyClosed (Y.presheaf.stalk (j x)) := (hn _).2
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv⟩

theorem normalize : Specs.GeoVolumeTwo.GlobalSteps.normalize.{u} := by
  intro Y T _ _ j _ _
  obtain ⟨t, ht⟩ := genericLift j
  have : IsDominant j := by
    refine ⟨fun y => closure_mono (Set.singleton_subset_iff.mpr
      (show genericPoint Y ∈ Set.range j from ⟨t, ht⟩)) ?_⟩
    rw [(genericPoint_spec Y).def]
    trivial
  let ν := fromNormalization Y
  let μ := fromNormalization T
  let r := pullback.fst ν j
  let s := pullback.snd ν j
  have : IsIntegral (normalization Y) := integral_normalization Y
  have : IsIntegral (normalization T) := integral_normalization T
  have : Surjective μ := ⟨surjective_fromNormalization T⟩
  have : Surjective ν := ⟨surjective_fromNormalization Y⟩
  have : Surjective s := inferInstanceAs (Surjective (pullback.snd ν j))
  obtain ⟨i, hi, _⟩ := existsUnique_factorization_of_isIntegral (normal_normalization T) (μ ≫ j)
  let l := pullback.lift i μ hi
  have : Nonempty ↥(pullback ν j) := ⟨l (Classical.arbitrary _)⟩
  have : IsIntegral (pullback ν j) := flatIntegral (pullback.fst ν j)
  have hn := normalOfStalkIso r (isIso_stalkMap_of_flat_preimmersion (pullback.fst ν j))
    (normal_normalization Y)
  obtain ⟨k, hk, _⟩ := existsUnique_factorization_of_isIntegral hn s
  have lr : l ≫ r = i := pullback.lift_fst _ _ _
  have ls : l ≫ s = μ := pullback.lift_snd _ _ _
  have hl : l ≫ k = 𝟙 _ := by
    apply (existsUnique_factorization_of_isIntegral (normal_normalization T) μ).unique
    · rw [Category.assoc, hk, ls]
    · exact Category.id_comp _
  refine ⟨i, IsPullback.of_iso_pullback ⟨hi⟩ ⟨l, k, hl, ?_⟩ lr ls⟩
  apply pullback.hom_ext
  · change (k ≫ l) ≫ r = 𝟙 _ ≫ r
    apply (existsUnique_factorization_of_isIntegral hn (s ≫ j)).unique
    · rw [Category.assoc k l r, lr, Category.assoc, hi, ← Category.assoc, hk]
    · rw [Category.id_comp]
      exact pullback.condition
  · change (k ≫ l) ≫ s = 𝟙 _ ≫ s
    rw [Category.assoc, ls, hk, Category.id_comp]

private lemma avoid {Z A : Scheme.{u}} (q : Z ⟶ Y) (U : Y.Opens) [IsIso (q ∣_ U)]
    (i : A ⟶ Y) (hi : ∀ x, i x ∈ U) : ∃ k, IsPullback k (𝟙 A) q i := by
  have hr : Set.range i ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact hi x
  let a := IsOpenImmersion.lift U.ι i hr
  have h : IsPullback (a ≫ inv (q ∣_ U)) (𝟙 A) (q ∣_ U) a := .of_vert_isIso ⟨by simp⟩
  have H := h.paste_horiz (isPullback_morphismRestrict q U).flip
  rw [show a ≫ U.ι = i from IsOpenImmersion.lift_fac _ _ _] at H
  exact ⟨_, H⟩

private lemma normalOpen [IsIntegral X] (hn : X.IsNormal) (U : X.Opens) [Nonempty U] :
    U.toScheme.IsNormal := normalOfStalkIso U.ι (fun _ => inferInstance) hn

private lemma off [IsIntegral X] (hn : X.IsNormal) {S : Set X} {b : Bool} {f : Y ⟶ X}
    {m C} (c : PointChain X S b Y f m C) (U : X.Opens) (hd : Disjoint (U : Set X) C) :
    IsIso (f ∣_ U) := by
  apply (PointSteps.restriction c U hd).1
  cases isEmpty_or_nonempty U with
  | inl h => exact Or.inr (Or.inr (Or.inl h))
  | inr h => exact Or.inr (Or.inr (Or.inr (normalOpen hn U)))

private lemma chainNormal [IsIntegral X] (hn : X.IsNormal) {S : Set X} {b : Bool}
    {f : Y ⟶ X} {m C} (c : PointChain X S b Y f m C) (hb : b = true) :
    IsIntegral Y ∧ Y.IsNormal := by
  induction c with
  | nil => exact ⟨inferInstance, hn⟩
  | ordinary => contradiction
  | normalized => exact ⟨integral_normalization _, normal_normalization _⟩
  | transport prev e ih =>
    obtain ⟨hi, h⟩ := ih hb
    have := IsIntegral.of_isIso e.inv
    exact ⟨this, normalOfStalkIso e.hom (fun _ => inferInstance) h⟩

private lemma stalkRange {x : X} (U : X.Opens) (hx : x ∈ U)
    (t : Spec (X.presheaf.stalk x)) : X.fromSpecStalk x t ∈ U := by
  have h : X.fromSpecStalk x t ∈ Set.range (X.fromSpecStalk x) := ⟨t, rfl⟩
  rw [Scheme.range_fromSpecStalk] at h
  exact (show X.fromSpecStalk x t ⤳ x from h).mem_open U.isOpen hx

private lemma other {Z A : Scheme.{u}} {z w : X} (hz : IsClosed ({z} : Set X))
    (hw : w ≠ z) {f : Y ⟶ X} {a : A ⟶ Spec (X.presheaf.stalk w)} {i : A ⟶ Y}
    (sq : IsPullback i a f (X.fromSpecStalk w)) (q : Z ⟶ Y)
    (U : Y.Opens) [IsIso (q ∣_ U)] (hu : ∀ y, f y ≠ z → y ∈ U) :
    ∃ k, IsPullback k a (q ≫ f) (X.fromSpecStalk w) := by
  have hi (x : A) : i x ∈ U := by
    apply hu
    rw [← Scheme.Hom.comp_apply, sq.w, Scheme.Hom.comp_apply]
    exact stalkRange (x := w) ⟨_, hz.isOpen_compl⟩ hw (a x)
  obtain ⟨k, hk⟩ := avoid q U i hi
  exact ⟨k, by simpa only [Category.id_comp] using hk.paste_vert sq⟩

private lemma integralBlow [IsIntegral Y] (p : Y) [Nonempty (pointBlowup Y p).left] :
    IsIntegral (pointBlowup Y p).left := by
  apply (SchemeFoundations.SmoothSurfaceComponents.integralBlowup (pointIdeal Y p) ?_).1
  intro h
  have e := Scheme.IdealSheafData.support_eq_top_iff.mp h
  have hem : IsEmpty (pointBlowup Y p).left := by
    unfold pointBlowup
    rw [e]
    exact Blowup.universal.2.2.1 Y
  exact hem.false (Classical.arbitrary _)

private lemma step {z : X} (hz : IsClosed ({z} : Set X)) {f : Y ⟶ X}
    {g : T ⟶ Spec (X.presheaf.stalk z)} {j : T ⟶ Y}
    (sq : IsPullback j g f (X.fromSpecStalk z)) (p : T)
    (hc : IsClosed ({p} : Set T)) (hp : g p = closedPoint (X.presheaf.stalk z)) :
    f (j p) = z ∧ IsClosed ({j p} : Set Y) ∧
    ∃ k, IsPullback k ((pointBlowup T p).hom ≫ g)
      ((pointBlowup Y (j p)).hom ≫ f) (X.fromSpecStalk z) := by
  obtain ⟨he, h⟩ := (fibre z hz sq).2.2 p hp hc
  have : Flat j := MorphismProperty.of_isPullback sq.flip (fromSpecStalk_flat X z)
  have : IsPreimmersion j := MorphismProperty.of_isPullback sq.flip inferInstance
  obtain ⟨k, hk⟩ := blow j p h
  exact ⟨he, h, k, hk.paste_vert sq⟩

theorem concatenate : Specs.GeoVolumeTwo.GlobalSteps.concatenate.{u} := by
  intro X _ hn z hz S hS b Y f m C c hC hzC T g n seq
  obtain ⟨B, chain⟩ := seq
  induction chain with
  | nil b =>
    let U : X.Opens := ⟨_, hC.isOpen_compl⟩
    have : IsIso (f ∣_ U) := off hn c U disjoint_compl_left
    obtain ⟨j, hj⟩ := avoid f U (X.fromSpecStalk z) (stalkRange U hzC)
    exact ⟨Y, f, C, c, Set.Subset.rfl, Set.subset_insert _ _, hC, ⟨j, hj⟩,
      fun _ _ _ _ i hi => ⟨i, hi⟩⟩
  | @transport b T g n B prev Z e ih =>
    obtain ⟨W, h, D, d, sub, sub', hd, ⟨j, hj⟩, rest⟩ := ih c
    refine ⟨W, h, D, d, sub, sub', hd, ⟨e.hom ≫ j, ?_⟩, rest⟩
    exact hj.of_iso e.symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  | @ordinary T g n B prev p hc hp ih =>
    obtain ⟨W, h, D, d, sub, sub', hd, ⟨j, hj⟩, rest⟩ := ih c
    obtain ⟨he, hcl, k, hk⟩ := step hz hj p hc hp
    have d' := d.ordinary (j p) hcl (he.symm ▸ hS)
    refine ⟨_, _, _, d', sub.trans (Set.subset_insert _ _), ?_, ?_, ⟨k, hk⟩, ?_⟩
    · rw [he]
      exact Set.insert_subset (Set.mem_insert _ _) sub'
    · rw [he]
      exact hz.union hd
    · intro w hw A a i hi
      obtain ⟨r, hr⟩ := rest w hw a i hi
      let U : W.Opens := (pointIdeal W (j p)).support.compl
      have : IsIso ((pointBlowup W (j p)).hom ∣_ U) := Blowup.universal.2.1 _ _
      apply other hz hw hr _ U
      intro y hy
      change y ∉ ((pointIdeal W (j p)).support : Set W)
      rw [pointIdeal, Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hcl.closure_eq]
      rintro rfl
      exact hy he
  | @normalized T g n B prev p hc hp hlocal ih =>
    obtain ⟨W, h, D, d, sub, sub', hd, ⟨j, hj⟩, rest⟩ := ih c
    obtain ⟨he, hcl, k, hk⟩ := step hz hj p hc hp
    obtain ⟨hint, hnW⟩ := chainNormal hn d rfl
    have : Nonempty (pointBlowup W (j p)).left := ⟨k (Classical.arbitrary _)⟩
    have := integralBlow (j p)
    have : Flat k := MorphismProperty.of_isPullback hk.flip (fromSpecStalk_flat X z)
    have : IsPreimmersion k := MorphismProperty.of_isPullback hk.flip inferInstance
    obtain ⟨l, hl⟩ := normalize k
    have d' := d.normalized (j p) hcl (he.symm ▸ hS)
    refine ⟨_, _, _, d', sub.trans (Set.subset_insert _ _), ?_, ?_,
      ⟨l, hl.paste_vert hk⟩, ?_⟩
    · rw [he]
      exact Set.insert_subset (Set.mem_insert _ _) sub'
    · rw [he]
      exact hz.union hd
    · intro w hw A a i hi
      obtain ⟨r, hr⟩ := rest w hw a i hi
      let U : W.Opens := ⟨_, hcl.isOpen_compl⟩
      let q := fromNormalization (pointBlowup W (j p)).left ≫ (pointBlowup W (j p)).hom
      have hq : PointChain W Set.univ true _ q 1 {j p} := by
        simpa [q] using
          (PointChain.nil (X := W) (S := Set.univ) true).normalized (j p) hcl trivial
      have : IsIso (q ∣_ U) := off hnW hq U disjoint_compl_left
      rw [← Category.assoc]
      apply other hz hw hr q U
      intro y hy
      exact fun (ey : y = j p) => hy ((congrArg h ey).trans he)

theorem globalize : Specs.GeoVolumeTwo.GlobalSteps.globalize.{u} := by
  intro X _ hn z hz b T g n seq
  obtain ⟨Y, f, D, d, _, sub, _, sq, _⟩ := concatenate hn z hz (Set.mem_singleton z)
    (PointChain.nil b) isClosed_empty (Set.notMem_empty _) seq
  rw [zero_add] at d
  refine ⟨Y, f, ⟨D, d⟩, sq, off hn d _ ?_⟩
  exact disjoint_compl_left.mono_right (by simpa using sub)

end GeoVolumeTwo.GlobalSteps
