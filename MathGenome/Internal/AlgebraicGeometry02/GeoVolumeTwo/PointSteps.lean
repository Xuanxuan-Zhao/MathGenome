import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PointSteps
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Blowup
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Normalization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.BlowingUpRegularSurfacePoints (pointIdeal)
open Specs.SchemeFoundations.IntegralSchemeNormalization
open SchemeFoundations.NormalizationAffineComparison
open SchemeFoundations.NormalizationDominantFactorization

universe u
noncomputable section
namespace GeoVolumeTwo.PointSteps

abbrev PointSequence : Specs.GeoVolumeTwo.PointSteps.sequenceType.{u} :=
  @GeoVolumeTwo.PointSequence.{u}

abbrev Dominates : Specs.GeoVolumeTwo.PointSteps.dominatesType.{u} :=
  @GeoVolumeTwo.Dominates.{u}

variable {X Y T : Scheme.{u}}

private lemma normalOpenImmersion (j : T ⟶ Y) [IsOpenImmersion j] [IsIntegral T]
    (h : Y.IsNormal) : T.IsNormal := by
  intro x
  let : IsDomain (Y.presheaf.stalk (j x)) := (h _).1
  let : IsIntegrallyClosed (Y.presheaf.stalk (j x)) := (h _).2
  exact ⟨inferInstance, IsIntegrallyClosed.of_equiv
    (asIso (j.stalkMap x)).commRingCatIsoToRingEquiv⟩

/-- A normalization localizes along any nonempty open immersion.
Both directions of the comparison are obtained by dominant factorization. -/
lemma normalizationSquare [IsIntegral T] [IsIntegral Y] (j : T ⟶ Y) [IsOpenImmersion j] :
    ∃ i, IsPullback i (fromNormalization T) (fromNormalization Y) j := by
  let a := fromNormalization T
  let b := fromNormalization Y
  let r := pullback.fst b j
  let s := pullback.snd b j
  have : IsIntegral (normalization T) := integral_normalization T
  have : IsIntegral (normalization Y) := integral_normalization Y
  have : Surjective a := ⟨surjective_fromNormalization T⟩
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  obtain ⟨i, hi, _⟩ := existsUnique_factorization_of_isIntegral (normal_normalization T) (a ≫ j)
  let l := pullback.lift i a hi
  have lr : l ≫ r = i := pullback.lift_fst _ _ _
  have ls : l ≫ s = a := pullback.lift_snd _ _ _
  have : Nonempty ↥(pullback b j) := ⟨l (Classical.arbitrary (normalization T))⟩
  have : IsIntegral (pullback b j) := isIntegral_of_isOpenImmersion r
  have : IsDominant s := by
    have : IsDominant (l ≫ s) := ls.symm ▸ (inferInstance : IsDominant a)
    exact IsDominant.of_comp l s
  have hP := normalOpenImmersion r (normal_normalization Y)
  obtain ⟨k, hk, _⟩ := existsUnique_factorization_of_isIntegral hP s
  have lk : l ≫ k = 𝟙 _ := by
    apply (existsUnique_factorization_of_isIntegral (normal_normalization T) a).unique
    · rw [Category.assoc, hk, ls]
    · exact Category.id_comp _
  have kl : k ≫ l = 𝟙 _ := by
    apply pullback.hom_ext
    · change (k ≫ l) ≫ r = 𝟙 _ ≫ r
      apply (existsUnique_factorization_of_isIntegral hP (s ≫ j)).unique
      · rw [Category.assoc k l r, lr, Category.assoc, hi, ← Category.assoc, hk]
      · rw [Category.id_comp]
        exact pullback.condition
    · change (k ≫ l) ≫ s = 𝟙 _ ≫ s
      rw [Category.assoc, ls, hk, Category.id_comp]
  exact ⟨i, IsPullback.of_iso_pullback ⟨hi⟩ ⟨l,k,lk,kl⟩ lr ls⟩

private lemma blowSquare {f : Y ⟶ X} {U : X.Opens} {j : T ⟶ Y} {t : T ⟶ U.toScheme}
    (h : IsPullback j t f U.ι) (p : Y) (hc : IsClosed ({p} : Set Y)) (hp : f p ∉ U) :
    ∃ i, IsPullback i t ((pointBlowup Y p).hom ≫ f) U.ι := by
  let V : Y.Opens := (pointIdeal Y p).support.compl
  let g := (pointBlowup Y p).hom
  have hv : Set.range j ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change j x ∉ ((pointIdeal Y p).support : Set Y)
    rw [pointIdeal, Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hc.closure_eq]
    intro he
    change j x = p at he
    apply hp
    rw [← he, ← Scheme.Hom.comp_apply, h.w]
    exact (t x).property
  let k := IsOpenImmersion.lift V.ι j hv
  have : IsIso (g ∣_ V) := Blowup.universal.2.1 Y (pointIdeal Y p)
  have h₁ : IsPullback (k ≫ inv (g ∣_ V)) (𝟙 T) (g ∣_ V) k :=
    .of_vert_isIso ⟨by simp⟩
  have h₂ := h₁.paste_horiz (isPullback_morphismRestrict g V).flip
  rw [show k ≫ V.ι = j from IsOpenImmersion.lift_fac _ _ _] at h₂
  exact ⟨_, by simpa only [Category.id_comp] using h₂.paste_vert h⟩

private lemma isoSquare {f : Y ⟶ X} {U : X.Opens} {j : T ⟶ Y} {t : T ⟶ U.toScheme}
    (h : IsPullback j t f U.ι) {Z : Scheme.{u}} (e : Z ≅ Y) :
    ∃ i, IsPullback i t (e.hom ≫ f) U.ι := by
  have he : IsPullback (j ≫ e.inv) (𝟙 T) e.hom j := .of_vert_isIso ⟨by simp⟩
  exact ⟨_, by simpa only [Category.id_comp] using he.paste_vert h⟩

private lemma chainSquare [IsIntegral X] {S : Set X} {b : Bool} {f : Y ⟶ X}
    {n : ℕ} {C : Set X} (c : PointChain X S b Y f n C)
    (U : X.Opens) [Nonempty U] (hd : Disjoint (U : Set X) C) :
    if b = true ∧ 0 < n then ∃ i, IsPullback i (fromNormalization U) f U.ι
    else ∃ i, IsPullback i (𝟙 U.toScheme) f U.ι := by
  induction c with
  | nil b =>
    rw [ite_eq_right (by simp)]
    exact ⟨U.ι, .of_vert_isIso ⟨by simp⟩⟩
  | ordinary prev p hc _ ih =>
    obtain ⟨hp, hd'⟩ := Set.disjoint_insert_right.mp hd
    have h := ih hd'
    rw [ite_eq_right (by simp)] at h ⊢
    obtain ⟨_, h⟩ := h
    exact blowSquare h p hc hp
  | @normalized Y f n C prev p hc _ _ ih =>
    obtain ⟨hp, hd'⟩ := Set.disjoint_insert_right.mp hd
    have h := ih hd'
    rw [ite_eq_left ⟨rfl, Nat.succ_pos _⟩]
    by_cases hn : 0 < n
    · rw [ite_eq_left ⟨rfl, hn⟩] at h
      obtain ⟨_, h⟩ := h
      obtain ⟨j, hj⟩ := blowSquare h p hc hp
      have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
      have : IsIntegral (normalization U) := integral_normalization U
      obtain ⟨i, hi⟩ := normalizationSquare j
      let a := fromNormalization (normalization U)
      have : IsIso a := isIso_fromNormalization_of_isNormal (normal_normalization U)
      have ht : IsPullback (inv a) (𝟙 _) a (𝟙 _) := .of_vert_isIso ⟨by simp⟩
      have hs := ht.paste_horiz hi
      rw [Category.id_comp] at hs
      exact ⟨_, by simpa only [Category.id_comp] using hs.paste_vert hj⟩
    · rw [ite_eq_right (fun he => hn he.2)] at h
      obtain ⟨_, h⟩ := h
      obtain ⟨j, hj⟩ := blowSquare h p hc hp
      have : IsOpenImmersion j := MorphismProperty.of_isPullback hj.flip inferInstance
      obtain ⟨i, hi⟩ := normalizationSquare j
      exact ⟨_, by simpa only [Category.comp_id] using hi.paste_vert hj⟩
  | transport prev e ih =>
    have h := ih hd
    split at h <;> rename_i he
    · rw [ite_eq_left he]
      obtain ⟨_, h⟩ := h
      exact isoSquare h e
    · rw [ite_eq_right he]
      obtain ⟨_, h⟩ := h
      exact isoSquare h e

theorem restriction : Specs.GeoVolumeTwo.PointSteps.restriction.{u} := by
  intro X _ S b Y f n C c U hd
  have hr := (isPullback_morphismRestrict f U).flip
  cases isEmpty_or_nonempty U with
  | inl hem =>
    have : IsEmpty ↥U.toScheme := hem
    constructor
    · intro _; infer_instance
    · intro h; exact (hem.false h.some).elim
  | inr hu =>
    have h := chainSquare c U hd
    split at h
    · rename_i hp
      obtain ⟨i, hi⟩ := h
      let e := hr.isoIsPullback _ _ hi
      have he : e.hom ≫ fromNormalization U = f ∣_ U := hr.isoIsPullback_hom_snd _ _ hi
      constructor
      · rintro (hz | hb | hem | hn)
        · exact (hp.2.ne' hz).elim
        · exact (Bool.noConfusion (hp.1.symm.trans hb))
        · exact (hem.false hu.some).elim
        · have : IsIso (fromNormalization U) := isIso_fromNormalization_of_isNormal hn
          rw [← he]
          infer_instance
      · intro _ _ _
        refine ⟨e, he, fun d hd' => ?_⟩
        have : IsIntegral (normalization U) := integral_normalization U
        have : Surjective (fromNormalization U) := ⟨surjective_fromNormalization U⟩
        apply Iso.ext
        rw [← cancel_epi e.inv]
        apply (existsUnique_factorization_of_isIntegral (normal_normalization U)
          (fromNormalization U)).unique
        · rw [Category.assoc, hd', ← he, e.inv_hom_id_assoc]
        · rw [e.inv_hom_id, Category.id_comp]
    · rename_i hp
      obtain ⟨i, hi⟩ := h
      constructor
      · intro _
        rw [← hr.isoIsPullback_hom_snd _ _ hi]
        infer_instance
      · intro _ hb hn
        exact (hp ⟨hb, hn⟩).elim

end GeoVolumeTwo.PointSteps
