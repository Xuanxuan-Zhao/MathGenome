import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjHomogeneousQuotients
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes

/-! The canonical immersion of the projective spectrum of a homogeneous quotient. -/

noncomputable section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

namespace SchemeFoundations.ProjHomogeneousQuotients

open Specs.SchemeFoundations.ProjHomogeneousQuotients

universe u

variable {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

def quotientMap : QuotientMapType.{u} := @quotientMapValue

theorem image : Image.{u} := by
  intro B σ _ _ _ 𝒜 _ I
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    intro b hb
    change Ideal.Quotient.mk I.toIdeal b ∈ q.asHomogeneousIdeal.toIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    exact Ideal.zero_mem _
  · intro hp
    let P := p.asHomogeneousIdeal
    let q := quotientHom I
    have hP : (P.map q).comap q = P := by
      apply HomogeneousIdeal.ext
      change (P.toIdeal.map (Ideal.Quotient.mk I.toIdeal)).comap
        (Ideal.Quotient.mk I.toIdeal) = P.toIdeal
      rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hp]
    have hprime : P.toIdeal.IsPrime := p.isPrime
    have hqprime : (P.map q).toIdeal.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hp
    have hmap : (HomogeneousIdeal.irrelevant 𝒜).map q ≤
        HomogeneousIdeal.irrelevant (quotientPiece I) := by
      apply (HomogeneousIdeal.map_le_iff_le_comap q).mpr
      apply (HomogeneousIdeal.toIdeal_irrelevant_le _).mpr
      intro n hn b hb
      exact HomogeneousIdeal.mem_irrelevant_of_mem _ hn (q.2 hb)
    have hqirr : ¬ HomogeneousIdeal.irrelevant (quotientPiece I) ≤ P.map q := by
      intro h
      apply p.not_irrelevant_le
      exact ((HomogeneousIdeal.map_le_iff_le_comap q).mp (hmap.trans h)).trans (le_of_eq hP)
    refine ⟨⟨P.map q, hqprime, hqirr⟩, ?_⟩
    exact ProjectiveSpectrum.ext hP

private theorem chartMap_surjective (I : HomogeneousIdeal 𝒜) {d : ℕ} {f : B}
    (hf : f ∈ 𝒜 d) : Function.Surjective (Away.map (quotientHom I) f) := by
  intro z
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective (quotientPiece I) ((quotientHom I).2 hf) z
  obtain ⟨a, ha, rfl⟩ := hb
  exact ⟨Away.mk 𝒜 hf n a ha, Away.map_mk _ _ hf n a ha⟩

private theorem chartMap_ker (I : HomogeneousIdeal 𝒜) {d : ℕ} {f : B} (hf : f ∈ 𝒜 d) :
    RingHom.ker (Away.map (quotientHom I) f) = localizedIdeal I f := by
  -- Both conditions mean that some power of f times the homogeneous numerator lies in I.
  ext z
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  rw [RingHom.mem_ker, Away.map_mk]
  change _ = 0 ↔ (Away.mk 𝒜 hf n a ha).val ∈ I.toIdeal.map (algebraMap B (Localization.Away f))
  rw [ext_iff_val, val_zero, Away.val_mk, Away.val_mk, Localization.mk_eq_mk',
    Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff, IsLocalization.mk'_mem_map_algebraMap_iff]
  simp only [Submonoid.mem_powers_iff, Subtype.exists]
  change (∃ b, ∃ (_ : ∃ k : ℕ, (Ideal.Quotient.mk I.toIdeal f) ^ k = b),
      b * Ideal.Quotient.mk I.toIdeal a = 0) ↔
    ∃ b, (∃ k : ℕ, f ^ k = b) ∧ b * a ∈ I.toIdeal
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, hk⟩
    refine ⟨_, ⟨k, rfl⟩, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    simpa only [map_mul, map_pow] using hk
  · rintro ⟨_, ⟨k, rfl⟩, hk⟩
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    simpa only [map_mul, map_pow] using Ideal.Quotient.eq_zero_iff_mem.mpr hk

theorem chartRingQuotient : ChartRingQuotient.{u} := by
  intro B σ _ _ _ 𝒜 _ I d f hf
  let g := Away.map (quotientHom I) f
  have quotientOfKer (J : Ideal (Away 𝒜 f)) (hJ : J = RingHom.ker g) :
      ∃ e : (Away 𝒜 f ⧸ J) ≃+* Away (quotientPiece I) (quotientHom I f),
        e.toRingHom.comp (Ideal.Quotient.mk J) = g := by
    subst J
    exact ⟨RingHom.quotientKerEquivOfSurjective (chartMap_surjective I hf), rfl⟩
  exact quotientOfKer _ (chartMap_ker I hf).symm

set_option backward.isDefEq.respectTransparency false in
theorem chartQuotient : ChartQuotient.{u} := by
  intro B σ _ _ _ 𝒜 _ I d f hf hd
  obtain ⟨E, hE⟩ := chartRingQuotient I hf
  let q := quotientHom I
  let sourceChart := Proj.basicOpenIsoSpec (quotientPiece I) (q f) (q.2 hf) hd
  let targetChart := Proj.basicOpenIsoSpec 𝒜 f hf hd
  let Q := Scheme.Spec.mapIso E.toCommRingCatIso.op
  change ∃ e : (Proj.basicOpen (quotientPiece I) (q f)).toScheme ≅ _, _
  refine ⟨sourceChart ≪≫ Q, ?_⟩
  rw [← cancel_mono (Proj.basicOpen 𝒜 f).ι, ← cancel_epi sourceChart.inv]
  change sourceChart.inv ≫ (Proj.map q (irrelevant_le_map I) ∣_ Proj.basicOpen 𝒜 f) ≫
      (Proj.basicOpen 𝒜 f).ι =
    sourceChart.inv ≫ (sourceChart.hom ≫ Q.hom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (localizedIdeal I f))) ≫
      targetChart.inv ≫ (Proj.basicOpen 𝒜 f).ι
  simp only [morphismRestrict_ι, Iso.inv_hom_id_assoc, Category.assoc]
  rw [← Category.assoc sourceChart.inv]
  change Proj.awayι (quotientPiece I) (q f) (q.2 hf) hd ≫ Proj.map q (irrelevant_le_map I) =
    Spec.map (CommRingCat.ofHom E.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (localizedIdeal I f))) ≫
      Proj.awayι 𝒜 f hf hd
  rw [Proj.awayι_comp_map q (irrelevant_le_map I) hd f hf, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, hE]

theorem closedImmersion : ClosedImmersion.{u} := by
  intro B σ _ _ _ 𝒜 _ I
  let C := (Proj.affineOpenCover 𝒜).openCover
  have hCover : ⨆ i : (Σ d : PNat, 𝒜 d), Proj.basicOpen 𝒜 (i.2 : B) = ⊤ := by
    calc
      _ = ⨆ i : C.I₀, (C.f i).opensRange := by
        congr 1
        funext i
        exact (Proj.opensRange_awayι 𝒜 (i.2 : B) i.2.2 i.1.2).symm
      _ = ⊤ := C.iSup_opensRange
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion) _ hCover).mpr
  intro i
  obtain ⟨e, he⟩ := chartQuotient I i.2.2 i.1.2
  rw [he]
  have h := (SchemeFoundations.ClosedSubschemes.affine_quotient
    (CommRingCat.of (Away 𝒜 (i.2 : B))) (localizedIdeal I i.2)).1
  exact @IsClosedImmersion.comp _ _ _ e.hom _ inferInstance
    (@IsClosedImmersion.comp _ _ _ _ _ h inferInstance)

end SchemeFoundations.ProjHomogeneousQuotients
