import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ReducedClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace SchemeFoundations.ReducedClosedSubschemes

open Specs.SchemeFoundations.ReducedClosedSubschemes
open Scheme.IdealSheafData

noncomputable section

def reducedClosedSubscheme : reducedClosedSubschemeType.{u} :=
  Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedSubscheme

def reducedClosedImmersion : reducedClosedImmersionType.{u} :=
  Specs.SchemeFoundations.ReducedClosedSubschemes.reducedClosedImmersion

def reduction : reductionType.{u} :=
  Specs.SchemeFoundations.ReducedClosedSubschemes.reduction

def reductionι : reductionιType.{u} :=
  Specs.SchemeFoundations.ReducedClosedSubschemes.reductionι

theorem isReduced_iff_stalks :
    Specs.SchemeFoundations.ReducedClosedSubschemes.isReduced_iff_stalks.{u} := by
  intro X
  constructor
  · intro h x
    exact isReduced_stalk_of_isReduced X x
  · intro h
    exact isReduced_of_isReduced_stalk X

theorem isReduced_iff_affine_sections :
    Specs.SchemeFoundations.ReducedClosedSubschemes.isReduced_iff_affine_sections.{u} := by
  intro X
  constructor
  · intro h U
    exact IsReduced.component_reduced U.1
  · intro h
    let cover := X.openCoverOfIsOpenCover (fun U : X.affineOpens => U.1)
      (iSup_affineOpens_eq_top X)
    refine @IsReduced.of_openCover X cover (fun U => ?_)
    change X.affineOpens at U
    change IsReduced U.1.toScheme
    let e := U.2.isoSpec
    exact @isReduced_of_isOpenImmersion _ _ e.hom (IsOpenImmersion.of_isIso e.hom)
      ((affine_isReduced_iff Γ(X, U.1)).2 (h U))

theorem vanishingIdeal_on_affine :
    Specs.SchemeFoundations.ReducedClosedSubschemes.vanishingIdeal_on_affine.{u} := by
  intro X W U I h
  rw [vanishingIdeal_ideal]
  change PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (W : Set X)) = I.radical
  exact (congrArg PrimeSpectrum.vanishingIdeal h).trans
    (PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical I)

theorem vanishingIdeal_on_basic_open :
    Specs.SchemeFoundations.ReducedClosedSubschemes.vanishingIdeal_on_basic_open.{u} := by
  intro X W U s
  exact (vanishingIdeal W).map_ideal_basicOpen U s

private theorem reduced_of_radical {X : Scheme.{u}} (I : X.IdealSheafData)
    (hI : ∀ U, (I.ideal U).IsRadical) : IsReduced I.subscheme := by
  let cover := I.subschemeCover.openCover
  refine @IsReduced.of_openCover I.subscheme cover (fun U => ?_)
  change X.affineOpens at U
  exact (affine_isReduced_iff (CommRingCat.of (Γ(X, U) ⧸ I.ideal U))).2
    ((Ideal.isRadical_iff_quotient_reduced (I.ideal U)).1 (hI U))

theorem reduced_closed_structure :
    Specs.SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure.{u} := by
  intro X W
  let I := vanishingIdeal W
  change IsReduced I.subscheme ∧ IsClosedImmersion I.subschemeι ∧
    Set.range I.subschemeι = (W : Set X) ∧ _
  refine ⟨reduced_of_radical I (fun U => ?_), inferInstance, ?_, ?_⟩
  · rw [show I = vanishingIdeal W from rfl, vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  · rw [range_subschemeι, coe_support_vanishingIdeal]
  · intro U
    have h := ClosedSubschemes.subscheme_affine_description I.subschemeι U
    rwa [ker_subschemeι] at h

theorem reduced_closed_structure_unique :
    Specs.SchemeFoundations.ReducedClosedSubschemes.reduced_closed_structure_unique.{u} := by
  intro Z X W i hi hZ hW
  have hs : i.ker.support = W := by
    apply SetLike.coe_injective
    rw [i.support_ker, hW, W.isClosed.closure_eq]
  have hrad : i.ker.radical = i.ker := by
    apply Scheme.IdealSheafData.ext
    funext U
    rw [radical_ideal, i.ker_apply, Ideal.radical_eq_iff]
    intro a ha
    obtain ⟨n, hn⟩ := ha
    rw [RingHom.mem_ker, map_pow] at hn
    exact RingHom.mem_ker.mpr (IsNilpotent.mk _ _ hn).eq_zero
  have hk : i.ker = vanishingIdeal W := by
    rw [← hs, vanishingIdeal_support, hrad]
  let j := (vanishingIdeal W).subschemeι
  have hji : j.ker = i.ker := by
    rw [show j.ker = (vanishingIdeal W).subschemeι.ker from rfl, ker_subschemeι, hk]
  let g := IsClosedImmersion.lift j i hji.le
  have : IsIso g := IsClosedImmersion.isIso_lift j i hji
  change ∃! e : Z ≅ (vanishingIdeal W).subscheme, e.hom ≫ j = i
  have hg : g ≫ j = i := IsClosedImmersion.lift_fac j i hji.le
  refine ⟨asIso g, hg, ?_⟩
  intro e he
  apply Iso.ext
  change e.hom = g
  rw [← cancel_mono j, he, hg]

theorem reduction_properties :
    Specs.SchemeFoundations.ReducedClosedSubschemes.reduction_properties.{u} := by
  intro X
  change IsReduced X.nilradical.subscheme ∧ IsClosedImmersion X.nilradical.subschemeι ∧
    ∃ e : X.nilradical.subscheme ≃ₜ X, ∀ x, e x = X.nilradical.subschemeι x
  refine ⟨reduced_of_radical X.nilradical (fun U => ?_), inferInstance, ?_⟩
  · rw [Scheme.nilradical, radical_ideal]
    exact Ideal.radical_isRadical _
  · have hs : Function.Surjective X.nilradical.subschemeι := by
      rw [← Set.range_eq_univ, range_subschemeι, X.support_nilradical]
      rfl
    exact ⟨X.nilradical.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective hs,
      fun _ => rfl⟩

theorem reduction_universal :
    Specs.SchemeFoundations.ReducedClosedSubschemes.reduction_universal.{u} := by
  intro Y X hY f
  change ∃! g : Y ⟶ X.nilradical.subscheme, g ≫ X.nilradical.subschemeι = f
  have hk : X.nilradical.subschemeι.ker ≤ f.ker := by
    rw [ker_subschemeι]
    apply le_ofIdeals_iff.mpr
    intro U a ha
    rw [Scheme.nilradical, radical_ideal, ideal_bot, Ideal.mem_radical_iff] at ha
    obtain ⟨n, hn⟩ := ha
    have hn' : a ^ n = 0 := Ideal.mem_bot.mp hn
    exact RingHom.mem_ker.mpr ((IsNilpotent.mk _ _ hn').map (f.app U).hom).eq_zero
  refine ⟨IsClosedImmersion.lift _ _ hk, IsClosedImmersion.lift_fac _ _ hk, ?_⟩
  intro g hg
  rw [← cancel_mono X.nilradical.subschemeι, hg, IsClosedImmersion.lift_fac]

theorem dual_numbers_example :
    Specs.SchemeFoundations.ReducedClosedSubschemes.dual_numbers_example.{u} := by
  intro k hk
  let I : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ 2}
  have hε : epsilon k ^ 2 = 0 := by
    change (Ideal.Quotient.mk I Polynomial.X) ^ 2 = 0
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hε_ne : epsilon k ≠ 0 := by
    change Ideal.Quotient.mk I Polynomial.X ≠ 0
    intro h
    have hdiv : (Polynomial.X : Polynomial k) ^ 2 ∣ Polynomial.X :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hcoeff := Polynomial.X_pow_dvd_iff.mp hdiv 1 (by decide)
    simp at hcoeff
  have hI : ∀ p : Polynomial k, p ∈ I → Polynomial.constantCoeff p = 0 := by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    simp
  let f : DualNumbers k →+* k := Ideal.Quotient.lift I Polynomial.constantCoeff hI
  have hf : Function.Surjective f := by
    intro a
    exact ⟨Ideal.Quotient.mk I (Polynomial.C a), by simp [f]⟩
  have hmax := RingHom.ker_isMaximal_of_surjective f hf
  let p : PrimeSpectrum (DualNumbers k) := ⟨RingHom.ker f, hmax.isPrime⟩
  have hp (q : PrimeSpectrum (DualNumbers k)) : q = p := by
    apply PrimeSpectrum.ext
    refine (hmax.eq_of_le q.isPrime.ne_top ?_).symm
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I) a
    have hb : b ∈ Ideal.span {(Polynomial.X : Polynomial k)} := by
      rw [← Polynomial.ker_constantCoeff, RingHom.mem_ker]
      simpa [f, RingHom.mem_ker] using ha
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
    have hq : epsilon k ∈ q.asIdeal :=
      q.isPrime.mem_of_pow_mem 2 (hε.symm ▸ q.asIdeal.zero_mem)
    rw [map_mul]
    exact q.asIdeal.mul_mem_right _ hq
  let : Unique (PrimeSpectrum (DualNumbers k)) := ⟨⟨p⟩, hp⟩
  refine ⟨⟨p, trivial, fun q _ => hp q⟩, ⟨Homeomorph.homeomorphOfUnique
    (PrimeSpectrum (DualNumbers k)) (PrimeSpectrum k)⟩, hε_ne, hε, ?_⟩
  rintro ⟨e⟩
  let e' : DualNumbers k ≃+* k :=
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumbers k))).commRingCatIsoToRingEquiv.symm.trans
      e).trans (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
  have hImage : IsNilpotent (e' (epsilon k)) := (IsNilpotent.mk _ 2 hε).map e'
  exact hε_ne (e'.injective (hImage.eq_zero.trans e'.map_zero.symm))

end

end SchemeFoundations.ReducedClosedSubschemes
