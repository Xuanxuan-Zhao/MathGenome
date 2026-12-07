import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ArtinSchreierProjectiveCharts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.GluedAffineLines
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralSchemeDimension
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Flag.ProjectiveSpaces
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.RingTheory.KrullDimension.Polynomial

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.GluedAffineLines
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RelativeDifferentialRamification
open Polynomial TopologicalSpace

namespace SchemeFoundations.ArtinSchreierProjectiveCharts

noncomputable section

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

universe u

variable (k : Type u) [Field k] (p : ℕ)

private abbrev denominator : Polynomial k := 1 - X ^ (p - 1)
private abbrev ReciprocalRing := Localization.Away (denominator k p)
private abbrev t : ReciprocalRing k p := algebraMap (Polynomial k) (ReciprocalRing k p) X
private abbrev reciprocalValue : ReciprocalRing k p :=
  t k p ^ p * IsLocalization.Away.invSelf (denominator k p)

private abbrev specMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :=
  Spec.map (CommRingCat.ofHom f)

private abbrev polynomialMap (R : Type u) [CommRing R] [Algebra k R] (v : R) :=
  specMap (aeval v : Polynomial k →ₐ[k] R).toRingHom

private abbrev localizationMap {R : Type u} [CommRing R] (d : R) :=
  specMap (algebraMap R (Localization.Away d))

private abbrev overlapRing := Localization.Away (t k p)
private abbrev s : overlapRing k p := algebraMap (ReciprocalRing k p) (overlapRing k p) (t k p)

private def sUnit : (overlapRing k p)ˣ where
  val := s k p
  inv := IsLocalization.Away.invSelf (t k p)
  val_inv := IsLocalization.Away.mul_invSelf _
  inv_val := mul_comm _ _ |>.trans (IsLocalization.Away.mul_invSelf _)

private def laurentEval (R : Type u) [CommRing R] [Algebra k R] (v : Rˣ) :
    LaurentPolynomial k →ₐ[k] R where
  __ := LaurentPolynomial.eval₂ (algebraMap k R) v
  commutes' := LaurentPolynomial.eval₂_C _ v

private theorem laurentEval_toLaurent (R : Type u) [CommRing R] [Algebra k R]
    (v : Rˣ) (r : Polynomial k) :
    laurentEval k R v (Polynomial.toLaurent r) = aeval (v : R) r :=
  LaurentPolynomial.eval₂_toLaurent _ _ _

private theorem laurentEval_invert_toLaurent (R : Type u) [CommRing R] [Algebra k R]
    (v : Rˣ) (r : Polynomial k) :
    laurentEval k R v ((LaurentPolynomial.invert (R := k)) (Polynomial.toLaurent r)) =
      aeval (↑v⁻¹ : R) r := by
  let incl : Polynomial k →ₐ[k] LaurentPolynomial k :=
    { __ := Polynomial.toLaurent
      commutes' := Polynomial.toLaurent_C }
  have h : (laurentEval k R v).comp (LaurentPolynomial.invert.toAlgHom.comp incl) =
      aeval (↑v⁻¹ : R) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, aeval_X, AlgEquiv.coe_toAlgHom]
    change LaurentPolynomial.eval₂ (algebraMap k R) v
      (LaurentPolynomial.invert (Polynomial.toLaurent X)) = _
    rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
    exact (LaurentPolynomial.eval₂_T_neg_n _ v 1).trans (pow_one _)
  exact DFunLike.congr_fun h r

private theorem puncture_eval (R : Type u) [CommRing R] [Algebra k R] (v : Rˣ) :
    specMap (laurentEval k R v).toRingHom ≫ punctureInclusion k =
      polynomialMap k R (v : R) := by
  rw [SchemeFoundations.GluedAffineLines.puncture_inclusion_eq_spec_map k, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (laurentEval_toLaurent k R v))

private theorem puncture_eval_invert (R : Type u) [CommRing R] [Algebra k R] (v : Rˣ) :
    specMap (laurentEval k R v).toRingHom ≫ (overlapIso k .inversion).hom ≫
      punctureInclusion k = polynomialMap k R (↑v⁻¹ : R) := by
  rw [SchemeFoundations.GluedAffineLines.puncture_inclusion_eq_spec_map k]
  change specMap (laurentEval k R v).toRingHom ≫
    specMap LaurentPolynomial.invert.toRingEquiv.toRingHom ≫
    specMap Polynomial.toLaurent = _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext (laurentEval_invert_toLaurent k R v))

private theorem map_denominator :
    algebraMap (Polynomial k) (ReciprocalRing k p) (denominator k p) = 1 - t k p ^ (p - 1) := by
  rw [map_sub, map_one, map_pow]

private theorem reciprocal_mul_denominator :
    reciprocalValue k p * (1 - t k p ^ (p - 1)) = t k p ^ p := by
  rw [← map_denominator, mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
    IsLocalization.Away.mul_invSelf, mul_one]

private theorem reciprocal_overlap_mul (hp : 1 ≤ p) :
    algebraMap (ReciprocalRing k p) (overlapRing k p) (reciprocalValue k p) *
      ((↑(sUnit k p)⁻¹ : overlapRing k p) ^ p - ↑(sUnit k p)⁻¹) = 1 := by
  let v := sUnit k p
  let invd := algebraMap (ReciprocalRing k p) (overlapRing k p)
    (IsLocalization.Away.invSelf (denominator k p))
  have hd : (1 - (v : overlapRing k p) ^ (p - 1)) * invd = 1 := by
    have h := IsLocalization.Away.mul_invSelf (S := ReciprocalRing k p) (denominator k p)
    rw [map_denominator] at h
    change (1 - (algebraMap (ReciprocalRing k p) (overlapRing k p) (t k p)) ^ (p - 1)) *
      algebraMap (ReciprocalRing k p) (overlapRing k p)
        (IsLocalization.Away.invSelf (denominator k p)) = 1
    simpa only [map_mul, map_sub, map_one, map_pow] using
      congrArg (fun a : ReciprocalRing k p =>
        algebraMap (ReciprocalRing k p) (overlapRing k p) a) h
  have hv : (v : overlapRing k p) * ↑v⁻¹ = 1 := v.val_inv
  have hvp : (v : overlapRing k p) ^ p * (↑v⁻¹ : overlapRing k p) ^ p = 1 := by
    rw [← mul_pow, hv, one_pow]
  have hvp' : (v : overlapRing k p) ^ p * ↑v⁻¹ = (v : overlapRing k p) ^ (p - 1) := by
    have he : (v : overlapRing k p) ^ p = (v : overlapRing k p) ^ (p - 1) * v :=
      (congrArg (fun n : ℕ => (v : overlapRing k p) ^ n) (Nat.sub_add_cancel hp)).symm.trans
        (pow_succ _ _)
    rw [he, mul_assoc, hv, mul_one]
  change algebraMap (ReciprocalRing k p) (overlapRing k p)
      (t k p ^ p * IsLocalization.Away.invSelf (denominator k p)) * _ = _
  rw [map_mul, map_pow]
  change ((v : overlapRing k p) ^ p * invd) *
    ((↑v⁻¹ : overlapRing k p) ^ p - ↑v⁻¹) = 1
  calc
    _ = ((v : overlapRing k p) ^ p * (↑v⁻¹ : overlapRing k p) ^ p -
        (v : overlapRing k p) ^ p * ↑v⁻¹) * invd := by ring
    _ = 1 := by rw [hvp, hvp', hd]

private theorem polynomialMap_comp {R T : Type u} [CommRing R] [CommRing T]
    [Algebra k R] [Algebra k T] (f : R →ₐ[k] T) (v : R) :
    specMap f.toRingHom ≫ polynomialMap k R v = polynomialMap k T (f v) := by
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (aeval_algHom f v).symm

private abbrev lineChart {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) (b : Bool) :=
  chart k .inversion b ≫ e.hom

private instance chart_open {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) (b : Bool) :
    IsOpenImmersion (lineChart k e b) := by
  have h : IsOpenImmersion (chart k .inversion b) :=
    (SchemeFoundations.GluedAffineLines.charts_are_open_and_cover k .inversion).1 b
  have hs : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  exact IsOpenImmersion.comp (chart k .inversion b) e.hom

private theorem chart_overlap {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    punctureInclusion k ≫ lineChart k e false =
      (overlapIso k .inversion).hom ≫ punctureInclusion k ≫ lineChart k e true := by
  have h := (SchemeFoundations.GluedAffineLines.overlap_is_pullback k .inversion).w
  have h' := congrArg (fun f => f ≫ e.hom) h
  simpa only [lineChart, Category.assoc] using h'

private theorem overlap_formulas (hp : 1 ≤ p) {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    polynomialMap k (overlapRing k p) (↑(sUnit k p)⁻¹) ≫
        polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X) ≫ lineChart k e false =
      localizationMap (t k p) ≫ polynomialMap k (ReciprocalRing k p) (reciprocalValue k p) ≫
        lineChart k e true := by
  let A := overlapRing k p
  let v := sUnit k p
  let U : A := algebraMap (ReciprocalRing k p) A (reciprocalValue k p)
  let Z : A := (↑v⁻¹ : A) ^ p - ↑v⁻¹
  let w : Aˣ := ⟨Z, U, mul_comm _ _ |>.trans (reciprocal_overlap_mul k p hp),
    reciprocal_overlap_mul k p hp⟩
  rw [← Category.assoc (polynomialMap k A (↑v⁻¹)) (polynomialMap k (Polynomial k) (X ^ p - X)),
    polynomialMap_comp, ← Category.assoc (localizationMap (t k p))
      (polynomialMap k (ReciprocalRing k p) (reciprocalValue k p))]
  change polynomialMap k A (aeval (↑v⁻¹ : A) ((X : Polynomial k) ^ p - X)) ≫ _ =
    (specMap (IsScalarTower.toAlgHom k (ReciprocalRing k p) A).toRingHom ≫
      polynomialMap k (ReciprocalRing k p) (reciprocalValue k p)) ≫ _
  rw [polynomialMap_comp, map_sub, map_pow, aeval_X]
  change polynomialMap k A (w : A) ≫ _ = polynomialMap k A (↑w⁻¹ : A) ≫ _
  rw [← puncture_eval, ← puncture_eval_invert]
  simpa only [Category.assoc] using
    congrArg (fun f => specMap (laurentEval k A w).toRingHom ≫ f) (chart_overlap k e)

private theorem localizationMap_polynomial (d : Polynomial k) :
    localizationMap d = polynomialMap k (Localization.Away d)
      (algebraMap (Polynomial k) (Localization.Away d) X) := by
  apply congrArg (fun f => specMap f)
  exact congrArg AlgHom.toRingHom (Polynomial.algHom_ext
    (f := IsScalarTower.toAlgHom k (Polynomial k) (Localization.Away d)) (aeval_X _).symm)

private theorem chart_overlap_range {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    (lineChart k e true) ⁻¹ᵁ (lineChart k e false).opensRange = puncturedOpen k := by
  have hfalse : IsOpenImmersion (lineChart k e false) := chart_open k e false
  have htrue : IsOpenImmersion (lineChart k e true) := chart_open k e true
  ext x
  change lineChart k e true x ∈ Set.range (lineChart k e false) ↔
    x ∈ (puncturedOpen k : Set (affineLine k))
  have hr :
      Set.range (punctureInclusion k ≫ lineChart k e true) =
        Set.range (lineChart k e false) ∩ Set.range (lineChart k e true) := by
    have h := (SchemeFoundations.GluedAffineLines.overlap_eq_intersection k .inversion).2
    change Set.range (e.hom ∘ (punctureInclusion k ≫ chart k .inversion true)) =
      Set.range (e.hom ∘ chart k .inversion false) ∩ Set.range (e.hom ∘ chart k .inversion true)
    have hi : Function.Injective e.hom := e.hom.homeomorph.injective
    simp only [Set.range_comp]
    rw [h, Set.image_inter hi]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hr.ge ⟨hx, x, rfl⟩
    have hxy : punctureInclusion k y = x := (lineChart k e true).isOpenEmbedding.injective hy
    rw [← SchemeFoundations.GluedAffineLines.puncture_range k]
    exact ⟨y, hxy⟩
  · intro hx
    rw [← SchemeFoundations.GluedAffineLines.puncture_range k] at hx
    obtain ⟨y, rfl⟩ := hx
    exact (hr.le ⟨y, rfl⟩).1

private abbrev refinedCover {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) (hp : 1 < p) :
    P.OpenCover.{0} where
  I₀ := Bool
  X b := if b then Spec (CommRingCat.of (ReciprocalRing k p)) else affineLine k
  f
    | false => lineChart k e false
    | true => localizationMap (denominator k p) ≫ lineChart k e true
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    haveI := chart_open k e false
    haveI := chart_open k e true
    refine ⟨?_, fun b => by cases b <;> infer_instance⟩
    intro y
    obtain ⟨b, x, hx⟩ :=
      (SchemeFoundations.GluedAffineLines.charts_are_open_and_cover k .inversion).2 (e.inv y)
    have hy : lineChart k e b x = y := by
      change e.hom (chart k .inversion b x) = y
      rw [hx, ← Scheme.Hom.comp_apply, e.inv_hom_id]
      rfl
    cases b
    · exact ⟨false, x, hy⟩
    · by_cases h : (X : Polynomial k) ∈ x.asIdeal
      · have hd : denominator k p ∉ x.asIdeal := by
          intro hd
          have hm := x.asIdeal.pow_mem_of_mem h (p - 1) (Nat.sub_pos_of_lt hp)
          exact x.isPrime.ne_top (x.asIdeal.eq_top_iff_one.mpr (by
            have hs := x.asIdeal.add_mem hd hm
            rwa [sub_add_cancel] at hs))
        obtain ⟨z, hz⟩ := (PrimeSpectrum.localization_away_comap_range (ReciprocalRing k p) (denominator k p)).ge
          (show x ∈ PrimeSpectrum.basicOpen (denominator k p) from hd)
        refine ⟨true, z, ?_⟩
        change lineChart k e true (localizationMap (denominator k p) z) = y
        rw [show localizationMap (denominator k p) z = x from hz, hy]
      · obtain ⟨z, hz⟩ := (show lineChart k e true x ∈ Set.range (lineChart k e false) from
          (chart_overlap_range k e).ge h)
        exact ⟨false, z, hz.trans hy⟩

private theorem overlap_left_map {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    polynomialMap k (overlapRing k p) (↑(sUnit k p)⁻¹) ≫ lineChart k e false =
      localizationMap (t k p) ≫ localizationMap (denominator k p) ≫ lineChart k e true := by
  let A := overlapRing k p
  let v := sUnit k p
  have h :
      localizationMap (t k p) ≫ localizationMap (denominator k p) =
        polynomialMap k A (v : A) := by
    rw [localizationMap_polynomial k (denominator k p)]
    exact polynomialMap_comp k (IsScalarTower.toAlgHom k (ReciprocalRing k p) A) (t k p)
  rw [← Category.assoc (localizationMap (t k p)) (localizationMap (denominator k p)), h]
  have hi : specMap (laurentEval k A v⁻¹).toRingHom ≫ (overlapIso k .inversion).hom ≫
      punctureInclusion k = polynomialMap k A (v : A) := by
    simpa only [inv_inv] using puncture_eval_invert k A v⁻¹
  rw [← puncture_eval k A v⁻¹, ← hi]
  have he := congrArg (fun f => specMap (laurentEval k A v⁻¹).toRingHom ≫ f) (chart_overlap k e)
  simpa only [Category.assoc] using he

private def overlapComparison {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    Spec (CommRingCat.of (overlapRing k p)) ≅
      pullback (lineChart k e false) (localizationMap (denominator k p) ≫ lineChart k e true) := by
  have hfalse := chart_open k e false
  have htrue := chart_open k e true
  apply IsOpenImmersion.isoOfRangeEq (localizationMap (t k p)) (pullback.snd _ _)
  rw [IsOpenImmersion.range_pullbackSnd]
  change _ = SetLike.coe ((localizationMap (denominator k p) ≫ lineChart k e true) ⁻¹ᵁ
    (lineChart k e false).opensRange)
  have hh : (localizationMap (denominator k p) ≫ lineChart k e true) ⁻¹ᵁ
      (lineChart k e false).opensRange = (localizationMap (denominator k p)) ⁻¹ᵁ
        ((lineChart k e true) ⁻¹ᵁ (lineChart k e false).opensRange) := rfl
  rw [hh, chart_overlap_range k e]
  exact PrimeSpectrum.localization_away_comap_range (overlapRing k p) (t k p)

@[reassoc]
private theorem overlapComparison_snd {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    (overlapComparison k p e).hom ≫ pullback.snd _ _ = localizationMap (t k p) := by
  have hfalse := chart_open k e false
  unfold overlapComparison
  exact IsOpenImmersion.isoOfRangeEq_hom_fac (localizationMap (t k p))
    (pullback.snd (lineChart k e false) (localizationMap (denominator k p) ≫ lineChart k e true)) _

@[reassoc]
private theorem overlapComparison_fst {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    (overlapComparison k p e).hom ≫ pullback.fst _ _ =
      polynomialMap k (overlapRing k p) (↑(sUnit k p)⁻¹) := by
  haveI := chart_open k e false
  rw [← cancel_mono (lineChart k e false), Category.assoc, pullback.condition,
    ← Category.assoc, overlapComparison_snd, overlap_left_map]

private theorem exists_endomorphism {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) (hp : 1 < p) :
    ∃ f : P ⟶ P,
      lineChart k e false ≫ f =
        polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X) ≫ lineChart k e false ∧
      (localizationMap (denominator k p) ≫ lineChart k e true) ≫ f =
        polynomialMap k (ReciprocalRing k p) (reciprocalValue k p) ≫ lineChart k e true := by
  let 𝒰 := refinedCover k p e hp
  let g (b : Bool) : 𝒰.X b ⟶ P := match b with
    | false => polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X) ≫ lineChart k e false
    | true => polynomialMap k (ReciprocalRing k p) (reciprocalValue k p) ≫ lineChart k e true
  have h :
      pullback.fst (𝒰.f false) (𝒰.f true) ≫ g false =
        pullback.snd (𝒰.f false) (𝒰.f true) ≫ g true := by
    change pullback.fst (lineChart k e false) (localizationMap (denominator k p) ≫
      lineChart k e true) ≫ _ = pullback.snd (lineChart k e false) (localizationMap (denominator k p) ≫
      lineChart k e true) ≫ _
    rw [← cancel_epi (overlapComparison k p e).hom, overlapComparison_fst_assoc,
      overlapComparison_snd_assoc]
    exact overlap_formulas k p hp.le e
  have hg (i j : Bool) : pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i =
      pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j := by
    cases i <;> cases j
    · have : IsOpenImmersion (𝒰.f false) := 𝒰.map_prop false
      rw [fst_eq_snd_of_mono_eq]
    · exact h
    · rw [← cancel_epi (pullbackSymmetry (𝒰.f false) (𝒰.f true)).hom]
      simpa only [← Category.assoc, pullbackSymmetry_hom_comp_fst,
        pullbackSymmetry_hom_comp_snd] using h.symm
    · have : IsOpenImmersion (𝒰.f true) := 𝒰.map_prop true
      rw [fst_eq_snd_of_mono_eq]
  exact ⟨𝒰.glueMorphisms g hg, 𝒰.ι_glueMorphisms g hg false, 𝒰.ι_glueMorphisms g hg true⟩

private theorem polynomial_image_mem_adjoin {R : Type u} [CommRing R] [Algebra k R]
    (f g : Polynomial k →ₐ[k] R) (r : Polynomial k) :
    letI : Algebra (Polynomial k) R := f.toRingHom.toAlgebra
    g r ∈ Algebra.adjoin (Polynomial k) {g X} := by
  letI : Algebra (Polynomial k) R := f.toRingHom.toAlgebra
  let T := Algebra.adjoin (Polynomial k) {g X}
  change g r ∈ T
  induction r using Polynomial.induction_on with
  | C a =>
    rw [show g (C a) = f (C a) from (g.commutes a).trans (f.commutes a).symm]
    exact T.algebraMap_mem (C a)
  | add a b ha hb =>
    rw [map_add]
    exact T.add_mem ha hb
  | monomial n a =>
    rw [map_mul, map_pow,
      show g (C a) = f (C a) from (g.commutes a).trans (f.commutes a).symm]
    exact T.mul_mem (T.algebraMap_mem (C a)) (T.pow_mem (Algebra.subset_adjoin rfl) (n + 1))

private theorem finite_of_adjoin_singleton {R T : Type u} [CommRing R] [CommRing T]
    [Algebra R T] (x : T) (hx : IsIntegral R x) (hT : Algebra.adjoin R {x} = ⊤) :
    Module.Finite R T := by
  letI := Algebra.finite_adjoin_simple_of_isIntegral hx
  exact Module.Finite.of_surjective (Algebra.adjoin R {x}).val.toLinearMap
    fun y => ⟨⟨y, hT ▸ Algebra.mem_top⟩, rfl⟩

private theorem affine_finite (hp : 1 < p) :
    IsFinite (polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X)) := by
  rw [IsFinite.SpecMap_iff]
  let φ : Polynomial k →ₐ[k] Polynomial k := aeval ((X : Polynomial k) ^ p - X)
  letI : Algebra (Polynomial k) (Polynomial k) := φ.toRingHom.toAlgebra
  change φ.toRingHom.Finite
  rw [RingHom.Finite]
  apply finite_of_adjoin_singleton X
  · refine ⟨X ^ p - (X + C (X : Polynomial k)), monic_X_pow_sub ?_, ?_⟩
    · exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast
        (show (X + C (X : Polynomial k)).natDegree < p by simpa using hp))
    · change eval₂ φ.toRingHom X (X ^ p - (X + C (X : Polynomial k))) = 0
      rw [eval₂_sub, eval₂_pow, eval₂_add, eval₂_X, eval₂_C]
      simp [φ]
  · apply top_unique
    intro r _
    exact polynomial_image_mem_adjoin k φ (AlgHom.id k (Polynomial k)) r

private theorem reciprocal_inv (hp : 1 < p) :
    (IsLocalization.Away.invSelf (denominator k p) : ReciprocalRing k p) =
      1 + t k p ^ (p - 1) + reciprocalValue k p * t k p ^ (p - 2) := by
  have h := IsLocalization.Away.mul_invSelf (S := ReciprocalRing k p) (denominator k p)
  rw [map_denominator] at h
  have hE : p + (p - 2) = (p - 1) + (p - 1) := by omega
  calc
    IsLocalization.Away.invSelf (denominator k p) =
        1 + t k p ^ (p - 1) + t k p ^ ((p - 1) + (p - 1)) *
          IsLocalization.Away.invSelf (denominator k p) := by
      rw [pow_add]
      linear_combination (1 + t k p ^ (p - 1)) * h
    _ = _ := by rw [← hE, pow_add]; unfold reciprocalValue; ring

private abbrev denominatorInverse : ReciprocalRing k p :=
  IsLocalization.Away.invSelf (denominator k p)

private theorem reciprocal_fraction (z : ReciprocalRing k p) :
    ∃ (n : ℕ) (r : Polynomial k), z = algebraMap (Polynomial k) (ReciprocalRing k p) r *
      denominatorInverse k p ^ n := by
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj (denominator k p) z
  have hprod : (algebraMap (Polynomial k) (ReciprocalRing k p) (denominator k p)) ^ n *
      denominatorInverse k p ^ n = 1 := by
    rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  exact ⟨n, r, by rw [← hr, mul_assoc, hprod, mul_one]⟩

private theorem reciprocal_finite (hp : 1 < p) :
    IsFinite (polynomialMap k (ReciprocalRing k p) (reciprocalValue k p)) := by
  rw [IsFinite.SpecMap_iff]
  let B := ReciprocalRing k p
  let l := IsScalarTower.toAlgHom k (Polynomial k) B
  let φ : Polynomial k →ₐ[k] B := aeval (reciprocalValue k p)
  letI : Algebra (Polynomial k) B := φ.toRingHom.toAlgebra
  change φ.toRingHom.Finite
  rw [RingHom.Finite]
  apply finite_of_adjoin_singleton (t k p)
  · refine ⟨X ^ p - C (X : Polynomial k) * (1 - X ^ (p - 1)), monic_X_pow_sub ?_, ?_⟩
    · have hdeg : (C (X : Polynomial k) * (1 - X ^ (p - 1))).natDegree ≤ p - 1 := by
        calc
          _ ≤ (C (X : Polynomial k)).natDegree + (1 - (X : Polynomial (Polynomial k)) ^ (p - 1)).natDegree :=
            natDegree_mul_le
          _ ≤ _ := by
            simp only [natDegree_C, zero_add]
            exact (natDegree_sub_le _ _).trans (by simp)
      have hlt : (C (X : Polynomial k) * (1 - X ^ (p - 1))).natDegree < p :=
        hdeg.trans_lt (by omega)
      exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hlt)
    · change eval₂ φ.toRingHom (t k p)
        (X ^ p - C (X : Polynomial k) * (1 - X ^ (p - 1))) = 0
      simp only [eval₂_sub, eval₂_pow, eval₂_mul, eval₂_one, eval₂_X, eval₂_C]
      change t k p ^ p - φ X * (1 - t k p ^ (p - 1)) = 0
      rw [show φ X = reciprocalValue k p from aeval_X _, reciprocal_mul_denominator, sub_self]
  · apply top_unique
    intro z _
    let T := Algebra.adjoin (Polynomial k) {t k p}
    change z ∈ T
    have ht : t k p ∈ T := Algebra.subset_adjoin rfl
    have hu : reciprocalValue k p ∈ T := by
      have hm := T.algebraMap_mem (X : Polynomial k)
      change (aeval (reciprocalValue k p) : Polynomial k →ₐ[k] B) X ∈ T at hm
      rwa [aeval_X] at hm
    have hi : denominatorInverse k p ∈ T := by
      rw [show denominatorInverse k p = _ from reciprocal_inv k p hp]
      exact T.add_mem (T.add_mem T.one_mem (T.pow_mem ht _)) (T.mul_mem hu (T.pow_mem ht _))
    obtain ⟨n, r, hr⟩ := reciprocal_fraction k p z
    rw [hr]
    exact T.mul_mem (polynomial_image_mem_adjoin k φ l r) (T.pow_mem hi n)


private theorem map_over_base {P : Scheme.{u}} (e : projectiveLineModel k ≅ P)
    (q : P ⟶ Spec (CommRingCat.of k))
    (hbase : ∀ b, lineChart k e b ≫ q = specMap (C : k →+* Polynomial k))
    (hp : 1 < p) (f : P ⟶ P)
    (h₀ : lineChart k e false ≫ f =
      polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X) ≫ lineChart k e false)
    (h₁ : (localizationMap (denominator k p) ≫ lineChart k e true) ≫ f =
      polynomialMap k (ReciprocalRing k p) (reciprocalValue k p) ≫ lineChart k e true) :
    f ≫ q = q := by
  let 𝒰 := refinedCover k p e hp
  apply 𝒰.hom_ext
  intro b
  cases b
  · change lineChart k e false ≫ f ≫ q = lineChart k e false ≫ q
    rw [← Category.assoc, h₀, Category.assoc, hbase, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext ((aeval ((X : Polynomial k) ^ p - X)).commutes))
  · change (localizationMap (denominator k p) ≫ lineChart k e true) ≫ f ≫ q =
      (localizationMap (denominator k p) ≫ lineChart k e true) ≫ q
    rw [← Category.assoc (localizationMap (denominator k p) ≫ lineChart k e true) f,
      h₁, Category.assoc (polynomialMap k (ReciprocalRing k p) (reciprocalValue k p)),
      Category.assoc (localizationMap (denominator k p)), hbase, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext ((aeval (reciprocalValue k p)).commutes))

private theorem finite_endomorphism {P : Scheme.{u}} (e : projectiveLineModel k ≅ P)
    (q : P ⟶ Spec (CommRingCat.of k)) [IsProper q]
    (hp : 1 < p) (f : P ⟶ P) (hf : f ≫ q = q)
    (h₀ : lineChart k e false ≫ f =
      polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X) ≫ lineChart k e false)
    (h₁ : (localizationMap (denominator k p) ≫ lineChart k e true) ≫ f =
      polynomialMap k (ReciprocalRing k p) (reciprocalValue k p) ≫ lineChart k e true) :
    IsFinite f := by
  have : IsProper (f ≫ q) := by rw [hf]; infer_instance
  haveI : IsProper f := IsProper.of_comp f q
  haveI : LocallyQuasiFinite f := by
    refine (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyQuasiFinite.{u})
      (refinedCover k p e hp) (f := f)).mpr ?_
    intro b
    cases b
    · change LocallyQuasiFinite (lineChart k e false ≫ f)
      rw [h₀]
      haveI := affine_finite k p hp
      haveI := chart_open k e false
      infer_instance
    · change LocallyQuasiFinite ((localizationMap (denominator k p) ≫ lineChart k e true) ≫ f)
      rw [h₁]
      haveI := reciprocal_finite k p hp
      haveI := chart_open k e true
      infer_instance
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

private theorem line_proper : IsProper (projectiveSpace (Spec (CommRingCat.of k)) 1).hom := by
  let W := Fin 2 → k
  have h := LinearAlgebraicGroups.ProjectiveSpaces.projectiveSpaceProper k W
  change IsProper (LinearAlgebraicGroups.Specs.ProjectiveSpaces.coordinateProjectiveSpace k
    (ULift.{u} (Fin (Module.finrank k (Fin 2 → k))))).hom at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  obtain ⟨e⟩ := SchemeFoundations.RelativeProjectiveSpace.fieldModel k 1
  have : IsIso e.hom.left := by infer_instance
  rw [← Over.w e.hom]
  infer_instance

private abbrev lineCover {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) : P.OpenCover.{0} where
  I₀ := Bool
  X _ := affineLine k
  f := lineChart k e
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, chart_open k e⟩
    intro y
    obtain ⟨b, x, hx⟩ :=
      (SchemeFoundations.GluedAffineLines.charts_are_open_and_cover k .inversion).2 (e.inv y)
    refine ⟨b, x, ?_⟩
    change e.hom (chart k .inversion b x) = y
    rw [hx, ← Scheme.Hom.comp_apply, e.inv_hom_id]
    rfl

private theorem dense_primary_chart {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) :
    DenseRange (lineChart k e false) := by
  have hD : Dense (puncturedOpen k : Set (affineLine k)) := by
    refine (puncturedOpen k).2.dense ?_
    exact ⟨⟨⊥, Ideal.isPrime_bot⟩, X_ne_zero⟩
  intro y
  obtain ⟨b, x, rfl⟩ := (lineCover k e).exists_eq y
  cases b
  · exact subset_closure ⟨x, rfl⟩
  · apply closure_mono (t := Set.range (lineChart k e false))
      (s := lineChart k e true '' (puncturedOpen k : Set (affineLine k)))
    · rintro _ ⟨z, hz, rfl⟩
      exact (chart_overlap_range k e).ge hz
    · exact image_closure_subset_closure_image (lineChart k e true).continuous ⟨x, hD x, rfl⟩

private theorem line_integral {P : Scheme.{u}} (e : projectiveLineModel k ≅ P) : IsIntegral P := by
  have h := (IrreducibleSpace.isIrreducible_univ (affineLine k)).image
    (lineChart k e false) (lineChart k e false).continuous.continuousOn
  rw [Set.image_univ, ← isIrreducible_iff_closure, (dense_primary_chart k e).closure_range] at h
  have : IrreducibleSpace P := (irreducibleSpace_def P).mpr h
  have : IsReduced P := IsReduced.of_openCover P (lineCover k e)
  exact isIntegral_of_irreducibleSpace_of_isReduced P

private theorem line_smooth {P : Scheme.{u}} (e : projectiveLineModel k ≅ P)
    (q : P ⟶ Spec (CommRingCat.of k))
    (hbase : ∀ b, lineChart k e b ≫ q = specMap (C : k →+* Polynomial k)) :
    Smooth q := by
  refine (IsZariskiLocalAtSource.iff_of_openCover (P := @Smooth.{u}) (lineCover k e)
    (f := q)).mpr ?_
  intro b
  change Smooth (lineChart k e b ≫ q)
  rw [hbase, HasRingHomProperty.Spec_iff (P := @Smooth)]
  exact RingHom.smooth_algebraMap.mpr (Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv k PUnit.{1}))

private theorem line_dimension {P : Scheme.{u}} (q : P ⟶ Spec (CommRingCat.of k))
    [IsIntegral P] [IsProper q] (U : P.Opens) (a : affineLine k ≅ U.toScheme) :
    topologicalKrullDim P = 1 := by
  have : Nonempty U := Nonempty.map a.hom (inferInstance : Nonempty (affineLine k))
  rw [← SchemeFoundations.IntegralSchemeDimension.open_dimension k P q U,
    ← a.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq]
  change topologicalKrullDim (PrimeSpectrum (Polynomial k)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, Polynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, zero_add]

private theorem affine_dominant (hp : 1 < p) :
    IsDominant (polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X)) := by
  let w : Polynomial k := X ^ p - X
  have hd : w.natDegree = p := by
    dsimp [w]
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hp), natDegree_X_pow]
  let φ : Polynomial k →ₐ[k] Polynomial k := aeval w
  have hker : RingHom.ker φ.toRingHom = ⊥ := by
    apply (RingHom.ker_eq_bot_iff_eq_zero φ.toRingHom).mpr
    intro r hr
    have hz : r.comp w = 0 := hr
    rcases Polynomial.comp_eq_zero_iff.mp hz with h | ⟨_, h⟩
    · exact h
    · have hw := congrArg natDegree h
      rw [hd, natDegree_C] at hw
      omega
  refine ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical φ.toRingHom).mpr ?_⟩
  exact hker.trans_le bot_le

private theorem affine_unramified [Fact p.Prime] [CharP k p] :
    AlgebraicGeometry.FormallyUnramified
      (polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X)) := by
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.FormallyUnramified)]
  let R := Polynomial k
  let φ : R →ₐ[k] R := aeval ((X : R) ^ p - X)
  letI : Algebra R R := φ.toRingHom.toAlgebra
  change φ.toRingHom.FormallyUnramified
  rw [RingHom.FormallyUnramified, Algebra.FormallyUnramified.iff_comp_injective]
  intro B _ _ I hI a b hab
  by_cases hB : Subsingleton B
  · exact AlgHom.ext fun _ => Subsingleton.elim _ _
  have : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB
  let c : k →+* B := (algebraMap R B).comp C
  have : CharP B p := charP_of_injective_ringHom c.injective p
  apply AlgHom.toRingHom_injective
  apply Polynomial.ringHom_ext
  · intro z
    have h₁ := a.commutes (C z : R)
    have h₂ := b.commutes (C z : R)
    change a (φ (C z)) = _ at h₁
    change b (φ (C z)) = _ at h₂
    rw [aeval_C] at h₁ h₂
    exact h₁.trans h₂.symm
  · have hr := (a.commutes (X : R)).trans (b.commutes (X : R)).symm
    change a (φ X) = b (φ X) at hr
    rw [aeval_X, map_sub, map_pow, map_sub, map_pow] at hr
    have he := DFunLike.congr_fun hab (X : R)
    change Ideal.Quotient.mk I (a X) = Ideal.Quotient.mk I (b X) at he
    have hm : a X - b X ∈ I := Ideal.Quotient.eq.mp he
    have hs : (a X - b X) ^ 2 = 0 := by
      have h := Ideal.pow_mem_pow hm 2
      rw [hI] at h
      exact h
    have hp0 := pow_eq_zero_of_le (Fact.out : Nat.Prime p).two_le hs
    rw [sub_pow_char] at hp0
    change a X = b X
    exact sub_eq_zero.mp (by linear_combination hp0 - hr)

private theorem separable_endomorphism {P : Scheme.{u}} [IsIntegral P]
    (e : projectiveLineModel k ≅ P) (hp : 1 < p) [Fact p.Prime] [CharP k p] (f : P ⟶ P)
    [IsFinite f] (h₀ : lineChart k e false ≫ f =
      polynomialMap k (Polynomial k) ((X : Polynomial k) ^ p - X) ≫ lineChart k e false) :
    IsDominant f ∧ Separable f := by
  let j := lineChart k e false
  have : IsOpenImmersion j := chart_open k e false
  have : IsDominant j := ⟨dense_primary_chart k e⟩
  have : IsDominant (j ≫ f) := by
    rw [show j ≫ f = _ from h₀]
    have := affine_dominant k p hp
    infer_instance
  have hf : IsDominant f := IsDominant.of_comp j f
  refine ⟨hf, hf, ?_⟩
  have : AlgebraicGeometry.FormallyUnramified (j ≫ f) := by
    rw [show j ≫ f = _ from h₀]
    have h : AlgebraicGeometry.FormallyUnramified (lineChart k e false) :=
      IsZariskiLocalAtSource.of_isOpenImmersion (P := @AlgebraicGeometry.FormallyUnramified.{u}) _
    exact MorphismProperty.comp_mem @AlgebraicGeometry.FormallyUnramified _ _
      (affine_unramified k p) h
  let x := genericPoint (affineLine k)
  have hu := AlgebraicGeometry.FormallyUnramified.stalkMap (j ≫ f) x
  rw [Scheme.Hom.stalkMap_comp] at hu
  change ((j.stalkMap x).hom.comp (f.stalkMap (j x)).hom).FormallyUnramified at hu
  have hv : (f.stalkMap (j x)).hom.FormallyUnramified := by
    let i := asIso (j.stalkMap x)
    have hi : i.inv.hom.FormallyUnramified :=
      .of_surjective i.commRingCatIsoToRingEquiv.symm.surjective
    have hh := hu.comp hi
    change (i.inv.hom.comp (i.hom.hom.comp (f.stalkMap (j x)).hom)).FormallyUnramified at hh
    rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, Iso.hom_inv_id, CommRingCat.hom_id,
      RingHom.id_comp] at hh
    exact hh
  have he : j x = genericPoint P := SchemeFoundations.DivisorSpecs.generic_image j
  rw [he] at hv
  let K := P.functionField
  let F := SchemeFoundations.DivisorSpecs.functionFieldPullback f
  let τ := P.presheaf.stalkCongr
    (Inseparable.of_eq (SchemeFoundations.DivisorSpecs.generic_image f).symm)
  have hs : Function.Surjective τ.hom.hom := τ.commRingCatIsoToRingEquiv.surjective
  have hF : F.FormallyUnramified :=
    (RingHom.FormallyUnramified.of_surjective hs).comp hv
  have hE : F.EssFiniteType :=
    (RingHom.FiniteType.of_surjective _ hs).essFiniteType.comp
      (LocallyOfFiniteType.stalkMap f (genericPoint P))
  letI : Algebra K K := F.toAlgebra
  have : @Algebra.FormallyUnramified K K _ _ F.toAlgebra := hF
  have : @Algebra.EssFiniteType K K _ _ F.toAlgebra := hE
  exact @Algebra.FormallyUnramified.isSeparable K K _ _ F.toAlgebra ‹_› ‹_›

theorem artinSchreierCharts :
    Specs.SchemeFoundations.ArtinSchreierProjectiveCharts.artinSchreierCharts.{u} := by
  intro k _ _ p _ _
  dsimp only
  let S := Spec (CommRingCat.of k)
  let P := projectiveSpace S 1
  obtain ⟨C⟩ := SchemeFoundations.RelativeProjectiveSpace.standardCharts S 1
  obtain ⟨e, ha⟩ := SchemeFoundations.RelativeProjectiveSpace.projectiveLine k C
  choose a ha using ha
  have hbase (b : Bool) : lineChart k e b ≫ P.hom =
      specMap (Polynomial.C : k →+* Polynomial k) := by
    change (chart k .inversion b ≫ e.hom) ≫ (projectiveSpace S 1).hom = _
    rw [← (ha b).1, Category.assoc]
    exact (ha b).2.1
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  obtain ⟨f, h₀, h₁⟩ := exists_endomorphism k p e hp
  have hf := map_over_base k p e P.hom hbase hp f h₀ h₁
  have hproper : IsProper P.hom := line_proper k
  have hsmooth := line_smooth k e P.hom hbase
  have hintegral := line_integral k e
  have hdim := line_dimension k P.hom _ (a false)
  have hfinite := finite_endomorphism k p e P.hom hp f hf h₀ h₁
  obtain ⟨hdom, hsep⟩ := separable_endomorphism k p e hp f h₀
  have hnc : Nonconstant f := by
    have hsurj : Surjective f := surjective_of_isDominant_of_isClosed_range f
      (by simpa only [Set.image_univ] using f.isClosedMap _ isClosed_univ)
    obtain ⟨x, hx⟩ := hsurj.surj (lineChart k e false (origin k))
    obtain ⟨y, hy⟩ := hsurj.surj (lineChart k e true (origin k))
    refine ⟨x, y, ?_⟩
    rw [hx, hy]
    intro he
    exact (SchemeFoundations.GluedAffineLines.origins_distinct k .inversion)
      (e.hom.isOpenEmbedding.injective he)
  exact ⟨C, e, a, f, fun b => ⟨(ha b).1, hbase b, (ha b).2.2⟩,
    hf, h₀, h₁, hproper, hsmooth, hdim, hfinite, hnc, hintegral, hsep⟩

end

end SchemeFoundations.ArtinSchreierProjectiveCharts
