import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveNullstellensatz
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClassicalProjectiveSets
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveDehomogenization
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.GradedAlgebra.Radical
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Nullstellensatz

namespace SchemeFoundations.ProjectiveNullstellensatz

open ClassicalProjectiveSets
open ProjectiveDehomogenization (PolynomialRing Localized dehomogenize)
open MvPolynomial (X eval homogeneousSubmodule)
open Specs.SchemeFoundations.ProjectiveNullstellensatz

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

variable {k : Type u} [Field k] {n : ℕ}

local notation "S" => PolynomialRing k n
local notation "𝒜" => homogeneousSubmodule (Fin (n + 1)) k
local notation "𝔟" => irrelevantIdeal k n

private theorem le_saturation (I : Ideal S) : I ≤ saturation I := by
  intro a ha
  exact mem_saturation_iff.mpr ⟨0, fun b _ ↦ I.mul_mem_left b ha⟩

private theorem saturation_isHomogeneous (J : ProjectiveIdeal k n) :
    (saturation J.toIdeal).IsHomogeneous 𝒜 := by
  intro d H hH
  have hpow (N : ℕ) : (𝔟 ^ N).IsHomogeneous 𝒜 := by
    induction N with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top]
      exact (⊤ : ProjectiveIdeal k n).isHomogeneous
    | succ N ih =>
      rw [pow_succ]
      exact ih.mul (irrelevantIdeal_isHomogeneous k n)
  obtain ⟨N, hN⟩ := mem_saturation_iff.mp hH
  obtain ⟨s, hs⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp (hpow N)
  let D : S := DirectSum.decompose 𝒜 H d
  have hle : 𝔟 ^ N ≤ Submodule.colon J.toIdeal ({D} : Set S) := by
    rw [hs, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨m, hm⟩ := b.property
    have hb' : (b : S) ∈ 𝔟 ^ N := hs ▸ Ideal.subset_span ⟨b, hb, rfl⟩
    change (b : S) ∈ Submodule.colon J.toIdeal ({D} : Set S)
    rw [Submodule.mem_colon]
    intro c hc
    have hc' : c = D := Set.mem_singleton_iff.mp hc
    subst c
    change (b : S) * D ∈ J.toIdeal
    rw [show (b : S) * D = (DirectSum.decompose 𝒜 ((b : S) * H) (m + d) : S) from
      (DirectSum.coe_decompose_mul_add_of_left_mem 𝒜 hm).symm]
    exact J.isHomogeneous.mem_iff.mp (hN b hb') (m + d)
  refine mem_saturation_iff.mpr ⟨N, fun b hb ↦ ?_⟩
  simpa only [smul_eq_mul] using
    (Submodule.mem_colon.mp (hle hb) D (Set.mem_singleton D))

private theorem le_vanishingIdeal_iff {J : ProjectiveIdeal k n} {W : Set (Point k n)} :
    J ≤ vanishingIdeal W ↔ W ⊆ zeroLocus J := by
  constructor
  · intro h p hp
    apply mem_zeroLocus_iff.mpr
    intro H d hH hd
    exact (mem_vanishingIdeal_iff hd).mp (h hH) p hp
  · intro h H hH
    apply (vanishingIdeal W).isHomogeneous.mem_iff.mpr
    intro d
    apply (mem_vanishingIdeal_iff (DirectSum.decompose 𝒜 H d).property).mpr
    intro p hp
    exact h hp (J.isHomogeneous.mem_iff.mp hH d)

private theorem zeroLocus_anti {I J : ProjectiveIdeal k n} (h : I ≤ J) :
    zeroLocus J ⊆ zeroLocus I :=
  fun _ hp _ hf ↦ hp (h hf)

private theorem radical_saturation_le_vanishingIdeal {J : ProjectiveIdeal k n}
    {W : Set (Point k n)} (hW : W ⊆ zeroLocus J) :
    (saturation J.toIdeal).radical ≤ (vanishingIdeal W).toIdeal := by
  let K : ProjectiveIdeal k n :=
    ⟨(saturation J.toIdeal).radical, (saturation_isHomogeneous J).radical⟩
  change K ≤ vanishingIdeal W
  apply le_vanishingIdeal_iff.mpr
  intro p hp H hH
  obtain ⟨i, hi⟩ := exists_mem_coordinateOpen p
  change p.rep i ≠ 0 at hi
  obtain ⟨e, he⟩ := Ideal.mem_radical_iff.mp (show H ∈ (saturation J.toIdeal).radical from hH)
  obtain ⟨N, hN⟩ := mem_saturation_iff.mp he
  have hXi : (X i : S) ∈ 𝔟 := Ideal.subset_span ⟨i, rfl⟩
  have hz := RingHom.mem_ker.mp (hW hp (hN (X i ^ N) (Ideal.pow_mem_pow hXi N)))
  rw [map_mul, map_pow, map_pow, MvPolynomial.eval_X] at hz
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero N hi))

variable [IsAlgClosed k]

theorem radical_saturation_isHomogeneous : RadicalSaturationIsHomogeneous.{u} := by
  intro k _ _ n J
  exact (saturation_isHomogeneous J).radical

theorem vanishingIdeal_isSaturated_radical : VanishingIdealIsSaturatedRadical.{u} := by
  intro k _ _ n W
  have h := radical_saturation_le_vanishingIdeal
    (le_vanishingIdeal_iff.mp (le_refl (vanishingIdeal W)))
  have hl := le_saturation (vanishingIdeal W).toIdeal
  exact ⟨le_antisymm (Ideal.le_radical.trans h) hl, (Ideal.radical_mono hl).trans h⟩

omit [IsAlgClosed k] in
private theorem chartPoint_mem_zeroLocus {J : ProjectiveIdeal k n}
    (i : Fin (n + 1)) {t : AffinePoint k i} (ht : t ∈ MvPolynomial.zeroLocus k (chartIdeal i J)) :
    chartPoint i t ∈ zeroLocus J := by
  change project (insertOne i t) _ ∈ zeroLocus J
  rw [mem_zeroLocus_mk]
  change J.toIdeal ≤ RingHom.ker (eval (insertOne i t))
  obtain ⟨s, hs⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp J.isHomogeneous
  rw [hs, Ideal.span_le]
  rintro _ ⟨H, hH, rfl⟩
  have hJ : (H : S) ∈ J.toIdeal := hs ▸ Ideal.subset_span ⟨H, hH, rfl⟩
  have hd : dehomogenize k i H ∈ chartIdeal i J := Ideal.subset_span ⟨H, ⟨hJ, H.property⟩, rfl⟩
  exact RingHom.mem_ker.mpr ((eval_dehomogenize i t H).symm.trans (ht _ hd))

private theorem dehomogenize_mem_radical_chartIdeal {J : ProjectiveIdeal k n}
    {H : S} (hH : H ∈ vanishingIdeal (zeroLocus J)) (i : Fin (n + 1)) :
    dehomogenize k i H ∈ (chartIdeal i J).radical := by
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)]
  intro t ht
  have hp : chartPoint i t ∈ zeroLocus (vanishingIdeal (zeroLocus J)) :=
    (le_vanishingIdeal_iff.mp le_rfl) (chartPoint_mem_zeroLocus i ht)
  change project (insertOne i t) _ ∈ zeroLocus (vanishingIdeal (zeroLocus J)) at hp
  exact (eval_dehomogenize i t H).trans ((mem_zeroLocus_mk _ _).mp hp H hH)

/-- Chartwise membership yields a power of a coordinate times a power of the equation in
the original ideal. Hence the product of the coordinate and the equation is in its radical. -/
private theorem variable_mul_mem_radical {J : ProjectiveIdeal k n} {H : S} {d : ℕ}
    (hd : H.IsHomogeneous d) (hH : H ∈ vanishingIdeal (zeroLocus J)) (i : Fin (n + 1)) :
    X i * H ∈ J.toIdeal.radical := by
  obtain ⟨e, he⟩ := Ideal.mem_radical_iff.mp (dehomogenize_mem_radical_chartIdeal hH i)
  let f := algebraMap S (Localized k i)
  let g := (ProjectiveDehomogenization.toLaurent k i).toRingHom
  have hmap : g (f (H ^ e)) ∈ (J.toIdeal.map f).map g := by
    rw [ProjectiveDehomogenization.localizedIdeal k i J.toIdeal J.isHomogeneous]
    change ProjectiveDehomogenization.toLaurent k i (f (H ^ e)) ∈ _
    rw [ProjectiveDehomogenization.toLaurentHomogeneous k i (H ^ e) (d * e) (hd.pow e)]
    apply Ideal.mul_mem_right
    apply Ideal.mem_map_of_mem
    rwa [map_pow]
  have hloc : f (H ^ e) ∈ J.toIdeal.map f := by
    have hg := Ideal.comap_map_of_bijective g (ProjectiveDehomogenization.toLaurentBijective k i)
      (I := J.toIdeal.map f)
    rw [← hg]
    exact hmap
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff
      (Submonoid.powers (X i : S)) (Localized k i) J.toIdeal (H ^ e)).mp hloc
  change X i ^ m * H ^ e ∈ J.toIdeal at hm
  refine ⟨m + e, ?_⟩
  have heq : (X i * H) ^ (m + e) = (X i ^ e * H ^ m) * (X i ^ m * H ^ e) := by
    rw [mul_pow, pow_add (X i : S), pow_add H, mul_comm (X i ^ m : S) (X i ^ e)]
    exact mul_mul_mul_comm _ _ _ _
  rw [heq]
  exact J.toIdeal.mul_mem_left (X i ^ e * H ^ m) hm

omit [IsAlgClosed k] in
private theorem mem_radical_saturation_of_variable_mul {J : Ideal S} {H : S}
    (h : ∀ i : Fin (n + 1), X i * H ∈ J.radical) : H ∈ (saturation J).radical := by
  let P : Ideal S := Ideal.span {H}
  have hle : 𝔟 * P ≤ J.radical := by
    rw [mul_comm]
    change Ideal.span {H} * 𝔟 ≤ J.radical
    rw [Ideal.span_singleton_mul_le_iff]
    have hb : 𝔟 ≤ Submodule.colon J.radical ({H} : Set S) := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change X i ∈ Submodule.colon J.radical ({H} : Set S)
      rw [Submodule.mem_colon]
      rintro a ha
      have he : a = H := Set.mem_singleton_iff.mp ha
      simpa only [he, smul_eq_mul] using h i
    intro b hb'
    simpa only [smul_eq_mul, mul_comm b] using
      (Submodule.mem_colon.mp (hb hb') H (Set.mem_singleton H))
  have hfg : (𝔟).FG := Submodule.fg_span (Set.finite_range X)
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle (hfg.mul (Submodule.fg_span_singleton H))
  change (𝔟 * Ideal.span {H}) ^ N ≤ J at hN
  rw [mul_pow, Ideal.span_singleton_pow] at hN
  exact ⟨N, mem_saturation_iff.mpr ⟨N, fun b hb ↦
    hN (Ideal.mul_mem_mul hb (Ideal.subset_span (Set.mem_singleton (H ^ N))))⟩⟩

theorem vanishingIdeal_zeroLocus_eq_radical_saturation
    {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (J : ProjectiveIdeal k n) :
    (vanishingIdeal (zeroLocus J)).toIdeal = (saturation J.toIdeal).radical := by
  apply le_antisymm _ (radical_saturation_le_vanishingIdeal Set.Subset.rfl)
  intro H hH
  apply ((saturation_isHomogeneous J).radical).mem_iff.mpr
  intro d
  exact mem_radical_saturation_of_variable_mul
    (variable_mul_mem_radical (DirectSum.decompose (homogeneousSubmodule (Fin (n + 1)) k) H d).property
      ((vanishingIdeal (zeroLocus J)).isHomogeneous.mem_iff.mp hH d))

omit [IsAlgClosed k] in
private theorem zeroLocus_vanishingIdeal_of_isClosed {W : Set (Point k n)} (hW : IsClosed W) :
    zeroLocus (vanishingIdeal W) = W := by
  apply Set.Subset.antisymm _ (le_vanishingIdeal_iff.mp le_rfl)
  obtain ⟨J, rfl⟩ := (isClosed_iff W).mp hW
  exact zeroLocus_anti (le_vanishingIdeal_iff.mpr Set.Subset.rfl)

theorem closedSetCorrespondence : ClosedSetCorrespondence := by
  intro k _ _ n
  have inverse (J : ProjectiveIdeal k n) (hs : IsSaturated J.toIdeal) (hr : J.toIdeal.IsRadical) :
      vanishingIdeal (zeroLocus J) = J := by
    apply HomogeneousIdeal.ext
    rw [vanishingIdeal_zeroLocus_eq_radical_saturation, show saturation J.toIdeal = J.toIdeal from hs,
      hr.radical]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W hW
    obtain ⟨hs, hr⟩ := vanishingIdeal_isSaturated_radical W
    exact ⟨hs, hr, zeroLocus_vanishingIdeal_of_isClosed hW⟩
  · intro J hs hr
    exact ⟨(isClosed_iff _).mpr ⟨J, rfl⟩, inverse J hs hr⟩
  · intro W Z _ hZ
    rw [le_vanishingIdeal_iff, zeroLocus_vanishingIdeal_of_isClosed hZ]
  · intro I J hs hr hs' hr'
    rw [← le_vanishingIdeal_iff, inverse J hs' hr']

theorem vanishingIdeal_empty : VanishingIdealEmpty.{u} := by
  intro k _ _ n
  apply HomogeneousIdeal.ext
  apply (Ideal.eq_top_iff_one _).mpr
  exact (mem_vanishingIdeal_iff (MvPolynomial.isHomogeneous_one _ _)).mpr (by simp)

theorem zeroLocus_empty_iff
    {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (J : ProjectiveIdeal k n) :
    zeroLocus J = ∅ ↔ (saturation J.toIdeal).radical = ⊤ := by
  rw [← vanishingIdeal_zeroLocus_eq_radical_saturation]
  constructor
  · intro h
    have he : vanishingIdeal (∅ : Set (Point k n)) = ⊤ := vanishingIdeal_empty
    rw [h, he]
    rfl
  · intro h
    have htop : vanishingIdeal (zeroLocus J) = ⊤ := HomogeneousIdeal.ext h
    rw [← zeroLocus_vanishingIdeal_of_isClosed ((isClosed_iff _).mpr ⟨J, rfl⟩), htop, zeroLocus_top]

end SchemeFoundations.ProjectiveNullstellensatz
