import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.MultiresolutionData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesOrthonormal
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Wavelets.DaubechiesSpaces
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.ContinuousMapDense

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology FourierTransform ComplexInnerProductSpace ENNReal

namespace AN06.Wavelets.Daubechies

open _root_.Specs.AN06.Wavelets.Daubechies

abbrev lowPassCoefficient := _root_.Specs.AN06.Wavelets.Daubechies.lowPassCoefficient
abbrev scalingL2 := _root_.Specs.AN06.Wavelets.Daubechies.scalingL2
abbrev scalingSpace := _root_.Specs.AN06.Wavelets.Daubechies.scalingSpace
abbrev scalingProjection := _root_.Specs.AN06.Wavelets.Daubechies.scalingProjection

open private phase_zero transform_eq_integral transform_shift integrable_integrand
  integrable_decay from MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesScaling
open private transform_zero transform_cont from MathGenome.Internal.HarmonicAnalysis01.AN06.Wavelets.DaubechiesOrthonormal

private theorem compactSupport_of_subset_Icc {E : Type*} [Zero E] {f : ℝ → E} {a b : ℝ}
    (h : Function.support f ⊆ Icc a b) : HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal h isClosed_Icc)

private theorem integrable_complex_of_support {f : ℝ → ℝ} {a b : ℝ}
    (hc : Continuous f) (hs : Function.support f ⊆ Icc a b) :
    Integrable (fun x => (f x : ℂ)) :=
  (Complex.continuous_ofReal.comp hc).integrable_of_hasCompactSupport
    (compactSupport_of_subset_Icc fun x hx => hs (fun hn => hx (by simp [hn])))

private theorem scaling_eq_zero {φ : ℝ → ℝ} (h : IsScalingFunction φ) {x : ℝ}
    (hx : x ∉ Icc (0 : ℝ) 3) : φ x = 0 :=
  Function.notMem_support.mp fun hm => hx (h.2.1 hm)

private theorem transform_dilate_two (f : ℝ → ℝ) (t : ℝ) :
    transform (fun x => f (2 * x)) (2 * t) = (1 / 2 : ℂ) * transform f t := by
  simp only [transform_eq_integral]
  have heq (x : ℝ) : x * (2 * t) = (2 * x) * t := by ring
  simp_rw [heq]
  simpa [Complex.real_smul] using
    (Measure.integral_comp_mul_left (fun x => phase (x * t) * (f x : ℂ)) 2)

private theorem filter_sum (t : ℝ) :
    (∑ k : Fin 4, (lowPassCoefficient k : ℂ) * phase ((k : ℕ) * t)) = m₀ t := by
  simp [Fin.sum_univ_succ, lowPassCoefficient,
    _root_.Specs.AN06.Wavelets.Daubechies.lowPassCoefficient, m₀,
    _root_.Specs.AN06.Wavelets.Daubechies.m₀, phase_zero]
  ring

private def refined (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * ∑ k : Fin 4, lowPassCoefficient k * φ (2 * x - (k : ℕ))

private theorem transform_refined {φ : ℝ → ℝ} (h : IsScalingFunction φ) (t : ℝ) :
    transform (refined φ) (2 * t) = m₀ t * transform φ t := by
  have hc := h.1
  have hi (k : Fin 4) : Integrable (fun x => (φ (2 * x - (k : ℕ)) : ℂ)) := by
    refine integrable_complex_of_support (a := 0) (b := 4) (by fun_prop) ?_
    intro x hx
    have hk : k.val < 4 := k.isLt
    have hk' : (k.val : ℝ) < 4 := by exact_mod_cast hk
    have hx' := h.2.1 hx
    constructor <;> linarith [hx'.1, hx'.2, Nat.cast_nonneg (α := ℝ) k.val]
  calc
    transform (refined φ) (2 * t) =
        2 * ∑ k : Fin 4, (lowPassCoefficient k : ℂ) *
          transform (fun x => φ (2 * x - (k : ℕ))) (2 * t) := by
      simp only [transform_eq_integral, refined, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_sum]
      simp_rw [mul_left_comm _ (2 : ℂ), Finset.mul_sum, mul_left_comm (phase _)]
      rw [integral_finsetSum]
      · simp_rw [integral_const_mul]
      · exact fun k _ => ((integrable_integrand (hi k) (2 * t)).const_mul _).const_mul _
    _ = m₀ t * transform φ t := by
      have he (k : Fin 4) :
          transform (fun x => φ (2 * x - (k : ℕ))) (2 * t) =
            (1 / 2 : ℂ) * (phase ((k : ℕ) * t) * transform φ t) :=
        (transform_dilate_two (fun x => φ (x - (k : ℕ))) t).trans
          (congrArg ((1 / 2 : ℂ) * ·) (transform_shift φ (k : ℕ) t))
      simp_rw [he]
      rw [← filter_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- Invert the Fourier refinement identity with the four prescribed low-pass coefficients. -/
theorem spatial_refinement : spatialRefinementType := by
  intro φ h x
  have hφ := h.1
  have hc : Continuous (refined φ) := by
    unfold refined
    fun_prop
  have hs : Function.support (refined φ) ⊆ Icc (0 : ℝ) 4 := by
    intro x hx
    by_contra hout
    apply hx
    unfold refined
    suffices ∀ k : Fin 4, φ (2 * x - (k : ℕ)) = 0 by simp [this]
    intro k
    apply scaling_eq_zero h
    intro hm
    apply hout
    have hk : (k.val : ℝ) < 4 := by exact_mod_cast k.isLt
    constructor <;> linarith [hm.1, hm.2, Nat.cast_nonneg (α := ℝ) k.val]
  have ht : transform (refined φ) = transform φ := by
    ext t
    obtain ⟨u, rfl⟩ : ∃ u : ℝ, t = 2 * u := ⟨t / 2, by ring⟩
    exact (transform_refined h u).trans (h.2.2.2.2.2.2.2.1 u).symm
  obtain ⟨C, _, hC⟩ := h.2.2.2.2.2.2.2.2.2.2
  have hi : Integrable (transform φ) :=
    (integrable_decay C).mono' (transform_cont h).aestronglyMeasurable (.of_forall hC)
  have hinv₁ : 𝓕⁻ (transform φ) = fun x => (φ x : ℂ) :=
    (Complex.continuous_ofReal.comp h.1).fourierInv_fourier_eq
    (integrable_complex_of_support h.1 h.2.1) hi
  have hi' : Integrable (transform (refined φ)) := ht.symm ▸ hi
  have hinv₂ : 𝓕⁻ (transform (refined φ)) = fun x => (refined φ x : ℂ) :=
    (Complex.continuous_ofReal.comp hc).fourierInv_fourier_eq
      (integrable_complex_of_support hc hs) hi'
  have heq : (fun x => (φ x : ℂ)) = fun x => (refined φ x : ℂ) :=
    hinv₁.symm.trans (ht ▸ hinv₂)
  exact Complex.ofReal_injective (congrFun heq x)

private def integerInterval (a b : ℝ) : Finset ℤ := Finset.Icc ⌈a⌉ ⌊b⌋

@[simp] private theorem mem_integerInterval {a b : ℝ} {k : ℤ} :
    k ∈ integerInterval a b ↔ (k : ℝ) ∈ Icc a b := by
  simp [integerInterval, Int.ceil_le, Int.le_floor]

/-- The physical translates sum to one by periodization and Fourier series uniqueness. -/
theorem partition_of_unity : partitionOfUnityType := by
  intro φ h x
  let f : C(ℝ, ℂ) := ⟨fun y => (φ y : ℂ), Complex.continuous_ofReal.comp h.1⟩
  have hnorm (K : Compacts ℝ) :
      Summable fun n : ℤ => ‖(f.comp (ContinuousMap.addRight n)).restrict K‖ := by
    obtain ⟨a, ha⟩ := K.isCompact.bddBelow
    obtain ⟨b, hb⟩ := K.isCompact.bddAbove
    apply summable_of_ne_finset_zero (s := integerInterval (-b) (3 - a))
    intro n hn
    suffices (f.comp (ContinuousMap.addRight n)).restrict K = 0 by rw [this, norm_zero]
    ext y
    change (φ (y.val + (n : ℝ)) : ℂ) = 0
    rw [Complex.ofReal_eq_zero]
    apply scaling_eq_zero h
    intro hy
    exact hn (mem_integerInterval.mpr ⟨by linarith [hy.1, hb y.property],
      by linarith [hy.2, ha y.property]⟩)
  have hf (n : ℤ) : transform φ n = if n = 0 then 1 else 0 := by
    split_ifs with hn
    · simpa [hn] using transform_zero h
    · exact h.2.2.2.2.2.2.2.2.1 n hn
  have hsum : Summable (fun n : ℤ => 𝓕 (f : ℝ → ℂ) n) := by
    change Summable (fun n : ℤ => transform φ n)
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    exact (hf n).trans (ite_eq_right fun he => hn (Finset.mem_singleton.mpr he))
  have hp := Real.tsum_eq_tsum_fourier hnorm hsum x
  have hp' : (∑' n : ℤ, (φ (x + n) : ℂ)) = 1 := by
    change (∑' n : ℤ, (φ (x + n) : ℂ)) =
      (∑' n : ℤ, transform φ n * fourier n (x : UnitAddCircle)) at hp
    rw [hp, tsum_eq_single 0]
    · simp [transform_zero h]
    · intro n hn
      simp [hf, hn]
  have hreal : (∑' n : ℤ, φ (x + n)) = 1 := by
    have hfin : ∀ n ∉ integerInterval (-x) (3 - x), φ (x + n) = 0 := by
      intro n hn
      exact scaling_eq_zero h fun hx => hn (mem_integerInterval.mpr
        ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rw [tsum_eq_sum hfin]
    rw [tsum_eq_sum (s := integerInterval (-x) (3 - x))
      (fun n hn => by simp [hfin n hn])] at hp'
    exact_mod_cast hp'
  simpa only [Equiv.neg_apply, Int.cast_neg, sub_eq_add_neg] using
    ((Equiv.neg ℤ).tsum_eq (fun n : ℤ => φ (x + n))).trans hreal

private theorem coe_scalingL2 {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    (scalingL2 φ h : ℝ → ℂ) =ᵐ[volume] fun x => (φ x : ℂ) := by
  have hc : (integerTranslate φ h 0 : ℝ → ℂ) =ᵐ[volume]
      fun x => (φ (x - (0 : ℤ)) : ℂ) := MemLp.coeFn_toLp _
  change (integerTranslate φ h 0 : ℝ → ℂ) =ᵐ[volume] _
  simpa using hc

private theorem coe_scalingTranslate {φ : ℝ → ℝ} (h : IsScalingFunction φ) (j k : ℤ) :
    (dyadicTranslate j k (scalingL2 φ h) : ℝ → ℂ) =ᵐ[volume]
      fun x => ((2 : ℝ) ^ ((j : ℝ) / 2)) • (φ ((2 : ℝ) ^ j * x - k) : ℂ) :=
  dyadicTranslate_ae j k _ _ (coe_scalingL2 h)

private theorem member_scalingSpace {φ : ℝ → ℝ} (h : IsScalingFunction φ) (j k : ℤ) :
    dyadicTranslate j k (scalingL2 φ h) ∈ scalingSpace φ h j :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self k))

private theorem scalingSpace_isClosed {φ : ℝ → ℝ} (h : IsScalingFunction φ) (j : ℤ) :
    IsClosed (scalingSpace φ h j : Set L2) :=
  Submodule.isClosed_topologicalClosure _

private instance scalingSpace_complete {φ : ℝ → ℝ} (h : IsScalingFunction φ) (j : ℤ) :
    CompleteSpace (scalingSpace φ h j) :=
  (scalingSpace_isClosed h j).completeSpace_coe

private theorem scalingSpace_dilation {φ : ℝ → ℝ} (h : IsScalingFunction φ) (j l : ℤ) :
    (scalingSpace φ h l).map (dyadicDilation j).toLinearEquiv.toLinearMap =
      scalingSpace φ h (j + l) := by
  let e := dyadicDilation j
  let S (i : ℤ) := Set.range (fun k => dyadicTranslate i k (scalingL2 φ h))
  have he : e '' S l = S (j + l) := by
    dsimp only [S]
    rw [← Set.range_comp]
    simp only [Function.comp_def, e, dyadicDilation_apply, dyadicTranslate_comp_dilation]
  apply SetLike.coe_injective
  change e '' closure (Submodule.span ℂ (S l) : Set L2) =
    closure (Submodule.span ℂ (S (j + l)) : Set L2)
  have hcl := e.toHomeomorph.isClosedEmbedding.closure_image_eq
    (Submodule.span ℂ (S l) : Set L2)
  change closure (e '' (Submodule.span ℂ (S l) : Set L2)) =
    e '' closure (Submodule.span ℂ (S l) : Set L2) at hcl
  rw [← hcl]
  congr 1
  change ((Submodule.span ℂ (S l)).map e.toLinearEquiv.toLinearMap : Set L2) = _
  rw [Submodule.map_span, show e.toLinearEquiv.toLinearMap '' S l = S (j + l) from he]

/-- The normalized translates give a Hilbert basis at every scale. -/
theorem scaling_basis : scalingBasisType := by
  intro φ h j
  let u (k : ℤ) := dyadicTranslate j k (scalingL2 φ h)
  let W := scalingSpace φ h j
  let v (k : ℤ) : W := ⟨u k, member_scalingSpace h j k⟩
  have hu0 (k : ℤ) : dyadicTranslate 0 k (scalingL2 φ h) = integerTranslate φ h k := by
    apply Lp.ext
    have hk : (integerTranslate φ h k : ℝ → ℂ) =ᵐ[volume]
        fun x => (φ (x - (k : ℝ)) : ℂ) := MemLp.coeFn_toLp _
    exact (by simpa using coe_scalingTranslate h 0 k : _ =ᵐ[volume] _).trans hk.symm
  have hu : Orthonormal ℂ u := by
    have he : u = (dyadicDilation j).toLinearIsometry ∘ integerTranslate φ h := by
      funext k
      change u k = dyadicTranslate j 0 (integerTranslate φ h k)
      rw [← hu0 k, dyadicTranslate_comp_dilation, add_zero]
    rw [he, LinearIsometry.orthonormal_comp_iff]
    exact translates_orthonormal φ h
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite] at hu ⊢
    exact hu
  let T := Submodule.span ℂ (range v)
  have hclosure : ⊤ ≤ T.topologicalClosure := by
    have hclosed : IsClosed (W : Set L2) := scalingSpace_isClosed h j
    have he : (Subtype.val : W → L2) '' (T : Set W) =
        (Submodule.span ℂ (range u) : Set L2) := by
      change (T.map W.subtype : Set L2) = _
      rw [show T = Submodule.span ℂ (range v) from rfl, Submodule.map_span, ← Set.range_comp]
      rfl
    have hc := hclosed.isClosedEmbedding_subtypeVal.closure_image_eq (T : Set W)
    change closure ((Subtype.val : W → L2) '' (T : Set W)) =
      (Subtype.val : W → L2) '' closure (T : Set W) at hc
    rw [he] at hc
    intro w _
    have hw : (w : L2) ∈ closure (Submodule.span ℂ (range u) : Set L2) := w.property
    rw [hc] at hw
    obtain ⟨z, hz, hz'⟩ := hw
    exact (Subtype.ext hz') ▸ hz
  refine ⟨HilbertBasis.mk hv hclosure, fun k => ?_⟩
  rw [HilbertBasis.coe_mk]

private theorem dyadic_norm_factor (j : ℤ) :
    ((2 : ℝ) ^ ((j : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ j := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show ((j : ℝ) / 2) * (2 : ℕ) = j by ring, Real.rpow_intCast]

private theorem coe_smul_sum {s : Finset ℤ} (c : ℤ → ℂ) (u : ℤ → L2)
    (f : ℤ → ℝ → ℂ) (h : ∀ k ∈ s, (u k : ℝ → ℂ) =ᵐ[volume] f k) :
    ((∑ k ∈ s, c k • u k : L2) : ℝ → ℂ) =ᵐ[volume]
      fun x => ∑ k ∈ s, c k * f k x := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  have he (k : ℤ) (hk : k ∈ s) :
      (⇑(c k • u k) : ℝ → ℂ) =ᵐ[volume] fun x => c k * f k x := by
    filter_upwards [Lp.coeFn_smul (c k) (u k), h k hk] with x hx hy
    simp [hx, hy]
  filter_upwards [s.eventually_all.mpr he] with x hx
  simpa only [Finset.sum_apply] using Finset.sum_congr rfl hx

private theorem scalingSpace_nested_zero {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    scalingSpace φ h 0 ≤ scalingSpace φ h 1 := by
  let S := Submodule.span ℂ (range fun k => dyadicTranslate 0 k (scalingL2 φ h))
  change S.topologicalClosure ≤ scalingSpace φ h 1
  refine Submodule.topologicalClosure_minimal _ ?_ (scalingSpace_isClosed h 1)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let c : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2)
  let u (l : Fin 4) := dyadicTranslate 1 (2 * k + (l : ℕ)) (scalingL2 φ h)
  have he : dyadicTranslate 0 k (scalingL2 φ h) =
      ∑ l : Fin 4, ((c * lowPassCoefficient l : ℝ) : ℂ) • u l := by
    apply Lp.ext
    refine (coe_scalingTranslate h 0 k).trans ?_
    symm
    refine (Lp.coeFn_finsetSum _ _).trans ?_
    have hs (l : Fin 4) :
        (⇑(((c * lowPassCoefficient l : ℝ) : ℂ) • u l) : ℝ → ℂ) =ᵐ[volume]
          fun x => ((c * lowPassCoefficient l : ℝ) : ℂ) *
            (c : ℂ) * (φ (2 * (x - k) - (l : ℕ)) : ℂ) := by
      filter_upwards [Lp.coeFn_smul ((c * lowPassCoefficient l : ℝ) : ℂ) (u l),
        coe_scalingTranslate h 1 (2 * k + (l : ℕ))] with x hx hy
      rw [hx]
      simp only [Pi.smul_apply, smul_eq_mul, u, hy, Int.cast_one, zpow_one,
        Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Complex.real_smul]
      have hh : 2 * x - (2 * (k : ℝ) + (l : ℕ)) = 2 * (x - k) - (l : ℕ) := by ring
      rw [hh, mul_assoc]
    filter_upwards [eventually_all.mpr hs] with x hx
    simp only [Finset.sum_apply, hx, Int.cast_zero, zero_div, Real.rpow_zero, one_smul,
      zpow_zero, one_mul]
    have hc : c * c = 2 := by simpa [c, pow_two] using dyadic_norm_factor 1
    have hl (l : Fin 4) : (c * lowPassCoefficient l : ℝ) * c = 2 * lowPassCoefficient l := by
      rw [mul_comm c (lowPassCoefficient l), mul_assoc, hc, mul_comm]
    calc
      _ = ((∑ l : Fin 4, (2 * lowPassCoefficient l) * φ (2 * (x - k) - (l : ℕ)) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hl]
      _ = _ := by
        congr 1
        rw [spatial_refinement φ h (x - k), Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
  change dyadicTranslate 0 k (scalingL2 φ h) ∈ scalingSpace φ h 1
  rw [he]
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (member_scalingSpace h 1 _)

private theorem scalingSpace_monotone {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    Monotone (scalingSpace φ h) := by
  apply monotone_int_of_le_succ
  intro j
  have hmap := Submodule.map_mono (f := (dyadicDilation j).toLinearEquiv.toLinearMap)
    (scalingSpace_nested_zero h)
  simpa only [scalingSpace_dilation, add_zero] using hmap

private theorem scaling_bound {φ : ℝ → ℝ} (h : IsScalingFunction φ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖φ x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn (s := Icc (0 : ℝ) 3)
    h.1.norm.continuousOn).bddAbove
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 3
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [scaling_eq_zero h hx, norm_zero]
    exact zero_le_one.trans (le_max_right _ _)

private theorem compact_support_interval {g : ℝ → ℂ} (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ Function.support g ⊆ Icc (-R) R := by
  obtain ⟨a, ha⟩ := hg.bddBelow
  obtain ⟨b, hb⟩ := hg.bddAbove
  refine ⟨max |a| |b|, (abs_nonneg a).trans (le_max_left _ _), fun x hx => ?_⟩
  have hx' := subset_closure hx
  have h₁ := ha hx'
  have h₂ := hb hx'
  exact ⟨by linarith [neg_abs_le a, le_max_left |a| |b|],
    by linarith [le_abs_self b, le_max_right |a| |b|]⟩

private theorem dist_scalingProjection_le {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    {j : ℤ} (f u : L2) (hu : u ∈ scalingSpace φ h j) :
    dist (scalingProjection φ h j f) f ≤ dist u f := by
  rw [dist_comm _ f, dist_comm u f, dist_eq_norm, dist_eq_norm]
  change ‖f - (scalingSpace φ h j).starProjection f‖ ≤ ‖f - u‖
  rw [Submodule.starProjection_minimal]
  apply ciInf_le _ (⟨u, hu⟩ : scalingSpace φ h j)
  exact ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩

private theorem scalingProjection_dist_le {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    (j : ℤ) (f g : L2) :
    dist (scalingProjection φ h j f) (scalingProjection φ h j g) ≤ dist f g := by
  change dist ((scalingSpace φ h j).starProjection f) ((scalingSpace φ h j).starProjection g)
    ≤ dist f g
  simpa using ((scalingSpace φ h j).lipschitzWith_starProjection.dist_le_mul f g)

private def overlap (x : ℝ) : Finset ℤ := Finset.Icc (⌊x⌋ - 3) ⌊x⌋

private theorem mem_overlap {x : ℝ} {k : ℤ} (hx : x - k ∈ Icc (0 : ℝ) 3) :
    k ∈ overlap x := by
  rw [overlap, Finset.mem_Icc]
  refine ⟨?_, Int.le_floor.mpr (by linarith [hx.1])⟩
  exact_mod_cast (show (⌊x⌋ : ℝ) - 3 ≤ (k : ℝ) by linarith [Int.floor_le x, hx.2])

private theorem sum_overlap {φ : ℝ → ℝ} (h : IsScalingFunction φ) (x : ℝ) :
    ∑ k ∈ overlap x, (φ (x - k) : ℂ) = 1 := by
  have he (k : ℤ) (hk : k ∉ overlap x) : φ (x - k) = 0 :=
    scaling_eq_zero h (fun hx => hk (mem_overlap hx))
  have hs := partition_of_unity φ h x
  rw [tsum_eq_sum he] at hs
  exact_mod_cast hs

private theorem scaled_distance {a x : ℝ} {k : ℤ} (ha : 0 < a)
    (hx : a * x - k ∈ Icc (0 : ℝ) 3) :
    0 ≤ x - (k : ℝ) / a ∧ x - (k : ℝ) / a ≤ 3 / a := by
  rw [show x - (k : ℝ) / a = (a * x - k) / a by field_simp]
  exact ⟨div_nonneg hx.1 ha.le, div_le_div_of_nonneg_right hx.2 ha.le⟩

/-- Sample the input on the dyadic grid and use the scaling translates for reconstruction. -/
private def sampled (φ : ℝ → ℝ) (g : ℝ → ℂ) (R a x : ℝ) : ℂ :=
  ∑ k ∈ integerInterval (-(a * R)) (a * R), g ((k : ℝ) / a) * (φ (a * x - k) : ℂ)

private theorem sampled_eq_overlap {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    {g : ℝ → ℂ} {R a : ℝ} (hg : Function.support g ⊆ Icc (-R) R) (ha : 0 < a) (x : ℝ) :
    sampled φ g R a x = ∑ k ∈ overlap (a * x), g ((k : ℝ) / a) * (φ (a * x - k) : ℂ) := by
  unfold sampled
  have hz₁ (k : ℤ) (hk : k ∉ integerInterval (-(a * R)) (a * R)) :
      g ((k : ℝ) / a) * (φ (a * x - k) : ℂ) = 0 := by
    have he : g ((k : ℝ) / a) = 0 := by
      by_contra hn
      have hh := hg hn
      exact hk (mem_integerInterval.mpr
        ⟨by simpa [neg_mul, mul_comm] using (le_div_iff₀ ha).mp hh.1,
         by simpa [mul_comm] using (div_le_iff₀ ha).mp hh.2⟩)
    simp [he]
  have hz₂ (k : ℤ) (hk : k ∉ overlap (a * x)) :
      g ((k : ℝ) / a) * (φ (a * x - k) : ℂ) = 0 := by
    simp [scaling_eq_zero h (fun hx => hk (mem_overlap hx))]
  let F (k : ℤ) := g ((k : ℝ) / a) * (φ (a * x - k) : ℂ)
  calc
    _ = ∑' k, F k := (tsum_eq_sum hz₁).symm
    _ = _ := tsum_eq_sum hz₂

private theorem sampled_support {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    {g : ℝ → ℂ} {R a : ℝ} (hg : Function.support g ⊆ Icc (-R) R) (ha : 1 ≤ a) :
    Function.support (sampled φ g R a) ⊆ Icc (-R) (R + 3) := by
  intro x hx
  by_contra hout
  apply hx
  apply Finset.sum_eq_zero
  intro k _
  by_cases hkg : g ((k : ℝ) / a) = 0
  · simp [hkg]
  · have h₁ := hg hkg
    have ha' : 0 < a := zero_lt_one.trans_le ha
    have h₂ : φ (a * x - k) = 0 := by
      apply scaling_eq_zero h
      intro hm
      have hd := scaled_distance ha' hm
      have hd' : 3 / a ≤ (3 : ℝ) := (div_le_iff₀ ha').mpr (by linarith)
      exact hout ⟨by linarith [h₁.1, hd.1], by linarith [h₁.2, hd.2]⟩
    simp [h₂]

private def sampledL2 (φ : ℝ → ℝ) (h : IsScalingFunction φ) (g : ℝ → ℂ) (R : ℝ)
    (j : ℤ) : L2 :=
  let a := (2 : ℝ) ^ j
  let c := (2 : ℝ) ^ ((j : ℝ) / 2)
  ∑ k ∈ integerInterval (-(a * R)) (a * R),
    (g ((k : ℝ) / a) / (c : ℂ)) • dyadicTranslate j k (scalingL2 φ h)

private theorem coe_sampledL2 {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    (g : ℝ → ℂ) (R : ℝ) (j : ℤ) :
    (sampledL2 φ h g R j : ℝ → ℂ) =ᵐ[volume] sampled φ g R ((2 : ℝ) ^ j) := by
  unfold sampledL2 sampled
  refine (coe_smul_sum (s := integerInterval (-((2 : ℝ)^j * R)) ((2 : ℝ)^j * R))
    (fun k => g ((k : ℝ) / (2 : ℝ)^j) / (((2 : ℝ)^((j : ℝ) / 2) : ℝ) : ℂ))
    _ _ (fun k _ => coe_scalingTranslate h j k)).mono ?_
  intro x hx
  rw [hx]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.real_smul, ← mul_assoc, div_mul_cancel₀]
  exact Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by norm_num) _).ne'

private theorem sampled_uniform_bound {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    {g : ℝ → ℂ} {R a M η δ : ℝ} (hg : Function.support g ⊆ Icc (-R) R) (ha : 0 < a)
    (hM : ∀ x, ‖φ x‖ ≤ M) (hη : 0 ≤ η)
    (hδ : ∀ x y, dist x y < δ → dist (g x) (g y) < η)
    (haδ : 3 / a < δ) (x : ℝ) :
    dist (sampled φ g R a x) (g x) ≤ 4 * (η * M) := by
  rw [sampled_eq_overlap h hg ha, dist_eq_norm]
  have he : (∑ k ∈ overlap (a * x), g x * (φ (a * x - k) : ℂ)) = g x := by
    rw [← Finset.mul_sum, sum_overlap h, mul_one]
  rw [← he, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ overlap (a * x), ‖(g ((k : ℝ) / a) - g x) * (φ (a * x - k) : ℂ)‖ := by
      simp_rw [sub_mul]
      exact norm_sum_le _ _
    _ ≤ ∑ _k ∈ overlap (a * x), η * M := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hx : a * x - k ∈ Icc (0 : ℝ) 3
      · have hd := scaled_distance ha hx
        have hd' : dist ((k : ℝ) / a) x < δ := by
          rw [dist_comm, Real.dist_eq, abs_of_nonneg hd.1]
          exact hd.2.trans_lt haδ
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (le_of_lt (by simpa only [dist_eq_norm] using hδ _ _ hd')) (hM _) (norm_nonneg _) hη
      · simp [scaling_eq_zero h hx, mul_nonneg hη ((norm_nonneg _).trans (hM 0))]
    _ = 4 * (η * M) := by
      simp [overlap, Int.card_Icc, show ⌊a * x⌋ + 1 - (⌊a * x⌋ - 3) = 4 by omega]

private theorem dist_eq_eLpNorm {f g : L2} {F G : ℝ → ℂ}
    (hf : (f : ℝ → ℂ) =ᵐ[volume] F) (hg : (g : ℝ → ℂ) =ᵐ[volume] G) :
    dist f g = (eLpNorm (F - G) 2 volume).toReal := by
  rw [dist_eq_norm, Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub f g).trans (hf.sub hg))]

private theorem fine_on_compact {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    {g : ℝ → ℂ} (hg : Continuous g) (hg' : HasCompactSupport g) (hm : MemLp g 2 volume) :
    Tendsto (fun j : ℤ => scalingProjection φ h j (hm.toLp g)) atTop (𝓝 (hm.toLp g)) := by
  obtain ⟨R, hR, hgs⟩ := compact_support_interval hg'
  obtain ⟨M, hM, hφM⟩ := scaling_bound h
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K := Icc (-R) (R + 3)
  let B := (volume K ^ (1 / (2 : ℝ≥0∞).toReal)).toReal
  let η := ε / (8 * (M * (B + 1)))
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuous_iff.mp
    (hg'.uniformContinuous_of_continuous hg) η hη
  have ht : Tendsto (fun j : ℤ => (2 : ℝ) ^ j) atTop atTop := by
    simpa only [Function.comp_def, Real.rpow_intCast] using
      (tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num)).comp
        (tendsto_intCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually (eventually_gt_atTop (3 / δ)), eventually_ge_atTop (0 : ℤ)]
    with j hj hj₀
  let a := (2 : ℝ) ^ j
  have ha : 0 < a := zpow_pos (by norm_num) _
  have haδ : 3 / a < δ := by
    apply (div_lt_iff₀ ha).mpr
    simpa only [mul_comm] using (div_lt_iff₀ hδ).mp hj
  have ha₁ : 1 ≤ a := one_le_zpow₀ (by norm_num) hj₀
  let v := sampledL2 φ h g R j
  have hv : v ∈ scalingSpace φ h j :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (member_scalingSpace h j k)
  have e : eLpNorm (sampled φ g R a - g) 2 volume ≤
      ENNReal.ofReal (4 * (η * M)) * volume K ^ (1 / (2 : ℝ≥0∞).toReal) := by
    have hs : Continuous (sampled φ g R a) := by
      have hc := h.1
      unfold sampled
      fun_prop
    exact eLpNorm_sub_le_of_dist_bdd volume ENNReal.ofNat_ne_top
      measurableSet_Icc.nullMeasurableSet (by positivity) (hs.sub hg).aestronglyMeasurable
      (sampled_uniform_bound h hgs ha hφM hη.le (fun x y hh => hδg hh) haδ)
      (sampled_support h hgs ha₁) (hgs.trans (Icc_subset_Icc_right (by linarith)))
  have hbound : dist v (hm.toLp g) ≤ 4 * (η * M) * B := by
    rw [dist_eq_eLpNorm (coe_sampledL2 h g R j) hm.coeFn_toLp]
    refine (ENNReal.toReal_mono ?_ e).trans_eq ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) (measure_Icc_lt_top.ne)).ne
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  apply (dist_scalingProjection_le h _ _ hv).trans_lt
  refine hbound.trans_lt ((mul_le_mul_of_nonneg_left
    (show B ≤ B + 1 by linarith) (by positivity : 0 ≤ 4 * (η * M))).trans_lt ?_)
  have heq : 4 * (η * M) * (B + 1) = ε / 2 := by
    dsimp [η]
    field_simp
    norm_num
  rw [heq]
  linarith

private theorem inner_scalingTranslate {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    (j k : ℤ) {g : ℝ → ℂ} (hm : MemLp g 2 volume) :
    ⟪dyadicTranslate j k (scalingL2 φ h), hm.toLp g⟫ =
      ∫ x : ℝ, ⟪((2 : ℝ) ^ ((j : ℝ) / 2)) • (φ ((2 : ℝ) ^ j * x - k) : ℂ), g x⟫ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_scalingTranslate h j k, hm.coeFn_toLp] with x hx hy
  rw [hx, hy]

private theorem projection_sum {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    (j : ℤ) (f : L2) :
    HasSum (fun k : ℤ => ⟪dyadicTranslate j k (scalingL2 φ h), f⟫ •
      dyadicTranslate j k (scalingL2 φ h)) (scalingProjection φ h j f) := by
  obtain ⟨b, hb⟩ := scaling_basis φ h j
  let W := scalingSpace φ h j
  have hs := (b.hasSum_orthogonalProjectionOnto f).mapL W.subtypeL
  change HasSum (fun k : ℤ => ((⟪(b k : L2), f⟫ • b k : W) : L2))
    ((W.orthogonalProjectionOnto f : W) : L2) at hs
  change HasSum _ (W.starProjection f)
  simpa only [Submodule.coe_smul_of_tower, hb, Submodule.coe_orthogonalProjectionOnto_apply] using hs

private theorem coarse_on_compact {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    {g : ℝ → ℂ} (hg : Continuous g) (hg' : HasCompactSupport g) (hm : MemLp g 2 volume) :
    Tendsto (fun j : ℤ => scalingProjection φ h j (hm.toLp g)) atBot (𝓝 0) := by
  obtain ⟨R, hR, hgs⟩ := compact_support_interval hg'
  obtain ⟨M, hM, hφM⟩ := scaling_bound h
  let S := integerInterval (-R - 3) R
  let L := ∫ x : ℝ, ‖g x‖
  have hL : 0 ≤ L := integral_nonneg (fun _ => norm_nonneg _)
  have hi : Integrable g := hg.integrable_of_hasCompactSupport hg'
  let c (j : ℤ) : ℝ := (2 : ℝ) ^ ((j : ℝ) / 2)
  have hc (j : ℤ) : 0 ≤ c j := Real.rpow_nonneg (by norm_num) _
  have hcoef (j k : ℤ) : ‖⟪dyadicTranslate j k (scalingL2 φ h), hm.toLp g⟫‖ ≤ c j * M * L := by
    rw [inner_scalingTranslate h j k hm]
    change ‖∫ x : ℝ, ⟪c j • (φ ((2 : ℝ) ^ j * x - k) : ℂ), g x⟫‖ ≤ _
    dsimp only [L]
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.norm.const_mul _) (.of_forall fun x => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hc j), Complex.norm_real]
    gcongr
    exact hφM _
  -- At all coarse scales a single finite set contains the translates meeting the input.
  have hzero (j : ℤ) (hj : j ≤ 0) (k : ℤ) (hk : k ∉ S) :
      ⟪dyadicTranslate j k (scalingL2 φ h), hm.toLp g⟫ = 0 := by
    rw [inner_scalingTranslate h j k hm, ← integral_zero (α := ℝ) (μ := volume) (G := ℂ)]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases hgx : g x = 0
    · simp [hgx]
    · have hx := hgs hgx
      have ha : 0 ≤ (2 : ℝ) ^ j := zpow_nonneg (by norm_num) _
      have ha₁ : (2 : ℝ) ^ j ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) hj
      have hax : |(2 : ℝ) ^ j * x| ≤ R := by
        rw [abs_mul, abs_of_nonneg ha]
        exact (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg x)).trans
          (by simpa using abs_le.mpr hx)
      have hφx : φ ((2 : ℝ) ^ j * x - k) = 0 := by
        apply scaling_eq_zero h
        intro hx'
        exact hk (mem_integerInterval.mpr
          ⟨by linarith [(abs_le.mp hax).1, hx'.2], by linarith [(abs_le.mp hax).2, hx'.1]⟩)
      simp [hφx]
  have hnorm (j : ℤ) (hj : j ≤ 0) :
      ‖scalingProjection φ h j (hm.toLp g)‖ ≤ S.card * (c j * M * L) := by
    rw [← (projection_sum h j (hm.toLp g)).tsum_eq,
      tsum_eq_sum (s := S) (fun k hk => by rw [hzero j hj k hk, zero_smul])]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ S, c j * M * L := by
        apply Finset.sum_le_sum
        intro k _
        rw [norm_smul, norm_dyadicTranslate]
        have hu : ‖scalingL2 φ h‖ = 1 := by
          change ‖integerTranslate φ h 0‖ = 1
          exact (translates_orthonormal φ h).norm_eq_one 0
        simpa [hu] using hcoef j k
      _ = _ := by simp
  have hlim_c : Tendsto c atBot (𝓝 0) := by
    have hj : Tendsto (fun j : ℤ => (j : ℝ) / 2) atBot atBot := by
      simp only [div_eq_mul_inv]
      have hcast : Tendsto (fun j : ℤ => (j : ℝ)) atBot atBot :=
        tendsto_intCast_atBot_iff.mpr tendsto_id
      exact (tendsto_mul_const_atBot_of_pos (by norm_num)).mpr hcast
    exact (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp hj
  have hlim : Tendsto (fun j : ℤ => S.card * (c j * M * L)) atBot (𝓝 0) := by
    simpa using ((hlim_c.mul_const M).mul_const L).const_mul (S.card : ℝ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_le_atBot (0 : ℤ)).mono hnorm) hlim

private theorem projection_limit_of_compact {φ : ℝ → ℝ} (h : IsScalingFunction φ)
    (l : Filter ℤ) (A : L2 → L2) (hA : ∀ f g, dist (A f) (A g) ≤ dist f g)
    (hlim : ∀ {g : ℝ → ℂ}, Continuous g → HasCompactSupport g →
      ∀ hm : MemLp g 2 volume,
      Tendsto (fun j => scalingProjection φ h j (hm.toLp g)) l (𝓝 (A (hm.toLp g))))
    (f : L2) : Tendsto (fun j => scalingProjection φ h j f) l (𝓝 (A f)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨g, hgs, hgd, hgc, hgm⟩ := (Lp.memLp f).exists_hasCompactSupport_eLpNorm_sub_le
    ENNReal.ofNat_ne_top (ε := ENNReal.ofReal (ε / 4)) (by positivity)
  let u := hgm.toLp g
  have hd : dist f u ≤ ε / 4 := by
    rw [dist_eq_eLpNorm EventuallyEq.rfl hgm.coeFn_toLp]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hgd).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  filter_upwards [Metric.tendsto_nhds.mp (hlim hgc hgs hgm) (ε / 4) (by positivity)] with j hj
  have h₁ := scalingProjection_dist_le h j f u
  have h₂ := hA u f
  rw [dist_comm u f] at h₂
  have h₃ := dist_triangle (scalingProjection φ h j f) (scalingProjection φ h j u) (A f)
  have h₄ := dist_triangle (scalingProjection φ h j u) (A u) (A f)
  change dist (scalingProjection φ h j u) (A u) < ε / 4 at hj
  linarith

/-- The projections strongly approach the identity along the fine scales. -/
theorem scaling_projection_fine : scalingProjectionFineType := by
  intro φ h f
  exact projection_limit_of_compact h atTop id (fun _ _ => le_rfl) (fine_on_compact h) f

/-- The projections strongly approach zero along the coarse scales. -/
theorem scaling_projection_coarse : scalingProjectionCoarseType := by
  intro φ h f
  exact projection_limit_of_compact h atBot (fun _ => 0) (by simp) (coarse_on_compact h) f

/-- The closed scaling spaces and the constructed scaling function satisfy the MRA axioms. -/
theorem scaling_multiresolution : scalingMultiresolutionType := by
  intro φ h
  refine ⟨scalingSpace_isClosed h, scalingSpace_monotone h, ?_, ?_, ?_, scaling_basis φ h 0⟩
  · intro f
    apply mem_closure_of_tendsto (scaling_projection_fine φ h f)
    exact .of_forall fun j => mem_iUnion.mpr ⟨j, (scalingSpace φ h j).starProjection_apply_mem f⟩
  · apply eq_bot_iff.mpr
    intro f hf
    rw [Submodule.mem_bot]
    have he (j : ℤ) : scalingProjection φ h j f = f :=
      (scalingSpace φ h j).starProjection_eq_self_iff.mpr ((Submodule.mem_iInf (scalingSpace φ h)).mp hf j)
    have ht := scaling_projection_coarse φ h f
    simp_rw [he] at ht
    exact tendsto_nhds_unique tendsto_const_nhds ht
  · intro j
    have he := congrArg (fun W : Submodule ℂ L2 => (W : Set L2)) (scalingSpace_dilation h j 0)
    rw [add_zero] at he
    exact he

end AN06.Wavelets.Daubechies
