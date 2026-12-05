import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.BanachScales
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.CutoffEquivalence
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.TestedBlockSums
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace FourierAN06.Scales

open Specs.AN06.Fourier
open Specs.FourierAN06.Scales (IsDyadicBanach)

noncomputable section

/-- Fatou's inequality for extended nonnegative functions, including the supremum norm. -/
private theorem ennreal_eLpNorm_liminf_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : p ≠ 0) {f : ℕ → α → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) :
    eLpNorm (fun x => atTop.liminf (fun n => f n x)) p μ ≤
      atTop.liminf (fun n => eLpNorm (f n) p μ) := by
  have hm : Measurable (fun x => atTop.liminf (fun n => f n x)) := by
    simp_rw [liminf_eq_iSup_iInf_of_nat]
    exact Measurable.iSup fun n => Measurable.iInf fun i => Measurable.iInf fun _ : n ≤ i => hf i
  by_cases ht : p = ∞
  · subst p
    simp_rw [eLpNorm_exponent_top hm.aestronglyMeasurable,
      eLpNorm_exponent_top (hf _).aestronglyMeasurable, eLpNormEssSup, enorm_eq_self]
    exact ENNReal.essSup_liminf_le f
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp ht
  let rpowIso (r : ℝ) (hr : 0 < r) : ℝ≥0∞ ≃o ℝ≥0∞ :=
    (ENNReal.strictMono_rpow_of_pos hr).orderIsoOfSurjective _
      (ENNReal.rpow_left_bijective hr.ne').2
  have hcomm (u : ℕ → ℝ≥0∞) (r : ℝ) (hr : 0 < r) :
      (atTop.liminf u) ^ r = atTop.liminf (fun n => (u n) ^ r) := by
    exact (rpowIso r hr).liminf_apply (by isBoundedDefault) (by isBoundedDefault)
      (by isBoundedDefault) (by isBoundedDefault)
  simp_rw [eLpNorm_eq_eLpNorm' hp ht hm.aestronglyMeasurable,
    eLpNorm_eq_eLpNorm' hp ht (hf _).aestronglyMeasurable,
    eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  simp_rw [hcomm _ p.toReal hpr, ← hcomm _ (1 / p.toReal) (by positivity : 0 < 1 / p.toReal)]
  gcongr
  exact lintegral_liminf_le' fun n => ((hf n).pow_const _).aemeasurable

private theorem measurable_count_eLpNorm {ι α : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace α]
    {f : α → ι → ℝ≥0∞} (hf : ∀ i, Measurable (f · i)) (p : ℝ≥0∞) (hp : p ≠ 0) :
    Measurable (fun x => eLpNorm (f x) p Measure.count) := by
  by_cases ht : p = ∞
  · subst p
    simp_rw [eLpNorm_exponent_top AEStronglyMeasurable.of_discrete,
      eLpNormEssSup_count, enorm_eq_self]
    exact Measurable.iSup hf
  simp_rw [eLpNorm_eq_eLpNorm' hp ht AEStronglyMeasurable.of_discrete,
    eLpNorm'_eq_lintegral_enorm, enorm_eq_self, lintegral_count]
  exact (Measurable.tsum fun i => (hf i).pow_const _).pow_const _

/-- The two mixed norms are instances of this iterated norm after choosing the order of indices. -/
private def mixedELpNorm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (p q : ℝ≥0∞) (f : α → β → ℂ) : ℝ≥0∞ :=
  eLpNorm (fun a => eLpNorm (f a) q ν) p μ

private theorem mixedELpNorm_liminf_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p q : ℝ≥0∞} (hp : p ≠ 0) (hq : q ≠ 0)
    {f : ℕ → α → β → ℂ} {g : α → β → ℂ}
    (hf : ∀ n a, Measurable (f n a)) (hg : ∀ a, Measurable (g a))
    (hf' : ∀ n, Measurable (fun a => eLpNorm (f n a) q ν))
    (hg' : Measurable (fun a => eLpNorm (g a) q ν))
    (h : ∀ a b, Tendsto (fun n => f n a b) atTop (𝓝 (g a b))) :
    mixedELpNorm μ ν p q g ≤ atTop.liminf (fun n => mixedELpNorm μ ν p q (f n)) := by
  have hrow (a : α) : eLpNorm (g a) q ν ≤ atTop.liminf (fun n => eLpNorm (f n a) q ν) := by
    have he (b : β) : atTop.liminf (fun n => ‖f n a b‖ₑ) = ‖g a b‖ₑ :=
      ((continuous_enorm.tendsto (g a b)).comp (h a b)).liminf_eq
    have hle := ennreal_eLpNorm_liminf_le (μ := ν) hq (fun n => (hf n a).enorm)
    simp_rw [he, eLpNorm_enorm _ (hg a).aestronglyMeasurable,
      eLpNorm_enorm _ (hf _ a).aestronglyMeasurable] at hle
    exact hle
  exact (eLpNorm_mono_enorm hg'.aestronglyMeasurable
    (fun a => by simpa only [enorm_eq_self] using hrow a)).trans
      (ennreal_eLpNorm_liminf_le hp hf')

private theorem mixedELpNorm_add_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    {f g : α → β → ℂ} (h : Measurable (fun a => eLpNorm ((f + g) a) q ν)) :
    mixedELpNorm μ ν p q (f + g) ≤ mixedELpNorm μ ν p q f + mixedELpNorm μ ν p q g := by
  exact (eLpNorm_mono_enorm h.aestronglyMeasurable (g := fun a =>
    eLpNorm (f a) q ν + eLpNorm (g a) q ν) fun a => by
      simp only [enorm_eq_self]
      exact eLpNorm_add_le hq).trans (eLpNorm_add_le hp)

private theorem mixedELpNorm_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {p q : ℝ≥0∞} {f : α → β → ℂ} (c : ℂ)
    (h : Measurable (fun a => eLpNorm (f a) q ν)) :
    mixedELpNorm μ ν p q (c • f) = ‖c‖ₑ * mixedELpNorm μ ν p q f := by
  unfold mixedELpNorm
  simp_rw [Pi.smul_apply, eLpNorm_const_smul]
  exact eLpNorm_const_mul_ennreal h.aestronglyMeasurable

/-- A testing estimate and closure of norm balls under pointwise testing suffice for completeness. -/
private theorem dyadicBanach_of_test_bound {X V : Type*} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℂ V] (e : X ≃ₗ[ℂ] (V →Lₚₜ[ℂ] ℂ)) (N : X → ℝ≥0∞)
    (hzero : N 0 = 0) (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    (hsmul : ∀ (c : ℂ) x, N (c • x) = ‖c‖ₑ * N x)
    (P : Seminorm ℂ V) (hP : Continuous P)
    (hbound : ∀ x, N x < ∞ → ∀ v, ‖e x v‖ ≤ (N x).toReal * P v)
    (hclosed : ∀ (f : ℕ → X) (x : X) (C : ℝ≥0∞),
      (∀ v, Tendsto (fun n => e (f n) v) atTop (𝓝 (e x v))) →
      (∀ᶠ n in atTop, N (f n) ≤ C) → N x ≤ C) :
    IsDyadicBanach N := by
  let S : Submodule ℂ X :=
    { carrier := {x | N x < ∞}
      zero_mem' := by simp [hzero]
      add_mem' := fun hx hy => (hadd _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hx, hy⟩)
      smul_mem' := fun c x hx => by
        change N (c • x) < ∞
        rw [hsmul]
        exact ENNReal.mul_lt_top (by simp) hx }
  let : Norm S := ⟨fun x => (N x.1).toReal⟩
  have hn (x : S) : ‖x‖ = (N x.1).toReal := rfl
  have hfin (x : S) : N x.1 < ∞ := x.2
  have hsep (x : S) (hx : ‖x‖ = 0) : x = 0 := by
    apply Subtype.ext
    apply e.injective
    ext v
    have h := hbound x.1 (hfin x) v
    rw [← hn, hx, zero_mul, norm_le_zero_iff] at h
    simpa using h
  let core : NormedSpace.Core ℂ S :=
    { norm_nonneg := fun _ => ENNReal.toReal_nonneg
      norm_smul := fun c x => by
        simp only [hn, Submodule.coe_smul, hsmul, ENNReal.toReal_mul, toReal_enorm]
      norm_triangle := fun x y => by
        change (N (x.1 + y.1)).toReal ≤ (N x.1).toReal + (N y.1).toReal
        rw [← ENNReal.toReal_add (hfin x).ne (hfin y).ne]
        exact ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hfin x, hfin y⟩).ne (hadd _ _)
      norm_eq_zero_iff := fun x => ⟨hsep x, fun hx => by simp [hx, hn, hzero]⟩ }
  let : NormedAddCommGroup S := NormedAddCommGroup.ofCore core
  refine ⟨S, rfl, core, Metric.complete_of_cauchySeq_tendsto ?_⟩
  intro u hu
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hu.isBounded_range
  have hb (n : ℕ) : ‖u n‖ ≤ M := hM _ (mem_range_self n)
  have hM₀ : 0 ≤ M := (norm_nonneg (u 0)).trans (hb 0)
  have hc (v : V) : CauchySeq (fun n => e (u n).1 v) := by
    have hLip : LipschitzWith ⟨P v, apply_nonneg P v⟩ (fun x : S => e x.1 v) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change dist (e x.1 v) (e y.1 v) ≤ P v * dist x y
      simpa only [dist_eq_norm, ← sub_apply, ← map_sub, ← Submodule.coe_sub, hn, mul_comm]
        using hbound (x - y).1 (hfin (x - y)) v
    exact hLip.uniformContinuous.comp_cauchySeq hu
  choose lim hlim using fun v => cauchySeq_tendsto_of_complete (hc v)
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := lim
      map_add' := fun v w => tendsto_nhds_unique (hlim (v + w)) (by simpa using (hlim v).add (hlim w))
      map_smul' := fun c v => tendsto_nhds_unique (hlim (c • v)) (by simpa using (hlim v).const_smul c) }
  have hL (v : V) : ‖L v‖ ≤ M * P v :=
    le_of_tendsto' (tendsto_norm.comp (hlim v)) (fun n =>
      (hbound (u n).1 (hfin (u n)) v).trans
        (mul_le_mul_of_nonneg_right (hb n) (apply_nonneg P v)))
  have hLn : Continuous (fun v => ‖L v‖) := by
    let C : ℝ≥0 := ⟨M, hM₀⟩
    exact Seminorm.continuous_of_le (hP.const_smul C)
      (show (normSeminorm ℂ ℂ).comp L ≤ C • P from hL)
  have hLc : Continuous L := by
    apply continuous_of_continuousAt_zero L
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    simpa only [map_zero, norm_zero] using hLn.tendsto (0 : V)
  let T : V →Lₚₜ[ℂ] ℂ :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) V ℂ ⟨L, hLc⟩
  let x : X := e.symm T
  have hT (v : V) : Tendsto (fun n => e (u n).1 v) atTop (𝓝 (e x v)) := by
    have h : e x = T := e.apply_symm_apply T
    rw [h]
    exact hlim v
  have hN (y : S) : N y.1 = ENNReal.ofReal ‖y‖ :=
    (ENNReal.ofReal_toReal (hfin y).ne).symm
  have hx : N x < ∞ := by
    apply lt_of_le_of_lt (hclosed (fun n => (u n).1) x (ENNReal.ofReal M) hT ?_) ENNReal.ofReal_lt_top
    exact Eventually.of_forall fun n => by rw [hN]; exact ENNReal.ofReal_le_ofReal (hb n)
  refine ⟨⟨x, hx⟩, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
  refine ⟨k, fun m hm => ?_⟩
  let z : S := ⟨x, hx⟩
  have hdiff (v : V) : Tendsto (fun n => e ((u m).1 - (u n).1) v) atTop
      (𝓝 (e ((u m).1 - x) v)) := by
    simpa only [map_sub, sub_apply] using (tendsto_const_nhds (x := e (u m).1 v)).sub (hT v)
  have hle := hclosed (fun n => (u m).1 - (u n).1) ((u m).1 - x) (ENNReal.ofReal (ε / 2)) hdiff
    (eventually_atTop.mpr ⟨k, fun n hn' => by
      rw [← Submodule.coe_sub, hN]
      exact ENNReal.ofReal_le_ofReal (by simpa only [dist_eq_norm] using (hk m hm n hn').le)⟩)
  change dist (u m) z < ε
  rw [dist_eq_norm, hn]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  change (N ((u m).1 - x)).toReal ≤ ε / 2
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ ε / 2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

private theorem mixedDyadicBanach {α β X V : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (e : X ≃ₗ[ℂ] (V →Lₚₜ[ℂ] ℂ)) (A : X →ₗ[ℂ] (α → β → ℂ))
    {μ : Measure α} {ν : Measure β} {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hrow : ∀ (x : X) a, Measurable (A x a))
    (houter : ∀ x, Measurable (fun a => eLpNorm (A x a) q ν))
    (htest : ∀ a b, ∃ v : V, ∀ x, e x v = A x a b)
    (P : Seminorm ℂ V) (hP : Continuous P)
    (hbound : ∀ x, mixedELpNorm μ ν p q (A x) < ∞ →
      ∀ v, ‖e x v‖ ≤ (mixedELpNorm μ ν p q (A x)).toReal * P v) :
    IsDyadicBanach (fun x => mixedELpNorm μ ν p q (A x)) := by
  refine dyadicBanach_of_test_bound e _ ?_ ?_ ?_ P hP hbound ?_
  · simp only [map_zero, mixedELpNorm, Pi.zero_apply, eLpNorm_zero]
    exact eLpNorm_zero
  · intro x y
    simpa only [map_add] using mixedELpNorm_add_le (μ := μ) hp hq (by simpa only [map_add] using houter (x + y))
  · intro c x
    simpa only [map_smul] using mixedELpNorm_smul (μ := μ) (p := p) c (houter x)
  · intro f x C hx hC
    apply (mixedELpNorm_liminf_le (μ := μ) (ν := ν) (zero_lt_one.trans_le hp).ne'
      (zero_lt_one.trans_le hq).ne' (fun n => hrow (f n)) (hrow x) (fun n => houter (f n))
      (houter x) ?_).trans
    · exact liminf_le_of_le (by isBoundedDefault) fun b hb =>
        let ⟨n, hn⟩ := (hb.and hC).exists
        hn.1.trans hn.2
    · intro a b
      obtain ⟨v, hv⟩ := htest a b
      simpa only [hv] using hx v

private theorem norm_dyadic_scalar (s : ℝ) (j : ℤ) :
    ‖(((2 : ℝ) ^ ((j : ℝ) * s) : ℝ) : ℂ)‖ₑ = dyadicWeight s j := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rfl

/-- Apply the dual-space argument to the two orders of integration and summation. -/
private theorem resolutionBanach {d : ℕ} {ι : Type} {X V : Type*} [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℂ V]
    (e : X ≃ₗ[ℂ] (V →Lₚₜ[ℂ] ℂ)) (A : X →ₗ[ℂ] (ι → Euclidean d → ℂ))
    (level : ι → ℤ) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcont : ∀ T j, Continuous (A T j))
    (htest : ∀ j x, ∃ v : V, ∀ T, e T v = A T j x)
    (P : Seminorm ℂ V) (hP : Continuous P)
    (hbound : ∀ T v,
      (besovExpression level s p q (A T) < ∞ →
        ‖e T v‖ ≤ (besovExpression level s p q (A T)).toReal * P v) ∧
      (p < ∞ → triebelLizorkinExpression level s p q (A T) < ∞ →
        ‖e T v‖ ≤ (triebelLizorkinExpression level s p q (A T)).toReal * P v)) :
    IsDyadicBanach (fun T => besovExpression level s p q (A T)) ∧
      (p < ∞ → IsDyadicBanach (fun T => triebelLizorkinExpression level s p q (A T))) := by
  let w (j : ι) : ℂ := ((2 : ℝ) ^ (((level j : ℤ) : ℝ) * s) : ℝ)
  let B : X →ₗ[ℂ] (ι → Euclidean d → ℂ) :=
    { toFun := fun T j x => w j * A T j x
      map_add' := fun T U => by ext j x; simp [mul_add]
      map_smul' := fun c T => by ext j x; simp [mul_left_comm (w j) c] }
  let F : X →ₗ[ℂ] (Euclidean d → ι → ℂ) :=
    { toFun := fun T x j => B T j x
      map_add' := fun T U => by ext x j; simp
      map_smul' := fun c T => by ext x j; simp }
  have hw (j : ι) : ‖w j‖ₑ = dyadicWeight s (level j) := norm_dyadic_scalar s (level j)
  have hB (T : X) :
      mixedELpNorm Measure.count volume q p (B T) = besovExpression level s p q (A T) := by
    unfold mixedELpNorm besovExpression
    congr 1
    funext j
    change eLpNorm (w j • A T j) p volume = _
    rw [eLpNorm_const_smul, hw]
  have hFrow (T : X) (x : Euclidean d) :
      eLpNorm (F T x) q Measure.count =
        eLpNorm (fun j => dyadicWeight s (level j) * ‖A T j x‖ₑ) q Measure.count := by
    rw [← eLpNorm_enorm (F T x) AEStronglyMeasurable.of_discrete]
    congr 1
    funext j
    change ‖w j * A T j x‖ₑ = _
    rw [← smul_eq_mul, enorm_smul, hw]
  have hF (T : X) :
      mixedELpNorm volume Measure.count p q (F T) =
        triebelLizorkinExpression level s p q (A T) := by
    change eLpNorm (fun x => eLpNorm (F T x) q Measure.count) p volume =
      eLpNorm (fun x => eLpNorm (fun j => dyadicWeight s (level j) * ‖A T j x‖ₑ) q Measure.count)
        p volume
    simp only [hFrow]
  have hBtest (j : ι) (x : Euclidean d) : ∃ v : V, ∀ T, e T v = B T j x := by
    obtain ⟨v, hv⟩ := htest j x
    exact ⟨w j • v, fun T => by simp [B, hv T, smul_eq_mul]⟩
  constructor
  · simp_rw [← hB]
    refine mixedDyadicBanach e B (μ := Measure.count) (ν := volume) hq hp ?_ ?_ hBtest P hP ?_
    · intro T j
      exact ((hcont T j).const_mul (w j)).measurable
    · intro T
      exact Measurable.of_discrete
    · intro T hT v
      rw [hB] at hT ⊢
      exact (hbound T v).1 hT
  · intro hpt
    simp_rw [← hF]
    refine mixedDyadicBanach e F (μ := volume) (ν := Measure.count) hp hq
      (fun _ _ => Measurable.of_discrete) ?_ (fun x j => hBtest j x) P hP ?_
    · intro T
      simp_rw [hFrow]
      exact measurable_count_eLpNorm (fun j => (hcont T j).measurable.enorm.const_mul _) q
        (zero_lt_one.trans_le hq).ne'
    · intro T hT v
      rw [hF] at hT ⊢
      exact (hbound T v).2 hpt hT

open private continuous_testSeminorm from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.TestedBlockSums
open private annular_dilate_eventually_zero from MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms

private theorem inhomogeneous_norms_banach {d : ℕ} (hd : 1 ≤ d)
    (a : InhomogeneousResolution d) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsDyadicBanach (inhomogeneousBesovNorm a s p q) ∧
      (p < ∞ → IsDyadicBanach (inhomogeneousTriebelLizorkinNorm a s p q)) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨K, D, hD, hbound⟩ := inhomogeneous_test_bound hd (p := p) (q := q) s a
  let A : Tempered.Distribution d →ₗ[ℂ] (ℕ → Euclidean d → ℂ) :=
    { toFun := fun T j => inhomogeneousBlockFun a j T
      map_add' := by
        intro T U
        ext j x
        simp [Specs.FourierAN06.Scales.inhomogeneousBlockFun, Specs.FourierAN06.Scales.blockFun]
      map_smul' := by
        intro c T
        ext j x
        simp [Specs.FourierAN06.Scales.inhomogeneousBlockFun, Specs.FourierAN06.Scales.blockFun] }
  let C : ℝ≥0 := ⟨D, hD⟩
  let P : Seminorm ℂ (Schwartz d) := C • Specs.FourierAN06.Scales.testSeminorm (d := d) K
  have hP : Continuous P := (continuous_testSeminorm K).const_smul C
  refine resolutionBanach (LinearEquiv.refl ℂ (Tempered.Distribution d)) A
    (fun j : ℕ => (j : ℤ)) s hp hq ?_ ?_ P hP ?_
  · intro T j
    exact (blockFun_temperate (InhomogeneousResolution.symbol a j) T).1.continuous
  · intro j x
    exact ⟨schwartzFourier d (frequencyTest (InhomogeneousResolution.symbol a j) x), fun _ => rfl⟩
  · intro T v
    let B := inhomogeneousBesovNorm a s p q T
    let F := inhomogeneousTriebelLizorkinNorm a s p q T
    change (B < ∞ → ‖T v‖ ≤ B.toReal * P v) ∧
      (p < ∞ → F < ∞ → ‖T v‖ ≤ F.toReal * P v)
    rw [show P v = D * Specs.FourierAN06.Scales.testSeminorm K v from rfl]
    simpa only [mul_assoc, mul_left_comm D] using hbound T v

private theorem homogeneous_norms_banach {d : ℕ} (hd : 1 ≤ d)
    (a : HomogeneousResolution d) (s : ℝ) {p q : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    IsDyadicBanach (homogeneousBesovNorm a s p q) ∧
      (p < ∞ → IsDyadicBanach (homogeneousTriebelLizorkinNorm a s p q)) := by
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : Fact (1 ≤ q) := ⟨hq⟩
  obtain ⟨K, D, hD, hbound⟩ := homogeneous_test_bound hd (p := p) (q := q) s a
  let A : PolynomialQuotient d →ₗ[ℂ] (ℤ → Euclidean d → ℂ) :=
    LinearMap.pi (annularBlockFun a.annular)
  let C : ℝ≥0 := ⟨D, hD⟩
  let P : Seminorm ℂ (momentTests d) := C •
    (Specs.FourierAN06.Scales.testSeminorm (d := d) K).comp (momentTests d).subtype
  have hP : Continuous P :=
    ((continuous_testSeminorm K).comp continuous_subtype_val).const_smul C
  refine resolutionBanach (polynomialQuotientEquiv d).toLinearEquiv A id s hp hq ?_ ?_ P hP ?_
  · intro T j
    exact (annularBlockFun_temperate a.annular j T).1.continuous
  · intro j x
    let t := frequencyTest (a.annular.toCompactSymbol.dyadicDilate j) x
    have ht : schwartzFourier d t ∈ momentTests d := by
      apply Specs.FourierAN06.Scales.fourier_mem_momentTests_of_eventuallyEq_zero
      filter_upwards [annular_dilate_eventually_zero a.annular j] with ξ hξ
      rw [show t ξ = _ from frequencyTest_apply _ _ _, hξ, mul_zero]
    refine ⟨⟨schwartzFourier d t, ht⟩, fun T => ?_⟩
    obtain ⟨U, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) T
    rfl
  · intro T v
    obtain ⟨U, rfl⟩ := Submodule.Quotient.mk_surjective (polynomials d) T
    let Q : PolynomialQuotient d := Submodule.Quotient.mk U
    let B := homogeneousBesovNorm a s p q Q
    let F := homogeneousTriebelLizorkinNorm a s p q Q
    change (B < ∞ → ‖U (v : Schwartz d)‖ ≤ B.toReal * P v) ∧
      (p < ∞ → F < ∞ → ‖U (v : Schwartz d)‖ ≤ F.toReal * P v)
    rw [show P v = D * Specs.FourierAN06.Scales.testSeminorm K (v : Schwartz d) from rfl]
    simpa only [mul_assoc, mul_left_comm D] using hbound U v

theorem inhomogeneousBesovBanach : Specs.FourierAN06.Scales.inhomogeneousBesovBanachType := by
  intro d hd a s p q hp hq
  exact ⟨(inhomogeneous_norms_banach hd a s hp hq).1,
    fun b => inhomogeneousBesovCutoffEquivalence hd a b s p q hp hq⟩

theorem homogeneousBesovBanach : Specs.FourierAN06.Scales.homogeneousBesovBanachType := by
  intro d hd a s p q hp hq
  exact ⟨(homogeneous_norms_banach hd a s hp hq).1,
    fun b => homogeneousBesovCutoffEquivalence hd a b s p q hp hq⟩

theorem inhomogeneousTriebelLizorkinBanach :
    Specs.FourierAN06.Scales.inhomogeneousTriebelLizorkinBanachType := by
  intro d hd a s p q hp hpt hq
  exact ⟨(inhomogeneous_norms_banach hd a s hp hq).2 hpt,
    fun b => inhomogeneousTriebelLizorkinCutoffEquivalence hd a b s p q hp hpt hq⟩

theorem homogeneousTriebelLizorkinBanach :
    Specs.FourierAN06.Scales.homogeneousTriebelLizorkinBanachType := by
  intro d hd a s p q hp hpt hq
  exact ⟨(homogeneous_norms_banach hd a s hp hq).2 hpt,
    fun b => homogeneousTriebelLizorkinCutoffEquivalence hd a b s p q hp hpt hq⟩

end

end FourierAN06.Scales
