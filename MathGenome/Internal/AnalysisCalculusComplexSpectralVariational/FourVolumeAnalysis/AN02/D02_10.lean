import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D02_10
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set
open scoped Topology
open Specs.FourVolumeAnalysis.AN02.D02_10
namespace FourVolumeAnalysis.AN02.D02_10

private lemma positive_square : ContDiff ℝ 1 (fun x : ℝ => max x 0 ^ 2) := by
  have hd : ∀ x : ℝ, HasDerivAt (fun y : ℝ => max y 0 ^ 2) (2 * max x 0) x := by
    intro x
    rcases lt_trichotomy x 0 with h|rfl|h
    · rw [max_eq_right h.le, mul_zero]
      apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds h] with y hy
      simp [max_eq_right (le_of_lt hy)]
    · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have ht : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_id.max (continuous_const (y := (0 : ℝ)))).continuousAt
          (x := (0 : ℝ))).continuousWithinAt (s := {0}ᶜ) |>.tendsto
      apply ht.congr'
      filter_upwards with t
      rcases le_or_gt t 0 with ht'|ht'
      · simp [max_eq_right ht']
      · simp [max_eq_left ht'.le, pow_two, ht'.ne']
    · rw [max_eq_left h.le]
      have hp : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
        simpa using hasDerivAt_pow 2 x
      apply hp.congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds h] with y hy
      simp [max_eq_left (le_of_lt hy)]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (hd x).differentiableAt, ?_⟩
  rw [show deriv (fun y : ℝ => max y 0 ^ 2) = fun x => 2 * max x 0 from
    funext fun x => (hd x).deriv]
  fun_prop

private lemma smooth : ContDiff ℝ 1 psi := by
  have e : psi = fun t => 30 * max (t - 1) 0 ^ 2 * max (2 - t) 0 ^ 2 := by
    ext t
    simp only [psi, mem_Icc]
    split
    · next h => rw [max_eq_left (sub_nonneg.mpr h.1), max_eq_left (sub_nonneg.mpr h.2)]
    · next h =>
        push Not at h
        by_cases ht : 1 ≤ t
        · simp [max_eq_right (sub_nonpos.mpr (h ht).le)]
        · simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge ht))]
  rw [e]
  exact (contDiff_const.mul (positive_square.comp (contDiff_id.sub contDiff_const))).mul
    (positive_square.comp (contDiff_const.sub contDiff_id))

private lemma mass : (∫ t, psi t) = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc 1 2)
    (fun t ht => by simp [psi, ht]), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  let F := fun t : ℝ => 6*(t-1)^5 - 15*(t-1)^4 + 10*(t-1)^3
  have hd : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt F (psi t) t := by
    intro t ht
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
    rw [psi, ite_eq_left ht]
    have h := (hasDerivAt_id' t).sub_const 1
    convert (((h.pow 5).const_mul 6).sub ((h.pow 4).const_mul 15)).add
      ((h.pow 3).const_mul 10) using 1
    norm_num [F, Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (smooth.continuous.intervalIntegrable _ _)]
  norm_num [F]

theorem psi_properties :
  ContDiff ℝ 1 psi ∧ (∀ t, 0 ≤ psi t) ∧ (∫ t, psi t) = 1 := by
  refine ⟨smooth, fun t => ?_, mass⟩
  unfold psi
  split <;> positivity

private lemma support_bounds {p s : ℝ} (hp : p ≠ 0) (hs : psi (s / p^2) ≠ 0) :
    p^2 ≤ s ∧ s ≤ 2*p^2 := by
  have hm : s / p^2 ∈ Icc (1 : ℝ) 2 := by
    by_contra hn
    exact hs (by simp [psi, hn])
  have h := sq_pos_of_ne_zero hp
  exact ⟨by simpa using (le_div_iff₀ h).mp hm.1, (div_le_iff₀ h).mp hm.2⟩

theorem fiber_limit :
  ∀ s : ℝ, 0 < s →
    (∀ᶠ p in 𝓝 0, fiber p s = 0) ∧
    HasDerivAt (fun p => fiber p s) 0 0 ∧
    Tendsto (fun p => increment p s) (𝓝[≠] 0) (𝓝 0) := by
  intro s hs
  have he : ∀ᶠ p : ℝ in 𝓝 0, fiber p s = 0 := by
    have hc : Continuous (fun p : ℝ => 2*p^2) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (gt_mem_nhds
      (show 2*(0:ℝ)^2 < s by simpa using hs))] with p hp
    by_cases h : p = 0
    · simp [fiber, h]
    have hz : psi (s / p^2) = 0 := by
      by_contra hn
      exact (not_le.mpr hp) (support_bounds h hn).2
    simp [fiber, hz]
  refine ⟨he, (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq he, ?_⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with p hp
  simp [increment, hp, show fiber 0 s = 0 by simp [fiber]]

private lemma fiber_cont (p : ℝ) : Continuous (fiber p) := by
  change Continuous (fun s => fiber p s)
  by_cases h : p = 0
  · simp [fiber, h, continuous_const]
  simpa only [fiber, h, ↓reduceIte, id_eq, Function.comp_def] using
    (smooth.continuous.comp (continuous_id.div_const (p^2))).const_mul p⁻¹

private lemma small {p : ℝ} (hp : |p| < 1 / Real.sqrt 2) : 2*p^2 < 1 := by
  have h := (lt_div_iff₀ (by positivity : 0 < Real.sqrt 2)).mp hp
  have h' := pow_lt_pow_left₀ h (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow, sq_abs, Real.sq_sqrt (by norm_num), one_pow, mul_comm] at h'
  exact h'

theorem integral_formula :
  ∀ p : ℝ, |p| < 1 / Real.sqrt 2 →
    IntegrableOn (fiber p) (Ioo 0 1) ∧ (∫ s in Ioo 0 1, fiber p s) = p ∧
    (p ≠ 0 → (∫ s in Ioo 0 1, |increment p s|) = 1) := by
  intro p hp
  refine ⟨(fiber_cont p).integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  by_cases h : p = 0
  · simp [fiber, h]
  have hi : (∫ s in Ioo 0 1, fiber p s) = p := by
    have he : fiber p = fun s => p⁻¹ * psi (s / p^2) := by ext; simp [fiber, h]
    rw [he, integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero,
      Measure.integral_comp_div, mass, smul_eq_mul, abs_of_nonneg (sq_nonneg p)]
    · field_simp
    · intro s hs
      by_contra hn
      obtain ⟨hl, hu⟩ := support_bounds h hn
      exact hs ⟨lt_of_lt_of_le (sq_pos_of_ne_zero h) hl, lt_of_le_of_lt hu (small hp)⟩
  refine ⟨hi, fun _ => ?_⟩
  have he : ∀ s, |increment p s| = fiber p s / p := by
    intro s
    simp only [increment, fiber, h, ↓reduceIte, sub_zero]
    apply abs_of_nonneg
    rw [div_eq_mul_inv, mul_comm p⁻¹, mul_assoc]
    exact mul_nonneg (psi_properties.2.1 _) (mul_self_nonneg _)
  simp_rw [he]
  rw [integral_div, hi, div_self h]

private lemma near_zero : ∀ᶠ p : ℝ in 𝓝 0, |p| < 1 / Real.sqrt 2 :=
  continuous_abs.continuousAt.eventually
    (gt_mem_nhds (show |(0:ℝ)| < 1 / Real.sqrt 2 by rw [abs_zero]; positivity))

theorem integral_derivative :
  HasDerivAt (fun p => ∫ s in Ioo 0 1, fiber p s) 1 0 := by
  apply (hasDerivAt_id' (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [near_zero] with p hp
  exact (integral_formula p hp).2.1

theorem no_majorant :
  ¬ ∃ b : ℝ → ℝ, IntegrableOn b (Ioo 0 1) ∧
    ∀ᶠ p in 𝓝[≠] 0, ∀ᵐ s ∂volume.restrict (Ioo 0 1), |increment p s| ≤ b s := by
  rintro ⟨b, hb, hbound⟩
  have hc : Tendsto (fun p => ∫ s in Ioo 0 1, increment p s) (𝓝[≠] 0) (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Ioo (0:ℝ) 1)) (F := increment) (f := fun _ => 0)
      (l := 𝓝[≠] (0:ℝ)) b
      (Eventually.of_forall fun p =>
        (((fiber_cont p).sub (fiber_cont 0)).div_const p).aestronglyMeasurable)
      (by simpa only [Real.norm_eq_abs] using hbound) hb
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact (fiber_limit s hs.1).2.2)
    simpa using ht
  have hu : Tendsto (fun p => ∫ s in Ioo 0 1, increment p s) (𝓝[≠] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [near_zero.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with p hp hn
    have h : p ≠ 0 := hn
    simp only [increment, show ∀ s, fiber 0 s = 0 by simp [fiber], sub_zero]
    rw [integral_div, (integral_formula p hp).2.1, div_self h]
  exact zero_ne_one (tendsto_nhds_unique hc hu)

end FourVolumeAnalysis.AN02.D02_10
