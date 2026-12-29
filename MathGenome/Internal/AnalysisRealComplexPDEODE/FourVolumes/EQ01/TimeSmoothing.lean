import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.TimeSmoothing
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Function Filter
open scoped Topology ContDiff Convolution
noncomputable section
namespace FourVolumes.EQ01
open private smul_int from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Primitive
namespace Smooth
variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  {T : {t : ℝ // 0 < t}} {u : ℝ → X} {g : ℝ → Y}
local notation "νT" => Time.timeMeasure T

instance finiteTime (T : {t : ℝ // 0 < t}) : IsFiniteMeasure (Time.timeMeasure T) := by
  unfold Time.timeMeasure Time.timeInterval
  infer_instance

/-- Contract time toward the midpoint so the entire kernel fits in the open interval. -/
structure Scale (T : {t : ℝ // 0 < t}) where
  b : ContDiffBump (0 : ℝ)
  a : ℝ
  lo : 1/2 ≤ a
  eqn : a * T.val = T.val - 4 * b.rOut

variable (q : Scale T)

def center (t : ℝ) := q.a * t + 2 * q.b.rOut
def K (t s : ℝ) := q.b.normed volume (center q t - s)
def avg (u : ℝ → X) (t : ℝ) := ∫ s, K q t s • u s ∂νT

theorem near {t s : ℝ} (ht : t ∈ Time.timeInterval T)
    (hs : |center q t - s| ≤ q.b.rOut) :
    s ∈ Time.timeInterval T ∧ dist s t ≤ 3 * q.b.rOut := by
  obtain ⟨ht₁, ht₂⟩ := ht
  have h := q.eqn
  have ha := q.lo
  have hr := q.b.rOut_pos
  have h1 : q.a ≤ 1 := by nlinarith [T.property]
  rw [abs_le] at hs
  unfold center at hs
  rw [Real.dist_eq, abs_le]
  change (0 < s ∧ s < T.val) ∧ _
  constructor <;> constructor <;> nlinarith

theorem test {t : ℝ} (ht : t ∈ Time.timeInterval T) : Time.IsTimeTest T (K q t) := by
  have h : tsupport (K q t) ⊆ {s | |center q t - s| ≤ q.b.rOut} := by
    apply closure_minimal _ (isClosed_le (by fun_prop) continuous_const)
    intro s hs
    change center q t - s ∈ support (q.b.normed volume) at hs
    rw [q.b.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact hs.le
  refine ⟨q.b.contDiff_normed.comp (contDiff_const.sub contDiff_id), ?_,
    fun s hs => (near q ht (h hs)).1⟩
  exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (s := Icc 0 T.val)
    (fun s hs => Ioo_subset_Icc_self (near q ht (h hs)).1)

theorem mass {t : ℝ} (ht : t ∈ Time.timeInterval T) : (∫ s, K q t s ∂νT) = 1 := by
  unfold Time.timeMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun s hs => by_contra fun hn => hs ((test q ht).2.2 (subset_tsupport _ hn)))]
  unfold K
  rw [integral_sub_left_eq_self, q.b.integral_normed]

omit [CompleteSpace X] in
theorem smooth (hu : Integrable u νT) : ContDiff ℝ ∞ (avg q u) := by
  exact ((q.b.hasCompactSupport_normed (μ := volume)).contDiff_convolution_right (n := ⊤)
    (ContinuousLinearMap.lsmul ℝ ℝ (E := X)).flip hu.locallyIntegrable
    q.b.contDiff_normed).comp (f := center q) (by unfold center; fun_prop)

theorem derivative (i : X →L[ℝ] Y) (hu : Integrable u νT)
    (hd : Time.HasTimeDeriv T (i ∘ u) g) {t : ℝ} (ht : t ∈ Time.timeInterval T) :
    i (deriv (avg q u) t) = q.a • avg q g t := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ (E := X)).flip
  have hc : HasDerivAt (center q) q.a t := by
    unfold center; simpa only [mul_one] using ((hasDerivAt_id' t).const_mul q.a).add_const (2*q.b.rOut)
  have hi : Integrable ((Time.timeInterval T).indicator u) volume := (integrable_indicator_iff (measurableSet_Ioo)).mpr hu
  have H := ((q.b.hasCompactSupport_normed (μ := volume)).hasDerivAt_convolution_right L
    hi.locallyIntegrable q.b.contDiff_normed (center q t)).scomp t hc
  let D := fun s => deriv (q.b.normed volume) (center q t - s)
  have e : deriv (avg q u) t = q.a • ∫ s, D s • u s ∂νT := by
    have E (k : ℝ → ℝ) (x : ℝ) : (((Time.timeInterval T).indicator u) ⋆[L, volume] k) x =
        ∫ s, k (x - s) • u s ∂νT := by
      rw [convolution_def, Time.timeMeasure, ← integral_indicator (show MeasurableSet (Time.timeInterval T) from measurableSet_Ioo)]
      apply integral_congr_ae
      filter_upwards with s
      by_cases hs : s ∈ Time.timeInterval T
      · rw [indicator_of_mem hs, indicator_of_mem hs]; rfl
      · rw [indicator_of_notMem hs, indicator_of_notMem hs, map_zero]; rfl
    have h := H.deriv
    unfold comp at h
    simp only [E] at h
    exact h
  have d : deriv (K q t) = fun s => -D s := by
    funext s
    have h := (q.b.contDiff_normed (n := ⊤) (μ := volume)).differentiable
      (by simp) (center q t - s)
    unfold K; simpa only [D, comp_def, mul_neg, mul_one, id_eq] using (h.hasDerivAt.comp s ((hasDerivAt_id' s).const_sub (center q t))).deriv
  have hD : Continuous D := by
    have h := (test q ht).1.continuous_deriv (by simp)
    rw [d] at h
    simpa only [Pi.neg_def, neg_neg] using (show Continuous (fun s => - -D s) from h.neg)
  rw [e, map_smul, ← i.integral_comp_comm (smul_int hu hD)]
  have w := hd.2.2 _ (test q ht)
  simp only [d, neg_smul, integral_neg, neg_neg, comp_apply] at w
  simp only [map_smul]
  exact congrArg (q.a • ·) w

/-- Change of variables in the output time costs at most the reciprocal slope. -/
theorem col (s : ℝ) : (∫ t, K q t s ∂νT) ≤ 2 := by
  have ha : 0 < q.a := by linarith [q.lo]
  have e : (fun t => K q t s) = fun t => q.b.normed volume (q.a*t + (2*q.b.rOut-s)) := by
    funext t
    simp [K, center, add_sub_assoc]
  have hi : Integrable (fun t => K q t s) volume := by
    rw [e]
    apply (integrable_comp_mul_left_iff (fun x => q.b.normed volume (x + (2*q.b.rOut-s))) ha.ne').mpr
    exact (q.b.integrable_normed (μ := volume)).comp_add_right _
  refine (setIntegral_le_integral hi (.of_forall fun t => q.b.nonneg_normed _)).trans ?_
  rw [e, Measure.integral_comp_mul_left (fun x => q.b.normed volume (x + (2*q.b.rOut-s))),
    integral_add_right_eq_self, q.b.integral_normed, smul_eq_mul, mul_one,
    abs_of_pos (inv_pos.mpr ha), inv_le_iff_one_le_mul₀ ha]
  linarith [q.lo]


/-- Compare to a uniformly continuous path. Multiply the error by twice its norm
    so that Young’s inequality gives a bound in terms of squared errors. -/
theorem point (hu : Integrable u νT) {v : ℝ → X}
    (hv : Integrable (fun s => ‖u s - v s‖^2) νT)
    {δ : ℝ} (hδ : ∀ s t, dist s t ≤ 3*q.b.rOut → ‖v s - v t‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Time.timeInterval T) :
    ‖avg q u t - u t‖^2 ≤ 3 * (∫ s, K q t s * ‖u s - v s‖^2 ∂νT) +
      3 * (δ^2 + ‖u t - v t‖^2) := by
  let d := ‖avg q u t - u t‖
  let C := d^2 + 3*(δ^2 + ‖u t - v t‖^2)
  have hk := (test q ht).1.continuous
  have h : Integrable (K q t) νT := hk.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi : Integrable (fun s => K q t s * ‖u s - v s‖^2) νT := smul_int hv hk
  have B : ‖∫ s, (2*d) • (K q t s • u s - K q t s • u t) ∂νT‖ ≤
      ∫ s, 3 * (K q t s * ‖u s - v s‖^2) + K q t s * C ∂νT := by
    apply norm_integral_le_of_norm_le ((hi.const_mul 3).add (h.mul_const C))
    filter_upwards with s
    have hn : 0 ≤ K q t s := q.b.nonneg_normed _
    have hd : 0 ≤ d := norm_nonneg _
    rw [← smul_sub, norm_smul, norm_smul, Real.norm_of_nonneg hn,
      Real.norm_of_nonneg (by positivity : 0 ≤ 2*d)]
    by_cases hz : K q t s = 0
    · simp [hz]
    have hs : center q t - s ∈ support (q.b.normed volume) := hz
    rw [q.b.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have H := hδ s t (near q ht hs.le).2
    have A := dist_triangle (u s) (v s) (u t)
    have D := dist_triangle (v s) (v t) (u t)
    simp only [dist_eq_norm] at A D
    rw [norm_sub_rev (v t)] at D
    have E : 2*d*‖u s-u t‖ ≤ 3*‖u s-v s‖^2+C := by
      unfold C
      nlinarith [mul_le_mul_of_nonneg_left (show ‖u s-u t‖ ≤ ‖u s-v s‖+δ+‖u t-v t‖ by linarith) hd,
        sq_nonneg (d - 3*‖u s-v s‖), sq_nonneg (d - 3*δ), sq_nonneg (d - 3*‖u t-v t‖)]
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left E hn]
  rw [integral_smul, integral_sub (smul_int hu hk) (h.smul_const _),
    integral_smul_const, mass q ht, one_smul, norm_smul, Real.norm_of_nonneg
      (show 0 ≤ 2*d by unfold d; positivity), integral_add (hi.const_mul 3) (h.mul_const C),
    integral_const_mul, integral_mul_const, mass q ht] at B
  change 2*d*d ≤ _ at B
  change d^2 ≤ _
  unfold C at B
  linarith

theorem avg_mem (hu : MemLp u 2 νT) : MemLp (avg q u) 2 νT := by
  have hc := (smooth q (hu.integrable (by norm_num))).continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T.val)).exists_bound_of_continuousOn hc.continuousOn
  apply MemLp.of_bound hc.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (show MeasurableSet (Time.timeInterval T) from measurableSet_Ioo)]
    with t ht using hC t (Ioo_subset_Icc_self ht)

/-- Integrating the pointwise bound uses the column mass bound after Fubini. -/
theorem estimate (hu : MemLp u 2 νT) {v : ℝ → X}
    (hv : Integrable (fun s => ‖u s - v s‖^2) νT)
    {δ : ℝ} (hδ : ∀ s t, dist s t ≤ 3*q.b.rOut → ‖v s - v t‖ ≤ δ) :
    (∫ t, ‖avg q u t - u t‖^2 ∂νT) ≤ 9 * (∫ s, ‖u s - v s‖^2 ∂νT) +
      3 * ((νT).real univ * δ^2) := by
  let f := fun s => ‖u s - v s‖^2
  let F := fun t s => K q t s * f s
  have hi : Integrable (uncurry F) ((νT).prod νT) := by
    obtain ⟨C,hC⟩ := (q.b.hasCompactSupport_normed (μ := volume)).exists_bound_of_continuous
      q.b.continuous_normed
    have hk : Continuous (fun p : ℝ × ℝ => K q p.1 p.2) :=
      q.b.continuous_normed.comp (by unfold center; fun_prop : Continuous
        (fun p : ℝ × ℝ => center q p.1 - p.2))
    exact (hv.comp_snd νT).bdd_mul hk.aestronglyMeasurable (.of_forall fun p => hC _)
  have A : (∫ t, ∫ s, F t s ∂νT ∂νT) ≤ 2 * ∫ s, f s ∂νT := by
    rw [integral_integral_swap hi, ← integral_const_mul]
    apply integral_mono hi.integral_prod_right (hv.const_mul 2)
    intro s
    dsimp [F]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (col q s) (sq_nonneg _)
  have B : Integrable (fun t => ‖avg q u t - u t‖^2) νT :=
    by have h : MemLp (avg q u - u) (↑(2 : ℕ)) νT := by simpa using (avg_mem q hu).sub hu
       exact h.integrable_norm_pow (by decide)
  have h := integral_mono_ae B ((hi.integral_prod_left.const_mul 3).add
    (((integrable_const (δ^2)).add hv).const_mul 3))
    ((ae_restrict_mem (show MeasurableSet (Time.timeInterval T) from measurableSet_Ioo)).mono
      fun t ht => point q (hu.integrable (by norm_num)) hv hδ ht)
  simp only [Pi.add_apply] at h
  have hc : Integrable (fun x => δ^2 + ‖u x - v x‖^2) νT := (integrable_const _).add hv
  rw [integral_add (hi.integral_prod_left.const_mul 3)
      (hc.const_mul 3), integral_const_mul,
      integral_const_mul, integral_add (integrable_const _) hv, integral_const, smul_eq_mul] at h
  simp only [uncurry_apply_pair] at h
  unfold f at A
  linarith

theorem conv (Q : ℕ → Scale T) (hr : Tendsto (fun n => (Q n).b.rOut) atTop (𝓝 0))
    (hu : MemLp u 2 νT) :
    Tendsto (fun n => eLpNorm (avg (Q n) u - u) 2 νT) atTop (𝓝 0) := by
  have H : Tendsto (fun n => ∫ t, ‖avg (Q n) u t - u t‖^2 ∂νT) atTop (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun a ha => .of_forall fun n =>
      ha.trans_le (integral_nonneg fun t => sq_nonneg _), ?_⟩
    intro ε hε
    have h0 : Tendsto (fun d : ℝ => 9*d + 3*((νT).real univ*d^2)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun d : ℝ => 9*d + 3*((νT).real univ*d^2)) := by fun_prop
      simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨δ,hδ,hsmall⟩ := ((show ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d from self_mem_nhdsWithin).and
      (h0.eventually (gt_mem_nhds hε))).exists
    have hu' : MemLp u (ENNReal.ofReal 2) νT := by simpa using hu
    obtain ⟨v,hc,he,hv,hm⟩ := hu'.exists_hasCompactSupport_integral_rpow_sub_le
      (by norm_num) (show 0 < δ from hδ)
    simp only [Real.rpow_two, ENNReal.ofReal_ofNat] at he hm
    have hi : MemLp (u - v) (↑(2 : ℕ)) νT := by simpa using hu.sub hm
    obtain ⟨r,hrp,hrv⟩ := Metric.uniformContinuous_iff.mp
      (hc.uniformContinuous_of_continuous hv) δ hδ
    filter_upwards [hr.eventually (gt_mem_nhds (show 0 < r/3 by positivity))] with n hn
    have B := estimate (Q n) hu (v := v) (hi.integrable_norm_pow (by decide))
      (δ := δ) (fun s t hst => by
        rw [← dist_eq_norm]
        exact (hrv (show dist s t < r by change (Q n).b.rOut < r/3 at hn; linarith)).le)
    exact lt_of_le_of_lt (B.trans (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl)) hsmall
  have A := ENNReal.tendsto_ofReal (H.rpow_const (p := (2:ℝ)⁻¹) (Or.inr (by norm_num)))
  rw [Real.zero_rpow (by norm_num : (2:ℝ)⁻¹ ≠ 0), ENNReal.ofReal_zero] at A
  refine A.congr' (.of_forall fun n => ?_)
  dsimp only
  rw [((avg_mem (Q n) hu).sub hu).eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
  simp

theorem seq (T : {t : ℝ // 0 < t}) :
    ∃ Q : ℕ → Scale T, Tendsto (fun n => (Q n).b.rOut) atTop (𝓝 0) ∧
      Tendsto (fun n => (Q n).a) atTop (𝓝 1) := by
  let x := fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)
  have hx : Tendsto x atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp := T.property
  let r := fun n => T.val / 8 * x n
  have hr (n : ℕ) : 0 < r n := by unfold r x; positivity
  let Q : ℕ → Scale T := fun n =>
    ⟨⟨r n / 2, r n, by linarith [hr n], by linarith [hr n]⟩, 1 - x n/2,
      by have h : x n ≤ 1 := by
           unfold x
           exact div_le_self zero_le_one (by simp)
         linarith,
      by change (1 - x n/2)*T.val = T.val - 4*r n; unfold r; ring⟩
  refine ⟨Q, ?_, ?_⟩
  · change Tendsto r _ _
    simpa [r] using hx.const_mul (T.val/8)
  · change Tendsto (fun n => 1 - x n/2) _ _
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hx.div_const 2)

end Smooth
open Smooth

theorem timeSmoothing : Time.timeSmoothing := by
  intro T X Y _ _ _ _ _ _ i u g hu hg hd
  obtain ⟨Q,hr,ha⟩ := Smooth.seq T
  have hi := hu.integrable (by norm_num)
  refine ⟨fun n => avg (Q n) u, fun n => smooth _ hi, Smooth.conv Q hr hu, ?_⟩
  have A := ENNReal.Tendsto.mul ha.enorm (Or.inr ENNReal.zero_ne_top)
    (Smooth.conv Q hr hg) (Or.inr (by simp))
  have B := ENNReal.Tendsto.mul ((ha.sub_const 1).enorm) (Or.inr hg.eLpNorm_ne_top)
    (tendsto_const_nhds (x := eLpNorm g 2 (Time.timeMeasure T))) (Or.inr (by simp))
  have C := A.add B
  simp only [mul_zero, sub_self, enorm_zero, zero_mul, add_zero] at C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds C
    (fun n => bot_le) (fun n => ?_)
  have E : i ∘ deriv (avg (Q n) u) - g =ᵐ[Time.timeMeasure T]
      (Q n).a • (avg (Q n) g - g) + ((Q n).a - 1) • g := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Time.timeInterval T) from measurableSet_Ioo)]
      with t ht
    simp only [Pi.sub_apply, comp_apply, derivative (Q n) i hi hd ht, Pi.add_apply,
      Pi.smul_apply, smul_sub, sub_smul, one_smul]
    abel
  dsimp only
  rw [eLpNorm_congr_ae E]
  refine (eLpNorm_add_le (by norm_num : (1 : ENNReal) ≤ 2)).trans ?_
  rw [eLpNorm_const_smul, eLpNorm_const_smul]

end FourVolumes.EQ01
