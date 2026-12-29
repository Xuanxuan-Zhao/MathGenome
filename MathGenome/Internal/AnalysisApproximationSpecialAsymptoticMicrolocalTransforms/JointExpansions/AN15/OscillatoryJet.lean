import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.OscillatoryJet
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C02_GAMMA_MOMENT
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open MeasureTheory Set Filter Topology Complex Asymptotics ContDiff
namespace JointExpansions.AN15
noncomputable section

private structure Tail (a : ℝ) (f : ℝ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ f (Ioi 0)
  zero : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0
  power : ∃ c : ℂ, ∀ᶠ t in atTop, f t = c * ↑(t ^ a)

private lemma Tail.next {a : ℝ} {f : ℝ → ℂ} (h : Tail a f) :
    Tail (a - 1) (deriv f) := by
  obtain ⟨c,hc⟩ := h.power
  refine ⟨h.smooth.deriv_of_isOpen isOpen_Ioi (by simp), ?_, c * a, ?_⟩
  · obtain ⟨b,hb,hz⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.zero
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    exact ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq
      (mem_of_superset (isOpen_Ioo.mem_nhds ht) hz)).deriv
  obtain ⟨b,hb⟩ := eventually_atTop.1 hc
  filter_upwards [eventually_gt_atTop b, eventually_gt_atTop 0] with t ht hp
  have d := ((Real.hasDerivAt_rpow_const (p := a) (x := t) (Or.inl hp.ne')).ofReal_comp.const_mul c)
  simpa [mul_assoc] using (d.congr_of_eventuallyEq
    (show f =ᶠ[𝓝 t] fun x => c * ↑(x ^ a) from
      (eventually_gt_nhds ht).mono fun x hx => hb x hx.le)).deriv

private def E (z : ℂ) (t : ℝ) := exp (-(z * t))

private lemma enorm (z : ℂ) (t : ℝ) : ‖E z t‖ = Real.exp (-z.re * t) := by
  simp [E, norm_exp]

private lemma intTail {f : ℝ → ℂ} (hc : ContinuousOn f (Ioi 0))
    (hz : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = 0)
    {a C : ℝ} (ha : a < -1) (hb : ∀ᶠ t in atTop, ‖f t‖ ≤ C * t ^ a) :
    IntegrableOn f (Ioi 0) := by
  refine integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mpr
    ⟨?_, ?_, hc.locallyIntegrableOn measurableSet_Ioi⟩
  · obtain ⟨b,h⟩ := eventually_atTop.1 hb
    let r := max b 1
    have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    refine ⟨Ioi r, Ioi_mem_atTop _, Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt ha hr).const_mul C)
      ((hc.mono (Ioi_subset_Ioi hr.le)).aestronglyMeasurable measurableSet_Ioi) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact h t ((le_max_left b 1).trans (le_of_lt ht))
  · obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hz
    exact ⟨Ioo 0 b, Ioo_mem_nhdsGT hb, (integrableOn_zero (ε' := ℂ)).congr_fun
      (fun t ht => (show f t = 0 from h ht).symm) measurableSet_Ioo⟩

private lemma Tail.decay {a : ℝ} {f : ℝ → ℂ} (h : Tail a f)
    {z : ℂ} (hz : 0 < z.re) (b : ℝ) :
    Tendsto (fun t => ‖E z t * f t‖ * t ^ b) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := h.power
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (a+b) _ hz).const_mul ‖c‖
  rw [mul_zero] at H
  apply H.congr'
  filter_upwards [hc, eventually_gt_atTop 0] with t ht hp
  simp only [ht, norm_mul, enorm, norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hp a), Real.rpow_add hp]
  ring

private lemma Tail.damped {a : ℝ} {f : ℝ → ℂ} (h : Tail a f)
    {z : ℂ} (hz : 0 < z.re) : IntegrableOn (E z * f) (Ioi 0) := by
  refine intTail ((show Continuous (E z) by unfold E; fun_prop).continuousOn.mul
    h.smooth.continuousOn) ?_ (a := -2) (C := 1) (by norm_num) ?_
  · filter_upwards [h.zero] with t ht
    simp [ht]
  filter_upwards [(h.decay hz 2).eventually (gt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with t ht hp
  rw [one_mul, Real.rpow_neg hp.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hp _)]
  exact le_of_lt ht

private lemma Tail.ibp {a : ℝ} {f : ℝ → ℂ} (h : Tail a f)
    {z : ℂ} (hz : 0 < z.re) :
    z * (∫ t in Ioi 0, E z t * f t) = ∫ t in Ioi 0, E z t * deriv f t := by
  have d : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (E z) (-z * E z t) t := by
    intro t _
    simpa [E, mul_comm] using! ((((hasDerivAt_id' t).ofReal_comp.const_mul z).neg).cexp)
  have df : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (deriv f t) t := fun t ht =>
    ((h.smooth.differentiableOn (by simp) t ht).differentiableAt
      (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  have h0 : Tendsto (E z * f) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [h.zero] with t ht
    simp [ht]
  have hi : Tendsto (E z * f) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa [Pi.mul_def] using h.decay hz 0
  have H := integral_Ioi_mul_deriv_eq_deriv_mul (v' := deriv f)
    (u' := fun t => -z * E z t) d df (h.next.damped hz)
    (by simpa [IntegrableOn, Pi.mul_def, mul_assoc] using (h.damped hz).const_mul (-z)) h0 hi
  rw [H]
  simp only [mul_assoc, sub_zero, zero_sub]
  rw [integral_const_mul, neg_mul, neg_neg]

private lemma bound (k : ℕ) {a : ℝ} {f : ℝ → ℂ} (h : Tail a f) (hk : a + 1 < k) :
    ∃ C : ℝ, ∀ z : ℂ, 0 < z.re →
      ‖z‖ ^ k * ‖∫ t in Ioi 0, E z t * f t‖ ≤ C := by
  induction k generalizing a f with
  | zero =>
    obtain ⟨c,hc⟩ := h.power
    have hf : IntegrableOn f (Ioi 0) := by
      refine intTail h.smooth.continuousOn h.zero (a := a) (C := ‖c‖)
        (by push_cast at hk; linarith) ?_
      filter_upwards [hc, eventually_gt_atTop 0] with t ht hp
      simp [ht, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hp a)]
    refine ⟨∫ t in Ioi 0, ‖f t‖, fun z hz => ?_⟩
    rw [pow_zero, one_mul]
    refine norm_integral_le_of_norm_le hf.norm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, enorm]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) (le_of_lt ht)))
  | succ k ih =>
    obtain ⟨C,hC⟩ := ih h.next (by push_cast at hk; linarith)
    refine ⟨C, fun z hz => ?_⟩
    rw [pow_succ, mul_assoc, ← norm_mul, h.ibp hz]
    exact hC z hz

private lemma smoothPower (a : ℝ) :
    ContDiffOn ℝ ∞ (fun t : ℝ => ((t ^ a : ℝ) : ℂ)) (Ioi 0) := by
  exact ofRealCLM.contDiff.comp_contDiffOn
    (contDiffOn_id.rpow_const_of_ne fun t ht => (show 0 < t from ht).ne')

private lemma cutInt {γ : ℝ} (hg : 0 < γ) {χ : ℝ → ℂ}
    (hc : ContDiffOn ℝ ∞ χ (Ioi 0)) (h0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), χ t = 1)
    (hi : ∀ᶠ t in atTop, χ t = 0) :
    IntegrableOn (fun t : ℝ => ↑(t ^ (γ - 1)) * χ t) (Ioi 0) := by
  refine integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mpr
    ⟨?_, ?_, ((smoothPower _).continuousOn.mul hc.continuousOn).locallyIntegrableOn
      measurableSet_Ioi⟩
  · obtain ⟨b,hb⟩ := eventually_atTop.1 hi
    refine ⟨Ioi b, Ioi_mem_atTop _, (integrableOn_zero (ε' := ℂ)).congr_fun ?_ measurableSet_Ioi⟩
    intro t ht
    simp [hb t (le_of_lt ht)]
  obtain ⟨b,hb,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h0
  have H := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := γ - 1) hb).mpr (by linarith)
  refine ⟨Ioo 0 b, Ioo_mem_nhdsGT hb, H.ofReal.congr_fun ?_ measurableSet_Ioo⟩
  intro t ht
  simp [show χ t = 1 from h ht]

private lemma dampLimit {A : ℝ → ℂ} (ha : IntegrableOn A (Ioi 0)) (w : ℂ) (hw : w.re = 0) :
    Tendsto (fun e : ℝ => ∫ t in Ioi 0, E (e + w) t * A t)
      (𝓝[>] 0) (𝓝 (∫ t in Ioi 0, E w t * A t)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖A t‖)
    (.of_forall fun e => (show Continuous (E (e + w)) by unfold E; fun_prop).aestronglyMeasurable.mul
      ha.aestronglyMeasurable) ?_ ha.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with e he
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, enorm, add_re, hw, add_zero, ofReal_re]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt he)) (le_of_lt ht)))
  refine .of_forall fun t => ?_
  have H : Continuous (fun e : ℝ => E (e + w) t * A t) := by unfold E; fun_prop
  simpa using (H.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

private lemma phase {σ L γ : ℝ} (hs : σ = 1 ∨ σ = -1) (hl : 0 < L) :
    exp (-↑γ * log (-(↑σ * I * ↑L))) =
      exp (↑σ * I * ↑Real.pi * ↑γ / 2) * ↑(L ^ (-γ)) := by
  rw [Real.rpow_def_of_pos hl, ofReal_exp, ofReal_mul, ofReal_neg, ← exp_add]
  congr 1
  rw [← neg_mul, log_mul_ofReal L hl _ (by rcases hs with rfl|rfl <;> simp)]
  rcases hs with rfl|rfl <;> simp [log_neg_I, log_I] <;> ring

private lemma jetBound {γ : ℝ} (hg : 0 < γ) {A : ℝ → ℂ}
    (ha : IntegrableOn A (Ioi 0))
    (hf : Tail (γ - 1) (fun t => A t - ↑(t ^ (γ - 1))))
    {k : ℕ} (hk : γ < k) :
    ∃ C : ℝ, ∀ w : ℂ, w.re = 0 → w ∈ slitPlane →
      ‖w‖ ^ k * ‖(∫ t in Ioi 0, E w t * A t) -
        ↑(Real.Gamma γ) * exp (-↑γ * log w)‖ ≤ C := by
  obtain ⟨C,hC⟩ := bound k hf (by linarith)
  refine ⟨C, fun w hw hs => ?_⟩
  have hz : Tendsto (fun e : ℝ => (e : ℂ) + w) (𝓝[>] 0) (𝓝 w) := by
    simpa using! ((continuous_ofReal.add continuous_const :
      Continuous (fun e : ℝ => (e : ℂ) + w)).continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  have hlog := (differentiableAt_log hs).continuousAt.tendsto.comp hz
  have hG := (hlog.const_mul (-(γ : ℂ))).cexp.const_mul (Real.Gamma γ : ℂ)
  apply le_of_tendsto ((hz.norm.pow k).mul ((dampLimit ha w hw).sub hG).norm)
  filter_upwards [self_mem_nhdsWithin] with e he
  let z := (e : ℂ) + w
  have hp : 0 < z.re := by simpa [z,hw] using (show 0 < e from he)
  change ‖z‖ ^ k * ‖(∫ t in Ioi 0, E z t * A t) -
    ↑(Real.Gamma γ) * exp (-↑γ * log z)‖ ≤ C
  obtain ⟨_,hm,heq⟩ := laplaceGammaMoment γ hg z hp
  change (∫ t in Ioi 0, E z t * ↑(t ^ (γ - 1))) = _ at heq
  have hi : IntegrableOn (fun t => E z t * A t) (Ioi 0) := by
    have hh := (hf.damped hp).add hm
    refine hh.congr_fun ?_ measurableSet_Ioi
    intro t _
    simp [E, mul_sub]
  change IntegrableOn (fun t : ℝ => E z t * ↑(t ^ (γ - 1))) (Ioi 0) at hm
  rw [← heq, ← integral_sub hi hm]
  simpa only [mul_sub, E] using hC z hp

theorem oscillatoryJet : Specs.JointExpansions.AN15.oscillatoryJet := by
  intro γ hg χ hc h0 hi σ hs k hk
  let A := fun t : ℝ => ↑(t ^ (γ - 1)) * χ t
  have hf : Tail (γ - 1) (fun t => A t - ↑(t ^ (γ - 1))) := by
    refine ⟨((smoothPower _).mul hc).sub (smoothPower _), ?_, -1, ?_⟩
    · filter_upwards [h0] with t ht
      simp [A, ht]
    filter_upwards [hi] with t ht
    simp [A, ht]
  obtain ⟨C,hC⟩ := jetBound hg (cutInt hg hc h0 hi) hf hk
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with L hl
  let w := -(↑σ * I * ↑L)
  have hw : w.re = 0 := by simp [w]
  have hS : w ∈ slitPlane := Or.inr (by rcases hs with rfl | rfl <;> simp [w, hl.ne'])
  have hn : ‖w‖ = L := by
    rcases hs with rfl | rfl <;> simp [w, Real.norm_eq_abs, abs_of_pos hl]
  have H := hC w hw hS
  rw [hn, mul_comm, show exp (-↑γ * log w) = _ from phase (γ := γ) hs hl] at H
  rw [norm_inv, Real.norm_eq_abs, abs_of_pos (pow_pos hl k), ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hl k)]
  simpa only [w, E, A, neg_mul, neg_neg, mul_assoc] using H

end
end JointExpansions.AN15
