import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_06
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Topology
namespace FourVolumeAnalysis.AN17

-- Normalize by a when b is small. Otherwise both powers are controlled by |b|^q.
private lemma powerBound {q ε : ℝ} (hq : 0 < q) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      abs (|a| ^ q - |a-b| ^ q - |b| ^ q) ≤ ε * |a| ^ q + C * |b| ^ q := by
  let F := fun t : ℝ => abs (1 - |1-t| ^ q - |t| ^ q)
  have hc : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := positivity)
  obtain ⟨d, hd, hδ⟩ := Metric.continuousAt_iff.mp hc ε he
  let K := 1 / d
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K ^ q + (K+1) ^ q + 1, by positivity, fun a b => ?_⟩
  by_cases h : |b| < d * |a|
  · have ha : a ≠ 0 := by
      intro e
      simp [e] at h
      exact (abs_nonneg b).not_gt h
    have ht := hδ (x := b/a) (by
      rw [Real.dist_eq, sub_zero, abs_div]
      exact (div_lt_iff₀ (abs_pos.mpr ha)).mpr h)
    have hf : F (b/a) ≤ ε := by
      have hz : F 0 = 0 := by simp [F, Real.zero_rpow hq.ne']
      rw [Real.dist_eq, hz, sub_zero] at ht
      exact (le_abs_self _).trans ht.le
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    calc
      _ = F (b/a) * |a| ^ q := by
        unfold F
        conv_rhs => rhs; rw [← abs_of_nonneg (Real.rpow_nonneg (abs_nonneg a) q)]
        rw [← abs_mul, sub_mul, sub_mul, one_mul,
            ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
            ← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, ← abs_mul,
            sub_mul, one_mul, div_mul_cancel₀ b ha]
      _ ≤ _ := mul_le_mul_of_nonneg_right hf (by positivity)
  · have ha : |a| ≤ K * |b| := by
      rw [show K = 1 / d from rfl, one_div, inv_mul_eq_div]
      exact (le_div_iff₀ hd).mpr (by rw [mul_comm]; exact le_of_not_gt h)
    have hab : |a-b| ≤ (K+1) * |b| := by linarith [abs_sub a b]
    have h₁ := Real.rpow_le_rpow (abs_nonneg _) ha hq.le
    have h₂ := Real.rpow_le_rpow (abs_nonneg _) hab hq.le
    rw [Real.mul_rpow hk.le (abs_nonneg _)] at h₁
    rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at h₂
    rw [abs_sub_le_iff]
    have h₃ : 0 ≤ ε * |a| ^ q := by positivity
    have h₄ : 0 ≤ |a| ^ q := by positivity
    have h₅ : 0 ≤ |a-b| ^ q := by positivity
    have h₆ : 0 ≤ |b| ^ q := by positivity
    constructor <;> linarith

theorem brezisLieb : Specs.FourVolumeAnalysis.AN17.brezisLieb := by
  intro X _ μ q hq f z ht hf hb
  obtain ⟨B, hb⟩ := hb
  have hq0 : 0 < q := by linarith
  have hp : ENNReal.ofReal q ≠ 0 := by positivity
  have hm := fun n => (hf n).aestronglyMeasurable
  have hz := aestronglyMeasurable_of_tendsto_ae atTop hm ht
  have hzq : MemLp z (ENNReal.ofReal q) μ := by
    refine lt_of_le_of_lt (Lp.eLpNorm_lim_le_liminf_eLpNorm hm z hz ht) ?_
    exact lt_of_le_of_lt (liminf_le_of_frequently_le (Eventually.frequently
      (Eventually.of_forall hb))) ENNReal.ofReal_lt_top
  have hi : ∀ u : X → ℝ, MemLp u (ENNReal.ofReal q) μ →
      Integrable (fun x => |u x| ^ q) μ := by
    intro u hu
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hq0.le] using
      hu.integrable_norm_rpow hp ENNReal.ofReal_ne_top
  let P := fun n x => |f n x| ^ q
  have hP : ∀ n, Integrable (P n) μ := fun n => hi _ (hf n)
  let M := (ENNReal.ofReal B ^ q).toReal
  have hM : ∀ n, (∫ x, P n x ∂μ) ≤ M := by
    intro n
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (fun x => Real.rpow_nonneg (abs_nonneg (f n x)) q)) (hP n).aestronglyMeasurable]
    apply ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hq0.le ENNReal.ofReal_ne_top)
    have h := hb n
    rw [eLpNorm_eq_eLpNorm' hp ENNReal.ofReal_ne_top (hm n), ENNReal.toReal_ofReal hq0.le] at h
    simp_rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, ← Real.norm_eq_abs,
      ofReal_norm, lintegral_rpow_enorm_eq_rpow_eLpNorm' hq0]
    exact ENNReal.rpow_le_rpow h hq0.le
  intro g
  have hg : ∀ n, Integrable (g n) μ := fun n =>
    (((hP n).sub (hi _ ((hf n).sub hzq))).sub (hi _ hzq)).abs
  refine ⟨hg, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  let t := ε / 2 / (M + 1)
  have ht0 : 0 < t := by unfold t; positivity
  have hsmall : t * M < ε / 2 := by
    calc
      _ < t * (M + 1) := by linarith
      _ = _ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C, hC, hest⟩ := powerBound hq0 ht0
  let G := fun n x => max (g n x - t * P n x) 0
  have hG : ∀ n, Integrable (G n) μ := fun n =>
    ((hg n).sub ((hP n).const_mul t)).pos_part
  have hdom : ∀ n, ∀ᵐ x ∂μ, ‖G n x‖ ≤ C * |z x| ^ q := by
    intro n
    apply Eventually.of_forall
    intro x
    unfold G
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (sub_le_iff_le_add'.mpr (hest (f n x) (z x))) (by positivity)
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => G n x) atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [ht] with x hx
    have ha := hx.abs.rpow_const (Or.inr hq0.le)
    have hb' := (hx.sub (tendsto_const_nhds (x := z x))).abs.rpow_const (Or.inr hq0.le)
    have herr : Tendsto (fun n => g n x) atTop (𝓝 0) := by
      simpa only [g, sub_self, abs_zero, Real.zero_rpow hq0.ne', sub_zero] using
        ((ha.sub hb').sub (tendsto_const_nhds (x := |z x| ^ q))).abs
    have hn : 0 - t * |z x| ^ q ≤ 0 := sub_nonpos.mpr (by positivity)
    simpa only [G, P, max_eq_right hn] using
      (herr.sub (ha.const_mul t)).max (tendsto_const_nhds (x := (0 : ℝ)))
  have hc := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun x => C * |z x| ^ q) (fun n => (hG n).aestronglyMeasurable)
    ((hi _ hzq).const_mul C) hdom hlim
  rw [integral_zero] at hc
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos he))] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  calc
    _ ≤ ∫ x, G n x + t * P n x ∂μ := by
      refine integral_mono (hg n) ((hG n).add ((hP n).const_mul t)) (fun x => ?_)
      exact sub_le_iff_le_add.mp (le_max_left _ _)
    _ = (∫ x, G n x ∂μ) + t * ∫ x, P n x ∂μ := by
      rw [integral_add (hG n) ((hP n).const_mul t), integral_const_mul]
    _ < ε := by
      change (∫ x, G n x ∂μ) < ε / 2 at hn
      linarith [mul_le_mul_of_nonneg_left (hM n) ht0.le]

end FourVolumeAnalysis.AN17
