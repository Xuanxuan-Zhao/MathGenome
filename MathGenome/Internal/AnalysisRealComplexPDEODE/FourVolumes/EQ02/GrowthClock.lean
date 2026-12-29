import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import Mathlib.Tactic.Linarith

open Set Filter MeasureTheory intervalIntegral
open scoped Topology
namespace FourVolumes.EQ02
universe u

private lemma bisect_bound {s t δ C : ℝ} (F : ℝ → ℝ) (hd : 0 < δ)
    (step : ∀ a ∈ uIcc s t, ∀ b ∈ uIcc s t, |b - a| < δ →
      |F b - F a| ≤ C * |b - a|) :
    |F t - F s| ≤ C * |t - s| := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|t - s| / δ) one_lt_two
  suffices h : ∀ a ∈ uIcc s t, ∀ b ∈ uIcc s t, |b - a| < 2 ^ n * δ →
      |F b - F a| ≤ C * |b - a| from
    h s left_mem_uIcc t right_mem_uIcc ((div_lt_iff₀ hd).mp hn)
  clear hn
  induction n with
  | zero => simpa using step
  | succ n ih =>
    intro a ha b hb hab
    let m := (a + b) / 2
    have hm : m ∈ uIcc s t := by
      change s ⊓ t ≤ m ∧ m ≤ s ⊔ t
      dsimp [m]
      constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
    have h₁ : |m - a| = |b - a| / 2 := by
      rw [show m - a = (b - a) / 2 by dsimp [m]; ring, abs_div, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two)]
    have h₂ : |b - m| = |b - a| / 2 := by
      rw [show b - m = (b - a) / 2 by dsimp [m]; ring, abs_div, abs_of_pos (show (0 : ℝ) < 2 from zero_lt_two)]
    rw [pow_succ] at hab
    have l := ih a ha m hm (by rw [h₁]; linarith)
    have r := ih m hm b hb (by rw [h₂]; linarith)
    rw [h₁] at l
    rw [h₂] at r
    exact (abs_sub_le (F b) (F m) (F a)).trans (by linarith)

theorem ClassicalSolution.growthClock_le
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set (ℝ × E)} {f : ℝ → E → E} {I : Set ℝ} {x : ℝ → E}
    {g : ℝ → ℝ} {s t : ℝ}
    (h : ClassicalSolution U f I x) (hs : s ∈ I) (ht : t ∈ I)
    (hg : ContinuousOn g (Ici 0)) (hp : ∀ r ≥ 0, 0 < g r)
    (hv : ∀ r ∈ uIcc s t, ‖f r (x r)‖ ≤ g ‖x r‖) :
    |(∫ v in (0 : ℝ)..‖x t‖, 1 / g v) - (∫ v in (0 : ℝ)..‖x s‖, 1 / g v)| ≤ |t - s| := by
  let w := fun r => g ‖x r‖
  have wp : ∀ r, 0 < w r := fun r => hp _ (norm_nonneg _)
  have sub := h.1.1.uIcc_subset hs ht
  have hx := (h.2.2.1.mono sub).norm
  have hw : ContinuousOn w (uIcc s t) := hg.comp hx (fun _ _ => norm_nonneg _)
  have hi : ∀ r, IntervalIntegrable (fun v => 1 / g v) volume 0 ‖x r‖ := by
    intro r
    have hc : ContinuousOn (fun v => 1 / g v) (Ici 0) :=
      continuousOn_const.div hg (fun v hv' => (hp v hv').ne')
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (norm_nonneg _)]
    exact hc.mono Icc_subset_Ici_self
  obtain ⟨p, _, hmin⟩ := isCompact_uIcc.exists_isMinOn ⟨s, left_mem_uIcc⟩ hw
  have lim : Tendsto (fun c : ℝ => c * |t - s|) (𝓝[>] 1) (𝓝 |t - s|) := by
    have hlim : Tendsto (fun c : ℝ => c) (𝓝[>] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hlim.mul_const |t - s|
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with c hc
  change 1 < c at hc
  obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_uIcc.uniformContinuousOn_of_continuous hw)
    ((c - 1) * w p) (mul_pos (sub_pos.mpr hc) (wp p))
  apply bisect_bound (fun r => ∫ v in (0 : ℝ)..‖x r‖, 1 / g v) hd
  intro a ha b hb hab
  have sub' := uIcc_subset_uIcc ha hb
  obtain ⟨q, hq, hmax⟩ := isCompact_uIcc.exists_isMaxOn ⟨a, left_mem_uIcc⟩ (hw.mono sub')
  have dx : |‖x b‖ - ‖x a‖| ≤ w q * |b - a| := by
    apply (abs_norm_sub_norm_le _ _).trans
    have eq := (h.rebase (sub ha)).2.2.2.2.2 b (sub hb)
    rw [eq, add_sub_cancel_left]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro r hr
    exact (hv r (sub' (uIoc_subset_uIcc hr))).trans (hmax (uIoc_subset_uIcc hr))
  have bound : ∀ v ∈ uIcc ‖x a‖ ‖x b‖, ‖1 / g v‖ ≤ c / w q := by
    intro v hv'
    obtain ⟨r, hr, rfl⟩ := intermediate_value_uIcc (hx.mono sub') hv'
    have d := hu q (sub' hq) r (sub' hr) ((Real.dist_le_of_mem_uIcc hq hr).trans_lt
      (by rwa [Real.dist_eq, abs_sub_comm]))
    rw [Real.dist_eq] at d
    change ‖1 / w r‖ ≤ c / w q
    rw [Real.norm_of_nonneg (one_div_pos.mpr (wp r)).le, div_le_div_iff₀ (wp r) (wp q)]
    linarith [le_abs_self (w q - w r), mul_le_mul_of_nonneg_left
      (show w p ≤ w r from hmin (sub' hr)) (sub_nonneg.mpr hc.le)]
  rw [integral_interval_sub_left (hi b) (hi a), ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun v hv' => bound v (uIoc_subset_uIcc hv'))).trans ?_
  refine (mul_le_mul_of_nonneg_left dx (div_nonneg (zero_le_one.trans hc.le) (wp q).le)).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ (wp q).ne']

end FourVolumes.EQ02
