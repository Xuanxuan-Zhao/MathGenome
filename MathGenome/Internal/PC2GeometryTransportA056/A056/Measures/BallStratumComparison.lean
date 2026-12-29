import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallStratumComparison
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.DiameterLimit
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

open MeasureTheory Metric Filter Set
open scoped ENNReal Topology
namespace A056

variable {n m : ℕ} {μ : Measure (E n)} {F : Set (E n)} {a C : ℝ≥0∞} {r₀ : ℝ}

private theorem lower [IsLocallyFiniteMeasure μ] (hr : 0 < r₀)
    (h : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < r₀ →
      a * ω m * ENNReal.ofReal r ^ m ≤ μ (ball x r)) :
    a * H m F ≤ μ F := by
  simp only [H, Measure.smul_apply, smul_eq_mul, c_natCast]
  rw [← Measure.coe_toOuterMeasure, Measure.hausdorffMeasure,
    Measure.mkMetric_toOuterMeasure, OuterMeasure.mkMetric, OuterMeasure.mkMetric',
    OuterMeasure.iSup_apply]
  simp only [OuterMeasure.iSup_apply, ENNReal.mul_iSup]
  refine iSup₂_le fun δ hδ => ?_
  obtain ⟨d, _, hd, hdδ⟩ := ENNReal.lt_iff_exists_real_btwn.mp hδ
  have hd' := ENNReal.ofReal_pos.mp hd
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨t, r, ht, htF, hr', hc, hs⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le μ
      (ENNReal.coe_ne_zero.mpr hε.ne') (fun _ => Ioo 0 (min r₀ (d / 2))) F
      (by
        intro x _ b hb
        obtain ⟨u, hu, hu'⟩ := exists_between (lt_min (lt_min hr (half_pos hd')) hb)
        exact ⟨u, ⟨hu, (lt_min_iff.mp hu').1⟩, hu, (lt_min_iff.mp hu').2⟩)
  letI := ht.to_subtype
  have hc' : F ⊆ ⋃ x : t, closedBall x.val (r x.val) := by rw [iUnion_subtype]; exact hc
  let P := OuterMeasure.mkMetric'.pre (fun s : Set (E n) => ediam s ^ (m : ℝ)) δ
  change a * (ω m / 2 ^ m * P F) ≤ _
  have hp : P F ≤ ∑' x : t, P (closedBall x.val (r x.val)) :=
    (measure_mono hc').trans (measure_iUnion_le _)
  refine (mul_le_mul_right (mul_le_mul_right hp _) _).trans (le_trans ?_ hs)
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro x
  obtain ⟨hu, hv⟩ := hr' x x.property
  have he : ediam (closedBall x.val (r x.val)) ≤ ENNReal.ofReal (2 * r x.val) := by
    apply ediam_le_of_forall_dist_le
    intro y hy z hz
    rw [two_mul]
    exact (dist_triangle_right y z x.val).trans
      (add_le_add (mem_closedBall.mp hy) (mem_closedBall.mp hz))
  have hdia := he.trans ((ENNReal.ofReal_le_ofReal
    (show 2 * r x.val ≤ d by linarith [(lt_min_iff.mp hv).2])).trans hdδ.le)
  refine le_trans ?_ ((h x (htF x.property) _ hu (lt_min_iff.mp hv).1).trans
    (measure_mono ball_subset_closedBall))
  have hb : P (closedBall x.val (r x.val)) ≤ ENNReal.ofReal (2 * r x.val) ^ m := by
    refine (OuterMeasure.mkMetric'.pre_le hdia).trans ?_
    simp only [ENNReal.rpow_natCast]
    exact pow_le_pow_left' he _
  refine (mul_le_mul_right (mul_le_mul_right hb _) _).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, mul_pow,
    ← mul_assoc (ω m / _), ENNReal.div_mul_cancel (by positivity)
      (ENNReal.pow_ne_top (by simp)), mul_assoc]

private theorem upper (hF : MeasurableSet F) (hC : 0 < C) (hfin : C < ∞) (hr : 0 < r₀)
    (h : ∀ x ∈ F, ∀ r : ℝ, 0 < r → r < r₀ →
      μ (ball x r) ≤ C * ω m * ENNReal.ofReal r ^ m) :
    μ F ≤ 2 ^ m * C * H m F := by
  have hp := mul_ne_zero hC.ne' (ω_pos m).ne'
  have ht := ENNReal.mul_ne_top hfin.ne (ω_lt_top m).ne
  simp only [H, Measure.smul_apply, smul_eq_mul, c_natCast]
  rw [mul_comm (2 ^ m) C, mul_assoc C, ← mul_assoc (2 ^ m),
    ENNReal.mul_div_cancel (by positivity) (ENNReal.pow_ne_top (by simp)), ← mul_assoc,
    ← ENNReal.inv_mul_le_iff hp ht]
  have hh : (C * ω m)⁻¹ • μ.restrict F ≤ μH[(m : ℝ)] := by
    apply Measure.le_hausdorffMeasure _ _ (ENNReal.ofReal (r₀ / 2))
      (ENNReal.ofReal_pos.mpr (half_pos hr))
    intro s hs
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' hF,
      ENNReal.inv_mul_le_iff hp ht, ENNReal.rpow_natCast]
    rcases (s ∩ F).eq_empty_or_nonempty with he | ⟨x, hx, hxF⟩
    · simp [he]
    have hd := hs.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr))
    have hd' := ENNReal.toReal_lt_of_lt_ofReal hd
    have he := ENNReal.ofReal_toReal (hd.trans_le le_top).ne
    have hl : Tendsto (fun r : ℝ => C * ω m * ENNReal.ofReal (r ^ m))
        (𝓝[>] (ediam s).toReal) (𝓝 (C * ω m * ediam s ^ m)) := by
      have hi : Tendsto (fun r : ℝ => r) (𝓝[>] (ediam s).toReal) (𝓝 (ediam s).toReal) := nhdsWithin_le_nhds
      have hl' := ENNReal.tendsto_ofReal (hi.pow m)
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, he] at hl'
      exact ENNReal.Tendsto.mul tendsto_const_nhds (.inl hp) hl' (.inr ht)
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd')]
      with r (hrd : (ediam s).toReal < r) (hrr : r < r₀)
    have hrp := ENNReal.toReal_nonneg.trans_lt hrd
    rw [ENNReal.ofReal_pow hrp.le]
    refine (measure_mono ?_).trans (h x hxF r hrp hrr)
    intro y hy
    apply mem_ball.mpr
    exact (dist_le_diam_of_mem' (hd.trans_le le_top).ne hy.1 hx).trans_lt hrd
  simpa only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_self] using hh F

theorem ballStratumComparison {n m : ℕ} (_hm : 1 ≤ m) (_hmn : m ≤ n)
    (μ : Measure (E n)) [IsLocallyFiniteMeasure μ] {A F : Set (E n)}
    (_hb : Bornology.IsBounded A) (_hA : MeasurableSet A) (hF : MeasurableSet F) (hs : F ⊆ A)
    {a C : ℝ≥0∞} {r₀ : ℝ} (ha : 0 < a) (hac : a ≤ C) (hC : C < ∞) (hr : 0 < r₀)
    (h : ∀ x ∈ A, ∀ r : ℝ, 0 < r → r < r₀ →
      a * ω m * ENNReal.ofReal r ^ m ≤ μ (ball x r) ∧
      μ (ball x r) ≤ C * ω m * ENNReal.ofReal r ^ m) :
    a * H m F ≤ μ F ∧ μ F ≤ 2 ^ m * C * H m F :=
  ⟨lower hr (fun x hx r u v => (h x (hs hx) r u v).1),
   upper hF (ha.trans_le hac) hC hr (fun x hx r u v => (h x (hs hx) r u v).2)⟩

end A056
