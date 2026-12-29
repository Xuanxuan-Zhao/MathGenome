import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C06_01
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Basic

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Interval
namespace A056.Transport
universe u
variable {Z : Type u} [MetricSpace Z] {f : ℝ → Z} {a b : ℝ} {g : ℝ → ℝ}

private lemma dominatedAC {φ : ℝ → ℝ} (hφ : AbsolutelyContinuousOnInterval φ a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (φ x) (φ y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at *
  intro ε he
  obtain ⟨δ, hd, H⟩ := hφ ε he
  refine ⟨δ, hd, fun E hE hl => lt_of_le_of_lt (Finset.sum_le_sum ?_) (H E hE hl)⟩
  exact fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

private lemma slopeAbs {φ : ℝ → ℝ} {x v : ℝ} (h : HasDerivAt φ v x) :
    Tendsto (fun t => |φ (x+t) - φ x| / |t|) (𝓝[≠] (0 : ℝ)) (𝓝 |v|) := by
  simpa only [smul_eq_mul, abs_mul, abs_inv, div_eq_inv_mul] using h.tendsto_slope_zero.abs

private lemma primitiveBound (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      dist (f s) (f t) ≤ ∫ r in s..t, g r) :
    ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (f x) (f y) ≤ dist (∫ r in a..x, g r) (∫ r in a..y, g r) := by
  intro x hx y hy
  wlog hxy : y ≤ x generalizing x y
  · rw [dist_comm, dist_comm (∫ r in a..x, g r)]
    exact this y hy x hx (le_of_not_ge hxy)
  rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc hy)), dist_comm]
  rw [uIcc_of_le hab] at hx hy
  exact (h y hy x hx hxy).trans (le_abs_self _)

private lemma upperSlope (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      dist (f s) (f t) ≤ ∫ r in s..t, g r) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ c, |g x| < c →
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), dist (f (x+t)) (f x) / |t| < c := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hg.ae_hasDerivAt_integral] with x hx hi c hc
  have hu : x ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hi
  have ht : Tendsto (fun t : ℝ => x+t) (𝓝[≠] 0) (𝓝 x) := by
    have h0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := x)).add h0
  filter_upwards [(slopeAbs (hx hu a left_mem_uIcc)).eventually (gt_mem_nhds hc),
    ht.eventually (Icc_mem_nhds hi.1 hi.2)] with t hlt hm
  have hle := primitiveBound hab hg h (x+t) (by rw [uIcc_of_le hab]; exact hm) x hu
  rw [Real.dist_eq] at hle
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right hle (abs_nonneg t)) hlt

private lemma scalarIncrement {φ q : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval φ a b) (hq : IntervalIntegrable q volume a b)
    (h : ∀ᵐ x ∂volume.restrict (Ioo a b), |deriv φ x| ≤ q x)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
    |φ t - φ s| ≤ ∫ r in s..t, q r := by
  have sub : uIcc s t ⊆ uIcc a b := by
    rw [uIcc_of_le hst, uIcc_of_le hab]
    exact Icc_subset_Icc hs.1 ht.2
  rw [restrict_Ioo_eq_restrict_Icc] at h
  rw [← (hf.mono sub).integral_deriv_eq_sub]
  exact (intervalIntegral.abs_integral_le_integral_abs hst).trans
    (intervalIntegral.integral_mono_ae_restrict hst
      (hf.mono sub).intervalIntegrable_deriv.abs (hq.mono_set sub)
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) h))

private lemma speedEq {x v : ℝ} (h : HasMetricSpeed f (Icc a b) x v) :
    metricSpeed f (Icc a b) x = v := by
  have e : ∃ w, HasMetricSpeed f (Icc a b) x w := ⟨v, h⟩
  rw [metricSpeed, dite_eq_left e]
  exact tendsto_nhds_unique e.choose_spec.2 h.2

private lemma curveAC (hab : a ≤ b) (gi : IntervalIntegrable g volume a b)
    (H : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      dist (f s) (f t) ≤ ∫ r in s..t, g r) :
    AbsolutelyContinuousOnInterval f a b := by
  exact dominatedAC (φ := fun x => ∫ r in a..x, g r)
    (gi.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    (primitiveBound hab gi H)

private lemma curveCont (hab : a ≤ b) (gi : IntervalIntegrable g volume a b)
    (H : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      dist (f s) (f t) ≤ ∫ r in s..t, g r) :
    ContinuousOn f (Icc a b) := by
  have h := intervalIntegral.continuousOn_primitive_interval' gi left_mem_uIcc
  refine ContinuousOn.mono ?_ Icc_subset_uIcc
  intro x hx
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    (eventually_mem_nhdsWithin.mono fun y hy => primitiveBound hab gi H y hy x hx)
    (tendsto_iff_dist_tendsto_zero.mp (h x hx))
theorem metricSpeed_minimal {p : ℝ≥0∞} (hp : 1 ≤ p) {g : ℝ → ℝ}
    (hg : IsACControl p f a b g) :
    (∀ᵐ t ∂volume.restrict (Ioo a b),
      HasMetricSpeed f (Icc a b) t (metricSpeed f (Icc a b) t)) ∧
    IsACControl p f a b (metricSpeed f (Icc a b)) ∧
    (∀ᵐ t ∂volume.restrict (Ioo a b), metricSpeed f (Icc a b) t ≤ g t) := by
  by_cases hab : a ≤ b
  swap
  · have he : Ioo a b = ∅ := Ioo_eq_empty_of_le (le_of_not_ge hab)
    refine ⟨by simp [he], ⟨by simp [he], by simp [he], ?_⟩, by simp [he]⟩
    intro s hs
    exact (hab (hs.1.trans hs.2)).elim
  have gi : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hg.1.integrable hp)
  have fc := curveCont (f := f) hab gi hg.2.2
  let K := Icc a b
  let : Nonempty K := ⟨⟨a, left_mem_Icc.mpr hab⟩⟩
  let z := denseSeq K
  have cf : Continuous (fun y : K => f y.val) := continuousOn_iff_continuous_domRestrict.mp fc
  let F := fun (i : ℕ) (x : ℝ) => dist (f x) (f (z i).val)
  have fac : ∀ i, AbsolutelyContinuousOnInterval (F i) a b := by
    intro i
    refine curveAC hab gi ?_
    intro x hx y hy hxy
    rw [Real.dist_eq]
    exact (abs_dist_sub_le (f x) (f y) (f (z i).val)).trans (hg.2.2 x hx y hy hxy)
  have fd : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ i,
      HasDerivAt (F i) (deriv (F i) x) x := by
    rw [ae_all_iff]
    intro i
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(fac i).ae_differentiableAt] with x hx hi
    exact (hx (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hi)).hasDerivAt
  have bounds : ∀ᵐ x ∂volume.restrict (Ioo a b), ∀ i, |deriv (F i) x| ≤ g x := by
    filter_upwards [fd, upperSlope (f := f) hab gi hg.2.2, hg.2.1] with x hd hu hn i
    by_contra! h
    obtain ⟨c, hc, hc'⟩ := exists_between h
    obtain ⟨t, hl, hr⟩ := (((slopeAbs (hd i)).eventually (lt_mem_nhds hc')).and
      (hu c (by rwa [abs_of_nonneg hn]))).exists
    exact (not_lt_of_ge (div_le_div_of_nonneg_right
      (abs_dist_sub_le (f (x+t)) (f x) (f (z i).val)) (abs_nonneg t))) (lt_trans hr hl)
  let q := fun x => ⨆ i, |deriv (F i) x|
  have qm : Measurable q := Measurable.iSup fun i => continuous_abs.measurable.comp (measurable_deriv (F i))
  have qb : ∀ᵐ x ∂volume.restrict (Ioo a b), (∀ i, |deriv (F i) x| ≤ q x) ∧ q x ≤ g x := by
    filter_upwards [bounds] with x hx
    exact ⟨fun i => le_ciSup (show BddAbove (range fun j => |deriv (F j) x|) from
      ⟨g x, forall_mem_range.mpr hx⟩) i, ciSup_le hx⟩
  have qn : ∀ᵐ x ∂volume.restrict (Ioo a b), 0 ≤ q x := by
    filter_upwards [qb] with x hx
    exact (abs_nonneg _).trans (hx.1 0)
  have qp : MemLp q p (volume.restrict (Ioo a b)) := hg.1.mono qm.aestronglyMeasurable (by
    filter_upwards [qn, qb, hg.2.1] with x hn hx hgx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg hgx]; exact hx.2)
  have qi : IntervalIntegrable q volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (qp.integrable hp)
  have inc : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t →
      dist (f s) (f t) ≤ ∫ r in s..t, q r := by
    intro s hs t ht hst
    have aux : ∀ y : K, |dist (f t) (f y.val) - dist (f s) (f y.val)| ≤ ∫ r in s..t, q r := by
      intro y
      refine (denseRange_denseSeq K).induction_on y ?_ ?_
      · exact isClosed_le ((continuous_const.dist cf).sub
          (continuous_const.dist cf)).abs continuous_const
      · intro i
        exact scalarIncrement hab (fac i) qi (qb.mono fun x hx => hx.1 i) hs ht hst
    simpa [abs_of_nonneg dist_nonneg] using aux ⟨t, ht⟩
  have speed : ∀ᵐ x ∂volume.restrict (Ioo a b), HasMetricSpeed f (Icc a b) x (q x) := by
    filter_upwards [fd, upperSlope (f := f) hab qi inc, qn, bounds,
      ae_restrict_mem measurableSet_Ioo] with x hd hu hn hx hi
    refine ⟨by rwa [interior_Icc], tendsto_order.2 ⟨?_, ?_⟩⟩
    · intro c hc
      obtain ⟨i, hci⟩ := (lt_ciSup_iff (show BddAbove (range fun j => |deriv (F j) x|) from
        ⟨g x, forall_mem_range.mpr hx⟩)).mp hc
      filter_upwards [(slopeAbs (hd i)).eventually (lt_mem_nhds hci)] with t ht
      exact lt_of_lt_of_le ht (div_le_div_of_nonneg_right
        (abs_dist_sub_le (f (x+t)) (f x) (f (z i).val)) (abs_nonneg t))
    · rwa [abs_of_nonneg hn] at hu
  have eq : q =ᵐ[volume.restrict (Ioo a b)] metricSpeed f (Icc a b) :=
    speed.mono fun _ hx => (speedEq hx).symm
  refine ⟨?_, ⟨qp.ae_eq eq, ?_, ?_⟩, ?_⟩
  · filter_upwards [speed, eq] with x hx he
    rwa [← he]
  · filter_upwards [qn, eq] with x hx he
    rwa [← he]
  · intro s hs t ht hst
    rw [restrict_Ioo_eq_restrict_Icc] at eq
    refine (inc s hs t ht hst).trans_eq (intervalIntegral.integral_congr_ae_restrict ?_)
    rw [uIoc_of_le hst]
    exact ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc hs.1 ht.2)) eq
  · filter_upwards [qb, eq] with x hx he
    rw [← he]
    exact hx.2

end A056.Transport
