import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Inclusions
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACVector
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ACRules
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_13
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.D03_13

abbrev filippov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E] (b : E → E) := Specs.FourVolumes.EQ02.D03_13.filippovValue b

theorem bothSides (r : ℝ) (hr : 0 < r) :
    0 < volume (Metric.ball (0 : ℝ) r ∩ Iio 0) ∧
    0 < volume (Metric.ball (0 : ℝ) r ∩ Ioi 0) := by
  constructor
  · apply (Metric.isOpen_ball.inter isOpen_Iio).measure_pos volume
    exact ⟨-(r/2), by simp [Metric.mem_ball, abs_of_pos hr]; linarith⟩
  · apply (Metric.isOpen_ball.inter isOpen_Ioi).measure_pos volume
    exact ⟨r/2, by simp [Metric.mem_ball, abs_of_pos hr]; linarith⟩

private lemma survives {S N : Set ℝ} (hs : 0 < volume S) (hn : volume N = 0) :
    ∃ y ∈ S, y ∉ N := by
  by_contra! h
  exact hs.not_ge ((measure_mono (show S ⊆ N from fun y hy => h y hy)).trans_eq hn)

private lemma localValue {b : ℝ → ℝ} {x c : ℝ} (h : ∀ᶠ y in 𝓝 x, b y = c) :
    filippov b x = {c} := by
  obtain ⟨δ, hd, hs⟩ := Metric.eventually_nhds_iff.mp h
  ext v
  simp only [filippov, Specs.FourVolumes.EQ02.D03_13.filippovValue, mem_iInter]
  constructor
  · intro hv
    refine closure_minimal (convexHull_min ?_ (convex_singleton c)) isClosed_singleton
      (hv δ hd ∅ (measure_empty))
    rintro _ ⟨y, hy, rfl⟩
    exact hs hy.1
  · rintro (rfl : v = c) r hr N hn
    obtain ⟨y, hy, hN⟩ := survives (Metric.isOpen_ball.measure_pos volume
      ⟨x, Metric.mem_ball_self (lt_min hr hd)⟩) hn
    rw [Metric.mem_ball, lt_min_iff] at hy
    exact subset_closure (subset_convexHull ℝ _ ⟨y, ⟨hy.1, hN⟩, hs hy.2⟩)

theorem frictionValues (b : ℝ → ℝ) (hb : ∀ x, x ≠ 0 → b x = -Real.sign x) :
    filippov b 0 = Icc (-1) 1 ∧ ∀ x, x ≠ 0 → filippov b x = {-Real.sign x} := by
  constructor
  · ext v
    simp only [filippov, Specs.FourVolumes.EQ02.D03_13.filippovValue, mem_iInter]
    constructor
    · intro hv
      refine closure_minimal (convexHull_min ?_ (convex_Icc _ _)) isClosed_Icc
        (hv 1 one_pos {0} (measure_singleton _))
      rintro _ ⟨y, hy, rfl⟩
      have hn : y ≠ 0 := hy.2
      rw [hb y hn]
      rcases Real.sign_apply_eq_of_ne_zero y hn with e|e <;> norm_num [e]
    · intro hv r hr N hn
      obtain ⟨u, ⟨hu, hu'⟩, un⟩ := survives (bothSides r hr).1 hn
      obtain ⟨w, ⟨hw, hw'⟩, wn⟩ := survives (bothSides r hr).2 hn
      change u < 0 at hu'
      change 0 < w at hw'
      apply subset_closure
      apply (convex_convexHull ℝ _).ordConnected.out
        (subset_convexHull ℝ (b '' (Metric.ball 0 r \ N)) ⟨w, ⟨hw, wn⟩, show b w = -1 by rw [hb w hw'.ne', Real.sign_of_pos hw']⟩)
        (subset_convexHull ℝ (b '' (Metric.ball 0 r \ N)) ⟨u, ⟨hu, un⟩, show b u = 1 by rw [hb u hu'.ne, Real.sign_of_neg hu', neg_neg]⟩)
      exact hv
  · intro x hx
    apply localValue
    rcases hx.lt_or_gt with h|h
    · filter_upwards [gt_mem_nhds h] with y hy
      change y < 0 at hy
      rw [hb y hy.ne, Real.sign_of_neg hy, Real.sign_of_neg h]
    · filter_upwards [lt_mem_nhds h] with y hy
      change 0 < y at hy
      rw [hb y hy.ne', Real.sign_of_pos hy, Real.sign_of_pos h]

variable {b : ℝ → ℝ} (hb : ∀ x, x ≠ 0 → b x = -Real.sign x)
include hb

private lemma velocityBound {x v : ℝ} (hv : v ∈ filippov b x) : v ∈ Icc (-1 : ℝ) 1 := by
  by_cases hx : x = 0
  · rwa [hx, (frictionValues b hb).1] at hv
  rw [(frictionValues b hb).2 x hx, mem_singleton_iff] at hv
  rcases Real.sign_apply_eq_of_ne_zero x hx with h|h <;> norm_num [hv, h]

private lemma decreasing {x y v w : ℝ} (hv : v ∈ filippov b x) (hw : w ∈ filippov b y)
    (h : x < y) : w ≤ v := by
  by_cases hx : x < 0
  · rw [(frictionValues b hb).2 x hx.ne, Real.sign_of_neg hx, neg_neg, mem_singleton_iff] at hv
    exact (velocityBound hb hw).2.trans_eq hv.symm
  have hy := lt_of_le_of_lt (le_of_not_gt hx) h
  rw [(frictionValues b hb).2 y hy.ne', Real.sign_of_pos hy, mem_singleton_iff] at hw
  exact hw.trans_le (velocityBound hb hv).1

private lemma contraction {x y v w : ℝ} (hv : v ∈ filippov b x) (hw : w ∈ filippov b y) :
    (x - y) * (v - w) ≤ 0 := by
  rcases lt_trichotomy x y with h|h|h
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (sub_nonneg.mpr (decreasing hb hv hw h))
  · simp [h]
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h.le) (sub_nonpos.mpr (decreasing hb hw hv h))

private lemma coincide {I : Set ℝ} {x y : ℝ → ℝ} {ξ : ℝ}
    (hx : InclusionPath univ (filippov b) I x) (hx0 : BasedAt I x 0 ξ)
    (hy : InclusionPath univ (filippov b) (Ici 0) y) (hy0 : BasedAt (Ici 0) y 0 ξ) :
    EqOn x y (I ∩ Ici 0) := by
  intro t ht
  have ht0 : 0 ≤ t := ht.2
  have sx := hx.1.uIcc_subset hx0.1 ht.1
  have sy := hy.1.uIcc_subset hy0.1 ht.2
  have ac := (hx.2.2.2.1 0 t sx).sub (hy.2.2.2.1 0 t sy)
  obtain ⟨d, hd, hp⟩ := ACVector.ac_recovery (ac.mul ac)
  obtain ⟨hi, he⟩ := hp 0 left_mem_uIcc t right_mem_uIcc
  have hn : d ≤ᵐ[volume.restrict (Icc 0 t)] (fun _ => (0 : ℝ)) := by
    rw [← uIcc_of_le ht0]
    filter_upwards [hd, ae_restrict_of_ae_restrict_of_subset sx hx.2.2.2.2,
      ae_restrict_of_ae_restrict_of_subset sy hy.2.2.2.2] with s ds hs ks
    obtain ⟨v, hv, dv⟩ := hs
    obtain ⟨w, hw, dw⟩ := ks
    have de := dv.fun_sub dw
    rw [ds.unique (de.fun_mul de), mul_comm (v - w)]
    exact add_nonpos (contraction hb hv hw) (contraction hb hv hw)
  have hle := intervalIntegral.integral_mono_ae_restrict ht0 hi intervalIntegrable_const hn
  simp only [Pi.mul_apply, Pi.sub_apply, hx0.2, hy0.2, sub_self, zero_mul, zero_add] at he
  simp only [intervalIntegral.integral_zero] at hle
  exact sub_eq_zero.mp (by nlinarith [sq_nonneg (x t - y t)])

private lemma motion (ξ : ℝ) :
    InclusionPath univ (filippov b) (Ici 0) (fun t => Real.sign ξ * max (|ξ| - t) 0) := by
  refine ⟨inferInstance, nonempty_Ici, fun _ _ => mem_univ _, ?_, ?_⟩
  · intro a c _
    have hl : LipschitzWith 1 (fun t : ℝ => |ξ| - t) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro x y
      simp only [Real.dist_eq, NNReal.coe_one, one_mul]
      rw [show |ξ| - x - (|ξ| - y) = -(x - y) by ring, abs_neg]
    exact ((hl.max_const 0).lipschitzOnWith.absolutelyContinuousOnInterval).const_mul _
  · have hn : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), t ≠ |ξ| := by
      exact ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ |ξ| by simp [ae_iff])
    filter_upwards [hn, ae_restrict_mem measurableSet_Ici] with t ht ht0
    rcases ht.lt_or_gt with h|h
    · have hp := sub_pos.mpr h
      refine ⟨-Real.sign ξ, ?_, ?_⟩
      · rw [max_eq_left hp.le]
        rcases lt_trichotomy ξ 0 with hn|hz|hn
        · rw [Real.sign_of_neg hn]
          have he : -1 * (|ξ| - t) < 0 := by linarith
          rw [(frictionValues b hb).2 _ he.ne, Real.sign_of_neg he]
          exact mem_singleton _
        · simp [hz] at h
          exact (not_lt_of_ge (show 0 ≤ t from ht0) h).elim
        · rw [Real.sign_of_pos hn, one_mul, (frictionValues b hb).2 _ hp.ne', Real.sign_of_pos hp]
          exact mem_singleton _
      · have hd : HasDerivAt (fun s => Real.sign ξ * (|ξ| - s)) (-Real.sign ξ) t := by
          simpa using (((hasDerivAt_const t (|ξ|)).fun_sub (hasDerivAt_id' t)).const_mul (Real.sign ξ))
        apply hd.congr_of_eventuallyEq
        filter_upwards [gt_mem_nhds h] with s hs
        rw [max_eq_left (sub_nonneg.mpr (le_of_lt hs))]
    · refine ⟨0, ?_, ?_⟩
      · rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero, (frictionValues b hb).1]
        norm_num
      · apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds h] with s hs
        rw [max_eq_right (sub_nonpos.mpr (le_of_lt hs)), mul_zero]

omit hb in
theorem sliding (b : ℝ → ℝ) (h : ∀ x, x ≠ 0 → b x = -Real.sign x) (ξ : ℝ) :
    let p := fun t : ℝ => Real.sign ξ * max (|ξ| - t) 0
    InclusionPath univ (filippov b) (Ici 0) p ∧ BasedAt (Ici 0) p 0 ξ ∧
    ∀ (I : Set ℝ) (x : ℝ → ℝ), InclusionPath univ (filippov b) I x →
      BasedAt I x 0 ξ → EqOn x p (I ∩ Ici 0) := by
  intro p
  have h0 : BasedAt (Ici 0) p 0 ξ := by
    refine ⟨mem_Ici.mpr le_rfl, ?_⟩
    simp only [p, sub_zero, max_eq_left (abs_nonneg ξ)]
    rcases lt_trichotomy ξ 0 with hn|hz|hp
    · simp [Real.sign_of_neg hn, abs_of_neg hn]
    · simp [hz]
    · simp [Real.sign_of_pos hp, abs_of_pos hp]
  exact ⟨motion h ξ, h0, fun _ _ hx hx0 => coincide h hx hx0 (motion h ξ) h0⟩

end FourVolumes.EQ02.D03_13
