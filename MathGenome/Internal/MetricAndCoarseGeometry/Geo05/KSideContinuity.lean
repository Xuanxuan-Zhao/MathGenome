import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSideContinuity
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace Geo05.KSideContinuity

open Geo05.KModels Geo05.KAngles

open private oppositeLength_zero oppositeLength_pos oppositeLength_neg flatArgument
  sphericalArgument hyperbolicArgument scaled_lt_pi hyperbolicArgument_one_le
  from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KAngles

private theorem oppositeLength_comm (k a b θ : ℝ) :
    oppositeLength k a b θ = oppositeLength k b a θ := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [oppositeLength_neg hk, hyperbolicArgument, mul_comm]
  · rw [oppositeLength_zero, oppositeLength_zero]
    congr 1
    unfold flatArgument
    ring
  · simp [oppositeLength_pos hk, sphericalArgument, mul_comm]

private theorem oppositeLength_zero_left {k b : ℝ}
    (hb : 0 ≤ b) (hbD : ENNReal.ofReal b < D k) (θ : ℝ) :
    oppositeLength k 0 b θ = b := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hr := Real.sqrt_pos.2 (neg_pos.mpr hk)
    simp only [oppositeLength_neg hk, hyperbolicArgument, mul_zero, Real.cosh_zero,
      Real.sinh_zero, one_mul, zero_mul, sub_zero,
      Real.arcosh_cosh (mul_nonneg hr.le hb), mul_div_cancel_left₀ _ hr.ne']
  · simp [oppositeLength_zero, flatArgument, Real.sqrt_sq hb]
  · have hr := Real.sqrt_pos.2 hk
    simp only [oppositeLength_pos hk, sphericalArgument, mul_zero, Real.cos_zero,
      Real.sin_zero, one_mul, zero_mul, add_zero,
      Real.arccos_cos (mul_nonneg hr.le hb) (scaled_lt_pi hk hbD).le,
      mul_div_cancel_left₀ _ hr.ne']

private theorem oppositeLength_bounds {k a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haD : ENNReal.ofReal a < D k) (hbD : ENNReal.ofReal b < D k) (hθ : θ ∈ Icc 0 Real.pi) :
    |a - b| ≤ oppositeLength k a b θ ∧ oppositeLength k a b θ ≤ a + b := by
  rcases ha.eq_or_lt with rfl | ha
  · simp [oppositeLength_zero_left hb hbD, abs_of_nonneg hb]
  rcases hb.eq_or_lt with rfl | hb
  · rw [oppositeLength_comm, oppositeLength_zero_left ha.le haD]
    simp [abs_of_nonneg ha.le]
  have hmem : oppositeLength k a b θ ∈ oppositeLength k a b '' Icc 0 Real.pi :=
    ⟨θ, hθ, rfl⟩
  rw [oppositeLengthRange ha hb haD hbD] at hmem
  refine ⟨hmem.1, hmem.2.trans ?_⟩
  split_ifs with hk
  · exact min_le_left _ _
  · exact le_rfl

private theorem sidePointDistance_eq_oppositeLength {k a b c : ℝ}
    (h : AngleDefined k a b c) (u v : ℝ) :
    sidePointDistance k a b c u v =
      oppositeLength k (u * a) (v * b) (comparisonAngle k a b c) := by
  by_cases hk : k = 0
  · subst k
    exact flatSidePointDistance h u v
  · simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, h.2.1.ne', h.2.2.ne', hk]

/-- Collapsing either radius changes the distance to the surviving point
by at most the collapsing radius. -/
theorem sidePointDistanceRadiusBounds {k a b c u v : ℝ}
    (h : AdmissibleLengths k a b c) (hu : u ∈ Icc 0 1) (hv : v ∈ Icc 0 1) :
    |sidePointDistance k a b c u v - v * b| ≤ u * a ∧
      |sidePointDistance k a b c u v - u * a| ≤ v * b := by
  have hua := mul_nonneg hu.1 h.1
  have hvb := mul_nonneg hv.1 h.2.1
  have bounds : |u * a - v * b| ≤ sidePointDistance k a b c u v ∧
      sidePointDistance k a b c u v ≤ u * a + v * b := by
    rcases h.1.eq_or_lt with ha | ha
    · simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, ← ha,
        abs_of_nonneg hvb]
    rcases h.2.1.eq_or_lt with hb | hb
    · simp [sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, ha.ne', ← hb,
        abs_of_nonneg hua]
    have hangle : AngleDefined k a b c := ⟨h, ha, hb⟩
    obtain ⟨haD, hbD, _⟩ := sidesLtD h
    have huaD := (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left h.1 hu.2)).trans_lt haD
    have hvbD := (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left h.2.1 hv.2)).trans_lt hbD
    rw [sidePointDistance_eq_oppositeLength hangle]
    exact oppositeLength_bounds hua hvb huaD hvbD (comparisonAngleMem hangle)
  have hab := abs_le.mp bounds.1
  exact ⟨abs_le.mpr ⟨by linarith [hab.1], by linarith [bounds.2]⟩,
    abs_le.mpr ⟨by linarith [hab.2], by linarith [bounds.2]⟩⟩

private theorem continuousOnOppositeLength (k : ℝ) :
    ContinuousOn (fun x : ℝ × ℝ × ℝ => oppositeLength k x.1 x.2.1 x.2.2)
      {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1} := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp only [oppositeLength_neg hk]
    apply ContinuousOn.div_const
    refine Real.continuousOn_arcosh.comp (Continuous.continuousOn ?_) ?_
    · unfold hyperbolicArgument
      fun_prop
    · intro x hx
      have sinh_nonneg (a : ℝ) (ha : 0 ≤ a) : 0 ≤ Real.sinh (Real.sqrt (-k) * a) :=
        Real.sinh_nonneg_iff.mpr (mul_nonneg (Real.sqrt_nonneg _) ha)
      exact hyperbolicArgument_one_le (mul_nonneg (sinh_nonneg _ hx.1) (sinh_nonneg _ hx.2)) _
  · simp only [oppositeLength_zero]
    apply Continuous.continuousOn
    unfold flatArgument
    fun_prop
  · simp only [oppositeLength_pos hk]
    apply Continuous.continuousOn
    unfold sphericalArgument
    fun_prop

private theorem continuousWithinAt_of_radius_bound {X : Type*} [TopologicalSpace X]
    {s : Set X} {x : X} {f radius error : X → ℝ}
    (hr : ContinuousWithinAt radius s x) (he : ContinuousWithinAt error s x)
    (hz : error x = 0) (hfx : f x = radius x)
    (hb : ∀ y ∈ s, |f y - radius y| ≤ error y) :
    ContinuousWithinAt f s x := by
  have hl := (hr.sub he).tendsto
  have hu := (hr.add he).tendsto
  change Tendsto (fun y => radius y - error y) (𝓝[s] x) (𝓝 (radius x - error x)) at hl
  change Tendsto (fun y => radius y + error y) (𝓝[s] x) (𝓝 (radius x + error x)) at hu
  rw [hz, sub_zero] at hl
  rw [hz, add_zero] at hu
  rw [ContinuousWithinAt, hfx]
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    have h := (abs_le.mp (hb y hy)).1
    linarith
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    have h := (abs_le.mp (hb y hy)).2
    linarith

/-- Joint side-point continuity includes zero-length and collinear sides. -/
theorem continuousOnSidePointDistance (k : ℝ) :
    ContinuousOn
      (fun x : ℝ × ℝ × ℝ × ℝ × ℝ =>
        sidePointDistance k x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      {x | AdmissibleLengths k x.1 x.2.1 x.2.2.1 ∧
        x.2.2.2.1 ∈ Icc 0 1 ∧ x.2.2.2.2 ∈ Icc 0 1} := by
  let s : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
    {x | AdmissibleLengths k x.1 x.2.1 x.2.2.1 ∧
      x.2.2.2.1 ∈ Icc 0 1 ∧ x.2.2.2.2 ∈ Icc 0 1}
  let f (x : ℝ × ℝ × ℝ × ℝ × ℝ) :=
    sidePointDistance k x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  change ContinuousOn f s
  intro x hx
  have hb (y : ℝ × ℝ × ℝ × ℝ × ℝ) (hy : y ∈ s) :=
    sidePointDistanceRadiusBounds hy.1 hy.2.1 hy.2.2
  by_cases ha0 : x.1 = 0
  · apply continuousWithinAt_of_radius_bound
        (radius := fun y => y.2.2.2.2 * y.2.1) (error := fun y => y.2.2.2.1 * y.1)
    · fun_prop
    · fun_prop
    · simp [ha0]
    · simp [f, sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, ha0]
    · exact fun y hy => (hb y hy).1
  by_cases hb0 : x.2.1 = 0
  · apply continuousWithinAt_of_radius_bound
        (radius := fun y => y.2.2.2.1 * y.1) (error := fun y => y.2.2.2.2 * y.2.1)
    · fun_prop
    · fun_prop
    · simp [hb0]
    · simp [f, sidePointDistance, Specs.Geo05.KModels.sidePointDistanceValue, ha0, hb0]
    · exact fun y hy => (hb y hy).2
  let t : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := {y | 0 < y.1 ∧ 0 < y.2.1}
  have ht : IsOpen t := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd.fst)
  have hxt : x ∈ t := ⟨lt_of_le_of_ne hx.1.1 (Ne.symm ha0),
    lt_of_le_of_ne hx.1.2.1 (Ne.symm hb0)⟩
  have hxs : x ∈ s ∩ t := ⟨hx, hxt⟩
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ (inter_mem_nhdsWithin s (ht.mem_nhds hxt))
  suffices ContinuousOn f (s ∩ t) from this x hxs
  let lengths (y : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (y.1, y.2.1, y.2.2.1)
  have angleContinuous : ContinuousOn
      (fun y => comparisonAngle k y.1 y.2.1 y.2.2.1) (s ∩ t) := by
    refine (continuousOnComparisonAngle k).comp' (f := lengths) ?_ ?_
    · unfold lengths
      fun_prop
    · intro y hy
      exact ⟨hy.1.1, hy.2.1, hy.2.2⟩
  let hingeData (y : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
    (y.2.2.2.1 * y.1, y.2.2.2.2 * y.2.1, comparisonAngle k y.1 y.2.1 y.2.2.1)
  refine ((continuousOnOppositeLength k).comp' (f := hingeData) ?_ ?_).congr ?_
  · unfold hingeData
    exact (by fun_prop : ContinuousOn (fun y : ℝ × ℝ × ℝ × ℝ × ℝ => y.2.2.2.1 * y.1)
      (s ∩ t)).prodMk ((by fun_prop : ContinuousOn
        (fun y : ℝ × ℝ × ℝ × ℝ × ℝ => y.2.2.2.2 * y.2.1) (s ∩ t)).prodMk
        angleContinuous)
  · intro y hy
    exact ⟨mul_nonneg hy.1.2.1.1 hy.2.1.le, mul_nonneg hy.1.2.2.1 hy.2.2.le⟩
  · intro y hy
    exact sidePointDistance_eq_oppositeLength ⟨hy.1.1, hy.2.1, hy.2.2⟩ _ _

theorem continuousSameSideDistance :
    Continuous (fun x : ℝ × ℝ × ℝ => sameSideDistance x.1 x.2.1 x.2.2) := by
  unfold sameSideDistance Specs.Geo05.KModels.sameSideDistanceValue
  fun_prop

end Geo05.KSideContinuity
