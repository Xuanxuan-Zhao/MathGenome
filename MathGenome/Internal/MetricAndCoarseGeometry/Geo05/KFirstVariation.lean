import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLowerAngles
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KFirstVariation

open Filter Set
open scoped Topology

namespace Geo05.FirstVariation

open FirstVariationSpec (FirstVariationConclusion)
open HingeMono (staysThrough)

universe u

variable {X : Type u} [MetricSpace X] {p : X}

private theorem point_length (b : GermRepresentative p) : b.point b.length = b.endpoint := by
  change (if h : b.length ∈ Icc 0 b.length then b.segment.val ⟨b.length, h⟩ else p) =
    b.endpoint
  rw [dite_eq_left (show b.length ∈ Icc 0 b.length from ⟨b.length_pos.le, le_rfl⟩)]
  exact b.segment.property.2.2

private theorem flatAngleDefined (a b : GermRepresentative p) {s t : ℝ}
    (hs : s ∈ Ioc 0 a.length) (ht : t ∈ Ioc 0 b.length) :
    KModels.AngleDefined 0 s t (dist (a.point s) (b.point t)) := by
  have ha := a.dist_point_base ⟨hs.1.le, hs.2⟩
  have hb := b.dist_point_base ⟨ht.1.le, ht.2⟩
  refine ⟨?_, hs.1, ht.1⟩
  change Specs.Geo0701.ModelTriangle.AdmissibleLengths 0 s t (dist (a.point s) (b.point t))
  suffices Specs.Geo0701.ModelTriangle.AdmissibleLengths 0
      (dist (a.point s) p) (dist (b.point t) p) (dist (a.point s) (b.point t)) by
    simpa only [ha, hb] using this
  refine ⟨dist_nonneg, dist_nonneg, dist_nonneg, ?_, ?_, dist_triangle_right _ _ _,
    fun h => (lt_irrefl 0 h).elim⟩
  · simpa only [dist_comm p (b.point t), add_comm] using
      dist_triangle_right (a.point s) p (b.point t)
  · simpa only [add_comm] using dist_triangle_left (b.point t) p (a.point s)

/-- First variation with the two relevant legs in one lower comparison domain. -/
theorem firstVariationOn {U : Set X} (hU : CBBOn 0 U) (a b : GermRepresentative p)
    {s : ℝ} (ha : staysThrough U a s) (hb : staysThrough U b b.length) :
    FirstVariationConclusion a b := by
  let f := fun r => hingeComparisonAngle 0 a b (r, b.length)
  let η := sSup (f '' Ioc 0 s)
  have hadm := flatAngleDefined a b ha.1 hb.1
  obtain ⟨hη, hle⟩ :=
    (HingeMono.oneLegLimits (lowerSideComparisonOn_of_cbbOn hU) a b ha hb hadm).1
  change Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 η) at hη
  have hη₀ : 0 ≤ η := ge_of_tendsto' hη (fun _ => Real.arccos_nonneg _)
  have hθ := (LowerAngles.jointLimitOn hU a b ha hb hadm).2.1
  refine ⟨η, hη, ?_, neg_le_neg (Real.cos_le_cos_of_nonneg_of_le_pi hη₀ hθ.2 hle)⟩

  let d := fun r => dist b.endpoint (a.point r)
  have hd₀ : dist b.endpoint p = b.length := dist_comm _ _
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall : Ioc 0 s ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT ha.1.1
  have ha₀ : Tendsto a.point (𝓝[>] (0 : ℝ)) (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply hr.congr'
    filter_upwards [hsmall] with r h using
      (a.dist_point_base ⟨h.1.le, h.2.trans ha.1.2⟩).symm
  have hd : Tendsto d (𝓝[>] (0 : ℝ)) (𝓝 b.length) := by
    rw [← hd₀]
    exact tendsto_const_nhds.dist ha₀
  have hcos : Tendsto (fun r => Real.cos (f r)) (𝓝[>] (0 : ℝ)) (𝓝 (Real.cos η)) :=
    Real.continuous_cos.continuousAt.tendsto.comp hη
  have hlength : 0 < b.length := b.length_pos
  have hden : b.length + b.length ≠ 0 := (add_pos hlength hlength).ne'
  have hquot : Tendsto (fun r => (r - (2 * b.length) * Real.cos (f r)) / (d r + b.length))
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 - (2 * b.length) * Real.cos η) / (b.length + b.length))) :=
    (hr.sub (tendsto_const_nhds.mul hcos)).div (hd.add tendsto_const_nhds) hden
  have hlimit : (0 - (2 * b.length) * Real.cos η) / (b.length + b.length) = -Real.cos η := by
    apply (div_eq_iff hden).2
    ring
  rw [hlimit] at hquot
  apply hquot.congr'
  filter_upwards [hsmall] with r h
  have hcosLaw := KAngles.cosComparisonAngle
    (flatAngleDefined a b ⟨h.1, h.2.trans ha.1.2⟩ hb.1)
  change Real.cos (f r) = KModels.angleCosine 0 r b.length (dist (a.point r) (b.point b.length))
    at hcosLaw
  rw [point_length b, dist_comm (a.point r) b.endpoint] at hcosLaw
  simp only [KModels.angleCosine, Specs.Geo05.KModels.angleCosineValue] at hcosLaw
  change Real.cos (f r) = (r ^ 2 + b.length ^ 2 - d r ^ 2) / (2 * r * b.length) at hcosLaw
  have hlaw := (eq_div_iff (mul_pos (mul_pos (by norm_num) h.1) hlength).ne').mp hcosLaw
  have hdpos : 0 < d r + b.length := add_pos_of_nonneg_of_pos dist_nonneg hlength
  change (r - (2 * b.length) * Real.cos (f r)) / (d r + b.length) =
    (d r - dist b.endpoint p) / r
  rw [hd₀]
  apply (div_eq_div_iff hdpos.ne' h.1.ne').2
  linear_combination -hlaw

/-- First variation under global lower curvature comparison. -/
theorem firstVariationOfCBB (hX : CBB 0 X) (a b : GermRepresentative p) :
    FirstVariationConclusion a b :=
  firstVariationOn hX a b ⟨⟨a.length_pos, le_rfl⟩, fun _ _ => mem_univ _⟩
    ⟨⟨b.length_pos, le_rfl⟩, fun _ _ => mem_univ _⟩

end Geo05.FirstVariation
