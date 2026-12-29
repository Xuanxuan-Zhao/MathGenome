import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.BelowDistance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology
namespace FourVolumes.EQ02

theorem initialSlopeTest : InitialSlopeTypes.initialSlopeTest := by
  intro ψ hp hn hz hu E _ _ _ U f I J x y s b σ _ hσ _ hx hy hm he hf t ht
  rcases ht.1.eq_or_lt with rfl | h
  · simpa using he
  by_contra ne
  have pos := norm_sub_pos_iff.mpr ne
  have sub : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc_right ht.2
  obtain ⟨ρ, hc, h0, hd, hend, hb, hρ⟩ :=
    (belowDistance h hσ hx hy (s := s) (hm.mono_left sub) he hp hn hz
      (fun r hr => hf r ⟨hr.1, hr.2.trans ht.2⟩) pos).2
  have eq := hu t h ρ hc (fun r hr => (hb r hr).1) h0 hd hρ t (right_mem_Icc.mpr h.le)
  exact (half_pos pos).ne (eq.symm.trans hend)

theorem nagumoScalar : InitialSlopeTypes.nagumoScalar := by
  intro b hb ρ _ _ h0 hd hρ t ht
  rcases ht.1.eq_or_lt with rfl | h
  · exact h0
  let q (r : ℝ) := ρ r / r
  have dq (r : ℝ) (hr : r ∈ Ioc 0 b) : HasDerivWithinAt q 0 (Ioc 0 b) r := by
    have d := ((hρ r hr).mono Ioc_subset_Icc_self).fun_div
      (hasDerivAt_id' r).hasDerivWithinAt hr.1.ne'
    simpa only [div_mul_cancel₀ _ hr.1.ne', mul_one, sub_self, zero_div, q] using d
  have lim : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have l := (hasDerivWithinAt_iff_tendsto_slope' (show (0 : ℝ) ∉ Ioi 0 by simp)).mp
      (hd.mono Ioi_subset_Ici_self)
    apply l.congr'
    exact Eventually.of_forall fun r => by simp only [slope_def_field, h0, sub_zero, q]
  have ev : q =ᶠ[𝓝[>] 0] fun _ => q t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)]
      with r hr hbr
    have le := (convex_Ioc (0 : ℝ) b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun _ => (0 : ℝ)) (C := 0) dq (by simp) (show t ∈ Ioc 0 b from ⟨h,ht.2⟩)
      (show r ∈ Ioc 0 b from ⟨hr,le_of_lt hbr⟩)
    simpa [sub_eq_zero] using le
  have e : ρ t / t = 0 := tendsto_nhds_unique tendsto_const_nhds (lim.congr' ev)
  exact (div_eq_zero_iff.mp e).resolve_right h.ne'

theorem nagumoInitialSlopeUniqueness : InitialSlopeTypes.nagumo := by
  refine initialSlopeTest (fun t r => r / t) ?_ (fun t ht r hr => div_nonneg hr ht.le)
    (fun t _ => zero_div t) nagumoScalar
  exact continuousOn_snd.div continuousOn_fst (fun p hp => ne_of_gt hp.1)

end FourVolumes.EQ02
