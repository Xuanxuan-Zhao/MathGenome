import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_01
import Mathlib.Topology.Connected.Clopen

open Set Filter intervalIntegral
open scoped Topology Interval
namespace FourVolumes.EQ02
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set (ℝ × E)} {f : ℝ → E → E} {I J : Set ℝ} {x y : ℝ → E} {s : ℝ}

private theorem short_eq (hx : ClassicalSolution U f I x) (hy : ClassicalSolution U f J y)
    (hs : s ∈ I ∩ J) (e : x s = y s) {t L : ℝ} (ht : t ∈ I ∩ J) (hL : 0 ≤ L)
    (bound : ∀ r ∈ [[s,t]], ‖f r (x r) - f r (y r)‖ ≤ L * ‖x r - y r‖ ∧
      L * |r - s| < 1) : x t = y t := by
  have si := hx.1.1.uIcc_subset hs.1 ht.1
  have sj := hy.1.1.uIcc_subset hs.2 ht.2
  have hc : ContinuousOn (fun r => ‖x r - y r‖) [[s,t]] :=
    ((hx.2.2.1.mono si).sub (hy.2.2.1.mono sj)).norm
  obtain ⟨p, hp, hm⟩ := isCompact_uIcc.exists_isMaxOn ⟨s, left_mem_uIcc⟩ hc
  obtain ⟨_, _, _, _, ix, ex⟩ := hx.rebase hs.1
  obtain ⟨_, _, _, _, iy, ey⟩ := hy.rebase hs.2
  have diff : x p - y p = ∫ r in s..p, f r (x r) - f r (y r) := by
    rw [integral_sub (ix s hs.1 p (si hp)) (iy s hs.2 p (sj hp)),
      ex p (si hp), ey p (sj hp), e, add_sub_add_left_eq_sub]
  have est : ‖x p - y p‖ ≤ L * ‖x p - y p‖ * |p - s| := by
    conv => lhs; rw [diff]
    apply norm_integral_le_of_norm_le_const
    intro r hr
    have hr' := uIcc_subset_uIcc_left hp (uIoc_subset_uIcc hr)
    exact (bound r hr').1.trans (mul_le_mul_of_nonneg_left (hm hr') hL)
  rw [mul_right_comm] at est
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  refine (show ‖x t - y t‖ ≤ ‖x p - y p‖ from hm right_mem_uIcc).trans ?_
  exact le_of_not_gt fun h => (not_lt_of_ge est) (mul_lt_of_lt_one_left h (bound p hp).2)

theorem LocalStateLipschitzOnTime.twoSidedLocalUniqueness
    (_ho : IsOpen U) (_hc : ContinuousOn (Function.uncurry f) U)
    (hl : LocalStateLipschitzOnTime univ U f) : TwoSidedLocalUniqueness U f := by
  intro I x J y hx hy s hs e
  obtain ⟨_, A, ha, B, hb, D, hd, _, _, L, hL, lip⟩ :=
    hl ((s, x s), ()) (hx.2.1 s hs.1)
  change A ∈ 𝓝[univ] s at ha
  rw [nhdsWithin_univ] at ha
  change B ∈ 𝓝 (x s) at hb
  have small : ∀ᶠ r in 𝓝 s, L * |r - s| < 1 :=
    (show ContinuousAt (fun r => L * |r - s|) s by fun_prop).eventually
      (gt_mem_nhds (by simp))
  have good : ∀ᶠ r in 𝓝[I ∩ J] s, ‖f r (x r) - f r (y r)‖ ≤ L * ‖x r - y r‖ ∧
      L * |r - s| < 1 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds ha, small.filter_mono nhdsWithin_le_nhds,
      ((hx.2.2.1 s hs.1).mono inter_subset_left).preimage_mem_nhdsWithin hb,
      ((hy.2.2.1 s hs.2).mono inter_subset_right).preimage_mem_nhdsWithin (e ▸ hb)]
      with r hr hq hxr hyr
    exact ⟨lip r hr _ hxr _ hyr () (mem_of_mem_nhds hd), hq⟩
  obtain ⟨δ, hδ, sub⟩ := Metric.mem_nhdsWithin_iff.mp good
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds s hδ),
    self_mem_nhdsWithin] with t ht h
  apply short_eq hx hy hs e h hL
  intro r hr
  apply sub
  refine ⟨?_, (hx.1.1.inter hy.1.1).uIcc_subset hs h hr⟩
  rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
  exact lt_of_le_of_lt (abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc_left hr)) ht

theorem TwoSidedLocalUniqueness.eqOn_overlap (hu : TwoSidedLocalUniqueness U f)
    (hx : ClassicalSolution U f I x) (hy : ClassicalSolution U f J y)
    (hs : s ∈ I ∩ J) (e : x s = y s) : EqOn x y (I ∩ J) := by
  let K := I ∩ J
  let S : Set K := {r | x r = y r}
  letI : PreconnectedSpace K :=
    isPreconnected_iff_preconnectedSpace.mp (hx.1.1.inter hy.1.1).isPreconnected
  have cl : IsClopen S := by
    refine ⟨isClosed_eq (continuousOn_iff_continuous_restrict.mp
      (hx.2.2.1.mono (show K ⊆ I from inter_subset_left)))
      (continuousOn_iff_continuous_restrict.mp (hy.2.2.1.mono inter_subset_right)), ?_⟩
    apply isOpen_iff_mem_nhds.mpr
    intro r hr
    have h : Tendsto (Subtype.val : K → ℝ) (𝓝 r) (𝓝[K] r.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun a => a.property⟩
    exact h.eventually (hu I x J y hx hy r r.property hr)
  intro t ht
  exact (show (⟨t, ht⟩ : K) ∈ S by rw [cl.eq_univ ⟨⟨s, hs⟩, e⟩]; trivial)

theorem LocalStateLipschitzOnTime.eqOn_overlap (ho : IsOpen U)
    (hc : ContinuousOn (Function.uncurry f) U) (hl : LocalStateLipschitzOnTime univ U f)
    (hx : ClassicalSolution U f I x) (hy : ClassicalSolution U f J y)
    (hs : s ∈ I ∩ J) (e : x s = y s) : EqOn x y (I ∩ J) :=
  (hl.twoSidedLocalUniqueness ho hc).eqOn_overlap hx hy hs e

end FourVolumes.EQ02
