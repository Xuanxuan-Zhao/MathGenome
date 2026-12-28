import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RegularConvex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

open Filter Topology
open scoped RealInnerProductSpace
namespace FourVolumeAnalysis.AN17

variable {n : ℕ}
variable {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ} {x p : EuclideanSpace ℝ (Fin n)}
variable {U : Set (EuclideanSpace ℝ (Fin n))} {hU : IsOpen U}

private lemma convex_to_regular (hx : x ∈ U)
    (hp : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p ∈ subdifferential f x) :
    p ∈ regularSubdiff U hU (toEReal ∘ f) x := by
  change ∃ r : ℝ, f x = ↑r ∧ ∀ z, (↑(r + ⟪p,z-x⟫) : WithTop ℝ) ≤ f z at hp
  obtain ⟨r, hr, hs⟩ := hp
  have he : (toEReal ∘ f) x = (r : EReal) := by rw [Function.comp_apply, hr]; rfl
  refine ⟨hx, ?_, ?_, ?_⟩
  · rw [he]; exact EReal.coe_ne_bot r
  · rw [he]; exact EReal.coe_ne_top r
  refine le_liminf_of_le (h := ?_)
  refine Eventually.of_forall fun h => EReal.div_nonneg ?_ (EReal.coe_nonneg.mpr (norm_nonneg h))
  specialize hs (x + h)
  rw [add_sub_cancel_left] at hs
  rw [he, Function.comp_apply]
  cases hv : f (x + h) with
  | top =>
    change 0 ≤ (⊤ : EReal) - ↑r - ↑⟪p,h⟫
    rw [EReal.top_sub_coe, EReal.top_sub_coe]
    exact le_top
  | coe v =>
    rw [hv, WithTop.coe_le_coe] at hs
    change 0 ≤ (v : EReal) - ↑r - ↑⟪p,h⟫
    rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_nonneg]
    linarith

private lemma regular_to_convex (hc : IsConvex f)
    (hp : p ∈ regularSubdiff U hU (toEReal ∘ f) x) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p ∈ subdifferential f x := by
  obtain ⟨hx, _, hfin, hlim⟩ := hp
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (show f x ≠ ⊤ from
    fun h => hfin (by rw [Function.comp_apply, h]; rfl))
  change ∃ r : ℝ, f x = ↑r ∧ ∀ z, (↑(r + ⟪p,z-x⟫) : WithTop ℝ) ≤ f z
  refine ⟨r, hr.symm, fun z => ?_⟩
  by_cases hz : z = x
  · simp [hz, ← hr]
  cases hs : f z with
  | top => exact le_top
  | coe s =>
    rw [WithTop.coe_le_coe]
    have hd := sub_ne_zero.mpr hz
    have ht : Tendsto (fun t : ℝ => t • (z - x)) (𝓝[>] 0) (𝓝 (0 : (EuclideanSpace ℝ (Fin n)))) := by
      simpa using (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_left nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := z - x))
    have hu : Tendsto (fun t : ℝ => t • (z - x)) (𝓝[>] 0)
        (𝓝[{h | h ≠ 0 ∧ x + h ∈ U}] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨ht, ?_⟩
      have ha : Tendsto (fun t : ℝ => x + t • (z - x)) (𝓝[>] 0) (𝓝 x) := by
        simpa using (tendsto_const_nhds (x := x)).add ht
      filter_upwards [self_mem_nhdsWithin, ha (hU.mem_nhds hx)] with t ht' hmem
      exact ⟨smul_ne_zero (ne_of_gt ht') hd, hmem⟩
    suffices h : 0 ≤ (((s - r - ⟪p,z-x⟫) / ‖z-x‖ : ℝ) : EReal) by
      rw [EReal.coe_nonneg, le_div_iff₀ (norm_pos_iff.mpr hd)] at h
      linarith
    refine hlim.trans (liminf_le_of_frequently_le' (hu.frequently (Eventually.frequently ?_)))
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
      with t ht0 ht1
    change 0 < t at ht0
    have hb : f (x + t • (z - x)) ≤ (↑((1-t)*r + t*s) : WithTop ℝ) := by
      rw [show x + t • (z - x) = (1-t) • x + t • z by module]
      exact hc (show (x,r) ∈ epigraph f from hr.symm.le)
        (show (z,s) ∈ epigraph f from hs.le) (sub_nonneg.mpr ht1.le) ht0.le (by ring)
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp
      (lt_of_le_of_lt hb (WithTop.coe_lt_top _)).ne
    rw [← hv, WithTop.coe_le_coe] at hb
    simp only [Function.comp_apply, ← hv, ← hr, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht0]
    change (↑((v - r - t * ⟪p,z-x⟫) / (t * ‖z-x‖)) : EReal) ≤ _
    apply EReal.coe_le_coe
    rw [div_mul_eq_div_div, div_le_div_iff_of_pos_right (norm_pos_iff.mpr hd),
      div_le_iff₀ ht0]
    linarith

private lemma limiting_to_convex (hc : IsConvex f)
    (hp : p ∈ limitingSubdiff U hU (toEReal ∘ f) x) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) p ∈ subdifferential f x := by
  obtain ⟨_, hbot, htop, a, q, hreg, ha, hf, hq⟩ := hp
  have hv := (EReal.tendsto_toReal htop hbot).comp hf
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp (show f x ≠ ⊤ from
    fun h => htop (by rw [Function.comp_apply, h]; rfl))
  have he : (toEReal ∘ f) x = (r : EReal) := by rw [Function.comp_apply, ← hr]; rfl
  rw [he, EReal.toReal_coe] at hv
  refine ⟨r, hr.symm, fun z => ?_⟩
  rw [InnerProductSpace.toDual_apply_apply]
  cases hs : f z with
  | top => exact le_top
  | coe s =>
    rw [WithTop.coe_le_coe]
    refine le_of_tendsto (hv.add (hq.inner (𝕜 := ℝ) ((tendsto_const_nhds (x := z)).sub ha)))
      (Eventually.of_forall fun j => ?_)
    obtain ⟨v, hval, hsup⟩ := regular_to_convex hc (hreg j)
    specialize hsup z
    rw [hs, WithTop.coe_le_coe, InnerProductSpace.toDual_apply_apply] at hsup
    have hj : (toEReal ∘ f) (a j) = (v : EReal) := by rw [Function.comp_apply, hval]; rfl
    change ((toEReal ∘ f) (a j)).toReal + ⟪q j,z-a j⟫ ≤ s
    rw [hj, EReal.toReal_coe]
    exact hsup

theorem regular_limiting_eq_convex {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → WithTop ℝ)
    (_hf : Proper f) (hc : IsConvex f) (x) (_hx : x ∈ effectiveDomain f)
    (U : Set (EuclideanSpace ℝ (Fin n))) (hU : IsOpen U) (hx : x ∈ U) :
    regularSubdiff U hU (toEReal ∘ f) x =
      {p | InnerProductSpace.toDual ℝ _ p ∈ subdifferential f x} ∧
    limitingSubdiff U hU (toEReal ∘ f) x =
      {p | InnerProductSpace.toDual ℝ _ p ∈ subdifferential f x} := by
  constructor
  · exact Set.ext fun _ => ⟨regular_to_convex hc, convex_to_regular hx⟩
  refine Set.ext fun p => ⟨limiting_to_convex hc, fun hp => ?_⟩
  have h := convex_to_regular (hU := hU) (f := f) (p := p) hx hp
  exact ⟨hx, h.2.1, h.2.2.1, fun _ => x, fun _ => p, fun _ => h,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

end FourVolumeAnalysis.AN17
