import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KBusemannLimits
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KLineConcavity

/-! Affineness of the Busemann functions in the proof of line splitting (C04.10). -/

open Filter unitInterval
open scoped Topology

namespace Geo05

universe u

variable {X : Type u} [MetricSpace X]

/-- With the positive Busemann sign, the rescaled difference of squares tends
to twice the limit of the distance deficit. -/
private noncomputable def rescaledSquare (c : ℝ → X) (x : X) (T : ℝ) : ℝ :=
  (T ^ 2 - dist x (c T) ^ 2) * T⁻¹

private theorem tendsto_rescaledSquare {c : ℝ → X} {x : X} {B : ℝ}
    (hB : Tendsto (fun T : ℝ => T - dist x (c T)) atTop (𝓝 B))
    (hD : Tendsto (fun T : ℝ => dist x (c T) / T) atTop (𝓝 1)) :
    Tendsto (rescaledSquare c x) atTop (𝓝 (B * 2)) := by
  have h : Tendsto (fun T : ℝ => (T - dist x (c T)) * (1 + dist x (c T) / T))
      atTop (𝓝 (B * 2)) := by
    simpa only [one_add_one_eq_two] using
      hB.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hD)
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  unfold rescaledSquare
  field_simp [hT.ne']
  ring

private theorem convex_of_rescaledSquare_limit
    (h : ReverseSquaredDistanceComparison X) {c : ℝ → X} {B : X → ℝ}
    (hlim : ∀ x, Tendsto (rescaledSquare c x) atTop (𝓝 (B x * 2)))
    {a b : X} (p : GeodesicSegment a b) (t : I) :
    B (p.val t) ≤ (1 - (t : ℝ)) * B a + (t : ℝ) * B b := by
  let k := (t : ℝ) * (1 - (t : ℝ)) * dist a b ^ 2
  have hzero : Tendsto (fun T : ℝ => k * T⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := k)).mul tendsto_inv_atTop_zero
  have hright := (((hlim a).const_mul (1 - (t : ℝ))).add
    ((hlim b).const_mul (t : ℝ))).add hzero
  have hle := le_of_tendsto_of_tendsto (hlim (p.val t)) hright (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hscaled := mul_le_mul_of_nonneg_right (h (c T) p t) (inv_nonneg.mpr hT.le)
    rw [dist_comm (c T) a, dist_comm (c T) b, dist_comm (c T) (p.val t)] at hscaled
    change _ ≤ (1 - (t : ℝ)) * rescaledSquare c a T +
      (t : ℝ) * rescaledSquare c b T + k * T⁻¹
    dsimp only [rescaledSquare, k]
    linarith only [hscaled])
  linarith only [hle]

theorem busemann_plus_convex (h : ReverseSquaredDistanceComparison X)
    (γ : GeodesicLine X) {a b : X} (p : GeodesicSegment a b) (t : I) :
    busemannPlus γ (p.val t) ≤ (1 - (t : ℝ)) * busemannPlus γ a +
      (t : ℝ) * busemannPlus γ b :=
  convex_of_rescaledSquare_limit h
    (fun x => tendsto_rescaledSquare (tendsto_busemann_plus γ x) (tendsto_dist_plus_div γ x)) p t

theorem busemann_minus_convex (h : ReverseSquaredDistanceComparison X)
    (γ : GeodesicLine X) {a b : X} (p : GeodesicSegment a b) (t : I) :
    busemannMinus γ (p.val t) ≤ (1 - (t : ℝ)) * busemannMinus γ a +
      (t : ℝ) * busemannMinus γ b :=
  convex_of_rescaledSquare_limit h
    (fun x => tendsto_rescaledSquare (tendsto_busemann_minus γ x) (tendsto_dist_minus_div γ x)) p t

theorem busemann_sum_nonneg (h : ReverseSquaredDistanceComparison X)
    (γ : GeodesicLine X) (x : X) : 0 ≤ busemannPlus γ x + busemannMinus γ x := by
  have hplus := tendsto_rescaledSquare (tendsto_busemann_plus γ x) (tendsto_dist_plus_div γ x)
  have hminus := tendsto_rescaledSquare (tendsto_busemann_minus γ x) (tendsto_dist_minus_div γ x)
  let k : ℝ := -2 * dist x (γ.val 0) ^ 2
  have hzero : Tendsto (fun T : ℝ => k * T⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := k)).mul tendsto_inv_atTop_zero
  have hconc := KLineConcavity.concaveOn_sq_dist_sub_sq h γ x
  -- Compare the value at zero to the mean of the values at the two ends.
  have hle := le_of_tendsto_of_tendsto hzero (hplus.add hminus) (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have half : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hmid := hconc.2 (Set.mem_univ T) (Set.mem_univ (-T)) half half (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * T + 1 / 2 * (-T) = 0 by ring] at hmid
    have hscaled := mul_le_mul_of_nonneg_right hmid (inv_nonneg.mpr hT.le)
    change (-2 * dist x (γ.val 0) ^ 2) * T⁻¹ ≤
      rescaledSquare γ.val x T + rescaledSquare (fun s => γ.val (-s)) x T
    dsimp only [rescaledSquare]
    linarith only [hscaled])
  linarith only [hle]

theorem busemann_plus_eq_neg_minus (h : ReverseSquaredDistanceComparison X)
    (γ : GeodesicLine X) (x : X) : busemannPlus γ x = -busemannMinus γ x := by
  linarith only [busemann_sum_nonneg h γ x, busemann_sum_nonpos γ x]

theorem busemann_plus_affine (h : ReverseSquaredDistanceComparison X)
    (γ : GeodesicLine X) {a b : X} (p : GeodesicSegment a b) (t : I) :
    busemannPlus γ (p.val t) = (1 - (t : ℝ)) * busemannPlus γ a +
      (t : ℝ) * busemannPlus γ b := by
  refine le_antisymm (busemann_plus_convex h γ p t) ?_
  simp only [busemann_plus_eq_neg_minus h γ]
  linarith only [busemann_minus_convex h γ p t]

end Geo05
