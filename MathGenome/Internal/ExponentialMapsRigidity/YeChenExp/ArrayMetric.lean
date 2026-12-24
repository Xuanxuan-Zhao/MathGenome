import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ArrayMetric
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Uniformization
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MetricLaws
import Mathlib.Algebra.Order.Floor.Ring

open Set
open scoped Real

namespace YeChenExp

open Specs.YeChenExp.ArrayMetric

private theorem hyperbolicComponent_of_two_omissions {U : Set ℂ} {u v z : ℂ}
    (hU : IsOpen U) (huv : u ≠ v) (hu : u ∉ U) (hv : v ∉ U) (hz : z ∈ U) :
    IsHyperbolicComponent U z := by
  have hzc := mem_connectedComponentIn hz
  have hsub := connectedComponentIn_subset U z
  have hdom : D12Complex.IsDomain (connectedComponentIn U z) :=
    ⟨⟨z, hzc⟩, hU.connectedComponentIn, isPreconnected_connectedComponentIn⟩
  obtain ⟨p, hp, _⟩ :=
    Uniformization.plane_disk_cover hdom huv (fun h => hu (hsub h))
      (fun h => hv (hsub h)) z hzc
  exact ⟨hU, p, hp⟩

theorem hyperbolicDensity_two_omissions : hyperbolicDensity_two_omissions_type := by
  intro K hK hKV
  let V : Set ℂ := ({0, 1} : Set ℂ)ᶜ
  have hV : IsOpen V := ((finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl
  have h0 : (0 : ℂ) ∉ V := by simp [V]
  have h1 : (1 : ℂ) ∉ V := by simp [V]
  have hypV : ∀ w ∈ V, IsHyperbolicComponent V w := fun w hw =>
    hyperbolicComponent_of_two_omissions hV zero_ne_one h0 h1 hw
  obtain ⟨c, hc, hbound⟩ := hK.exists_forall_le'
    ((hyperbolicDensity_contDiffOn hV hypV).continuousOn.mono hKV)
    (fun w hw => hyperbolicDensity_pos (hypV w (hKV hw)))
  refine ⟨c, hc, ?_⟩
  intro U u v z hU huv hu hv hz hw
  let f : ℂ → ℂ := fun w => (w - u) / (v - u)
  have hd : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hf (w : ℂ) : HasDerivAt f (1 / (v - u)) w :=
    ((hasDerivAt_id w).sub_const u).div_const _
  have hm : MapsTo f U V := by
    intro w hwU
    have hw0 : f w ≠ 0 := by
      intro he
      change (w - u) / (v - u) = 0 at he
      exact hu (sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right hd) ▸ hwU)
    have hw1 : f w ≠ 1 := by
      intro he
      change (w - u) / (v - u) = 1 at he
      have he' : w - u = v - u := by simpa using (div_eq_iff hd).mp he
      exact hv ((sub_left_inj.mp he') ▸ hwU)
    simpa [V] using And.intro hw0 hw1
  have hfc : ContinuousOn f U := fun w _ => (hf w).continuousAt.continuousWithinAt
  have hmc : MapsTo f (connectedComponentIn U z) (connectedComponentIn V (f z)) := by
    intro w hwc
    apply connectedComponentIn_mono (f z) (mapsTo_iff_image_subset.mp hm)
    exact hfc.image_connectedComponentIn_subset hz (mem_image_of_mem _ hwc)
  have hcontract := hyperbolicDensity_contract
    (hyperbolicComponent_of_two_omissions hU huv hu hv hz) (hypV (f z) (hm hz))
    ⟨hU.connectedComponentIn, fun w _ => (hf w).differentiableAt⟩ hmc
  rw [(hf z).deriv, norm_div, norm_one, ← div_eq_mul_one_div] at hcontract
  exact (div_le_div_of_nonneg_right (hbound (f z) hw) (norm_nonneg _)).trans hcontract

/-- Choose a point of the vertical array within half a period of a prescribed height. -/
private theorem exists_array_point_near (h α y : ℝ) :
    ∃ n : ℤ, |(((h : ℂ) + (α + 2 * π * (n : ℝ) : ℝ) * Complex.I).im) - y| ≤ π := by
  let x := (y - α + π) / (2 * π)
  let n := ⌊x⌋
  refine ⟨n, ?_⟩
  have hp : 0 < 2 * π := by positivity
  have hl := (le_div_iff₀ hp).mp (Int.floor_le x)
  have hr := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one x)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, zero_mul, add_zero, zero_add]
  apply abs_le.mpr
  constructor <;> nlinarith

theorem hyperbolicDensity_vertical_array : hyperbolicDensity_vertical_array_type := by
  let K : Set ℂ := (Metric.closedBall 0 2 ∩ {w | (1 / 6 : ℝ) ≤ ‖w‖}) ∩
    {w | (1 / 6 : ℝ) ≤ ‖w - 1‖}
  have hK : IsCompact K :=
    ((isCompact_closedBall (0 : ℂ) 2).inter_right
      (isClosed_le continuous_const continuous_norm)).inter_right
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hKV : K ⊆ ({0, 1} : Set ℂ)ᶜ := by
    intro w hw
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl)
    · have hz : (1 / 6 : ℝ) ≤ ‖(0 : ℂ)‖ := hw.1.2
      norm_num at hz
    · have hz : (1 / 6 : ℝ) ≤ ‖(1 : ℂ) - 1‖ := hw.2
      norm_num at hz
  obtain ⟨c, hc, hbound⟩ := hyperbolicDensity_two_omissions hK hKV
  refine ⟨c / (6 * π), by positivity, ?_⟩
  intro U h α hU homit z hz
  let R := 1 + |z.re - h|
  let L := 2 * π * R
  have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg (z.re - h)]
  have hL : 0 < L := by dsimp [L]; positivity
  have hπL : π ≤ L / 2 := by
    dsimp [L]
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hR)]
  have hrL : |z.re - h| ≤ L / 2 := by
    have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
    dsimp [L]
    have h := mul_nonneg (sub_nonneg.mpr hπ) (show 0 ≤ R by positivity)
    dsimp [R] at *
    nlinarith
  obtain ⟨m, hm⟩ := exists_array_point_near h α (z.im - L)
  obtain ⟨n, hn⟩ := exists_array_point_near h α (z.im + L)
  let u : ℂ := (h : ℂ) + (α + 2 * π * (m : ℝ) : ℝ) * Complex.I
  let v : ℂ := (h : ℂ) + (α + 2 * π * (n : ℝ) : ℝ) * Complex.I
  have huRe : u.re = h := by simp [u, Complex.mul_re]
  have hvRe : v.re = h := by simp [v, Complex.mul_re]
  obtain ⟨huLo, huHi⟩ := abs_le.mp (show |u.im - (z.im - L)| ≤ π from hm)
  obtain ⟨hvLo, hvHi⟩ := abs_le.mp (show |v.im - (z.im + L)| ≤ π from hn)
  have hsep : L ≤ (v - u).im := by rw [Complex.sub_im]; linarith
  have hsepNorm : L ≤ ‖v - u‖ :=
    hsep.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hden : 0 < ‖v - u‖ := hL.trans_le hsepNorm
  have huv : u ≠ v := by intro he; simp [he] at hden
  have hsepUpper : ‖v - u‖ ≤ 3 * L := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, huRe, hvRe, sub_self, abs_zero, zero_add,
      abs_of_nonneg (hL.le.trans hsep), Complex.sub_im]
    linarith
  have hzu : L / 2 ≤ ‖z - u‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm (z - u)))
    rw [Complex.sub_im]
    linarith
  have hzv : L / 2 ≤ ‖z - v‖ := by
    refine le_trans ?_ ((neg_le_abs _).trans (Complex.abs_im_le_norm (z - v)))
    rw [Complex.sub_im]
    linarith
  have hzuUpper : ‖z - u‖ ≤ 2 * L := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [Complex.sub_re, huRe, Complex.sub_im]
    have hi : |z.im - u.im| ≤ 3 * L / 2 := by
      apply abs_le.mpr
      constructor <;> linarith
    linarith
  have hnorm : (z - u) / (v - u) ∈ K := by
    have hsub : (z - u) / (v - u) - 1 = (z - v) / (v - u) := by
      field_simp [sub_ne_zero.mpr huv.symm]
      ring
    refine ⟨⟨mem_closedBall_zero_iff.mpr ?_, ?_⟩, ?_⟩
    · rw [norm_div]
      exact (div_le_iff₀ hden).mpr (by linarith)
    · change (1 / 6 : ℝ) ≤ ‖(z - u) / (v - u)‖
      rw [norm_div]
      exact (le_div_iff₀ hden).mpr (by linarith)
    · change (1 / 6 : ℝ) ≤ ‖(z - u) / (v - u) - 1‖
      rw [hsub, norm_div]
      exact (le_div_iff₀ hden).mpr (by linarith)
  have hρ := hbound hU huv (homit m) (homit n) hz hnorm
  calc
    c / (6 * π) / R = c / (3 * L) := by
      rw [div_div]
      congr 1
      dsimp [L]
      ring
    _ ≤ c / ‖v - u‖ := div_le_div_of_nonneg_left hc.le hden hsepUpper
    _ ≤ hyperbolicDensity U z := hρ

end YeChenExp
