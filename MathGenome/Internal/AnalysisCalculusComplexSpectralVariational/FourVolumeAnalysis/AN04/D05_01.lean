import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D05_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.ExteriorIndex
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.SignedArea
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.LaurentArea

open MeasureTheory Set Metric Filter
open scoped Topology Real ComplexConjugate

namespace FourVolumeAnalysis.AN04.D05_01

private lemma areaNonneg (g : ℂ → ℂ) (b : ℕ → ℂ)
    (hg : DifferentiableOn ℂ g {z | 1 < ‖z‖})
    (hi : InjOn g {z | 1 < ‖z‖})
    (hs : ∀ z : ℂ, 1 < ‖z‖ →
      HasSum (fun n : ℕ => b (n+1) / z^(n+1)) (g z - (z + b 0)))
    (r : ℝ) (hr : 1 < r) :
    let w := g ∘ circleMap 0 r
    0 ≤ ((2 * Complex.I)⁻¹ *
      ∫ t in (0 : ℝ)..2 * π, conj (w t) * deriv w t).re := by
  intro w
  have hw : ContDiff ℝ 1 w := by
    have ho : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    rw [contDiff_iff_contDiffAt]
    intro t
    have ht : 1 < ‖circleMap 0 r t‖ := by
      rwa [norm_circleMap_zero, abs_of_pos (zero_lt_one.trans hr)]
    exact (((hg.contDiffOn (n := 1) ho).contDiffAt (ho.mem_nhds ht)).restrict_scalars ℝ).comp t
      (contDiff_circleMap 0 r).contDiffAt
  have he : w 0 = w (2 * π) := by
    have h := periodic_circleMap 0 r 0
    rw [zero_add] at h
    exact congrArg g h.symm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := 2 * π)).exists_bound_of_continuousOn
    hw.continuous.continuousOn
  have hb : MapsTo w (Icc 0 (2 * π)) (ball 0 (C+1)) := by
    intro t ht
    rw [mem_ball, dist_zero_right]
    exact (hC t ht).trans_lt (lt_add_one C)
  obtain ⟨hint, harea⟩ := SignedArea.signedArea _ w hw.contDiffOn he hb
  rw [← harea, ← RCLike.re_to_complex, ← integral_re hint]
  apply integral_nonneg_of_ae
  have hnull : ∀ᵐ a : ℂ, a ∉ w '' Icc 0 (2 * π) := by
    simpa only [ae_iff, not_not, ofPred_mem_eq] using SignedArea.curveTraceNull w hw.contDiffOn
  filter_upwards [ae_restrict_of_ae hnull] with a ha
  obtain ⟨n, hn⟩ := ExteriorIndex.nonnegative g b hg hi hs r hr a ha
  change 0 ≤ ((2 * (π : ℂ) * Complex.I)⁻¹ *
    ∫ t in (0 : ℝ)..2 * π, (w t - a)⁻¹ * deriv w t).re
  simp_rw [← div_eq_inv_mul]
  change (∫ t in (0 : ℝ)..2 * π, deriv w t / (w t - a)) / (2 * (π : ℂ) * Complex.I) = (n : ℂ) at hn
  rw [hn]
  simp

theorem areaTheorem : Specs.FourVolumeAnalysis.AN04.D05_01.areaTheorem_type := by
  intro g b hg hi hs
  have hb (z : ℂ) (hz : 1 < ‖z‖) : HasSum (fun n => b n / z ^ n) (g z - z) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [sub_add_eq_sub_sub] using hs z hz
  let c := fun n : ℕ => (n : ℝ) * ‖b n‖ ^ 2
  have hc : 0 ≤ c := by
    intro n
    change 0 ≤ (n : ℝ) * ‖b n‖ ^ 2
    positivity
  have bound (s : Finset ℕ) : ∑ n ∈ s, c n ≤ 1 := by
    have ht : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    have hlim : Tendsto (fun r : ℝ => ∑ n ∈ s, c n / r ^ (2*n))
        (𝓝[>] 1) (𝓝 (∑ n ∈ s, c n)) := by
      refine tendsto_finsetSum s fun n _ => ?_
      simpa using! (tendsto_const_nhds (x := c n) |>.div (ht.pow (2*n)) (by simp))
    have hsq : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 1) (𝓝 1) := by
      simpa using ht.pow 2
    apply le_of_tendsto_of_tendsto hlim hsq
    filter_upwards [self_mem_nhdsWithin] with r hr
    change 1 < r at hr
    obtain ⟨ha, he⟩ := LaurentArea.laurentArea g b hg hb r hr
    have hp := areaNonneg g b hg hi hs r hr
    dsimp only at hp
    rw [he, Complex.ofReal_re] at hp
    have hr0 : 0 < r := zero_lt_one.trans hr
    exact (ha.sum_le_tsum s (fun n _ => by positivity)).trans
      (sub_nonneg.mp (nonneg_of_mul_nonneg_right hp Real.pi_pos))
  exact ⟨summable_of_sum_le hc bound, Real.tsum_le_of_sum_le hc bound⟩

end FourVolumeAnalysis.AN04.D05_01
