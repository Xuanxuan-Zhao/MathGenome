import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D12.U135.Defect
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch12.SchwarzChristoffel

open Complex Filter Metric Set D12Complex D12Complex.PolygonVertex
open D12Complex.SchwarzChristoffel
open scoped Topology

namespace NotesR057.D12.U135

/-- R057-D12-135. Compare the residue sum and the infinity expansion
on the positive imaginary axis after multiplication by z. -/
theorem angleDefect : Specs.NotesR057.D12.U135.angleDefect := by
  intro n a α β P F G h
  obtain ⟨H, hH, he, hs⟩ := entire_correction n a α β P F G h
  have hd := correction_decay n a α β P F G h H hH he hs
  have hdiff : Differentiable ℂ H := fun w => hH.2 w (mem_univ w)
  have hid (z : ℂ) (hz : z ∈ halfPlane) :
      deriv (deriv F) z / deriv F z = poleSum a α z :=
    sub_eq_zero.mp ((he hz).symm.trans (hdiff.apply_eq_of_tendsto_cocompact z hd))
  let Z : ℝ → ℂ := fun t => (t : ℂ) * I
  have hZ : Tendsto Z atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    apply (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [Z, abs_of_pos ht]
  have hi : Tendsto (fun t => (Z t)⁻¹) atTop (𝓝 0) := by
    rw [← Metric.cobounded_eq_cocompact] at hZ
    exact tendsto_inv₀_cobounded.comp hZ
  have hn (t : ℝ) (ht : 0 < t) : Z t ≠ 0 := by simp [Z, ht.ne']
  obtain ⟨r, b, hr, hb, hlog⟩ := infinity_logDeriv h
  have hv := tendsto_inversion_cocompact.comp hZ
  have hc : ContinuousAt b (0 : ℂ) := (hb.2 0 (mem_ball_self hr)).continuousAt
  have hleft : Tendsto (fun t => Z t * poleSum a α (Z t)) atTop
      (𝓝 (-((β : ℂ) + 1))) := by
    have ht := (hi.mul (hc.tendsto.comp hv)).const_add (-((β : ℂ) + 1))
    rw [zero_mul, add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hv.eventually (isOpen_ball.mem_nhds (mem_ball_self hr))] with t ht' hball
    have hz : Z t ∈ halfPlane := by simpa [Z, halfPlane] using ht'
    rw [← hid _ hz, hlog _ hz hball]
    simp only [Function.comp_apply]
    have := hn t ht'
    field_simp
  have hterm (j : Fin n) :
      Tendsto (fun t => Z t * (((α j : ℂ) - 1) / (Z t - (a j : ℂ)))) atTop
        (𝓝 ((α j : ℂ) - 1)) := by
    have hden := (hi.const_mul (a j : ℂ)).const_sub (1 : ℂ)
    rw [mul_zero, sub_zero] at hden
    have ht := (tendsto_const_nhds (x := (α j : ℂ) - 1)).div hden one_ne_zero
    rw [div_one] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht'
    have hz := hn t ht'
    rw [Pi.div_apply, ← div_eq_mul_inv,
      show 1 - (a j : ℂ) / Z t = (Z t - a j) / Z t by rw [sub_div, div_self hz],
      div_div_eq_mul_div]
    ring
  have hright := tendsto_finsetSum Finset.univ (fun j _ => hterm j)
  have eq := tendsto_nhds_unique hleft (by
    simpa only [poleSum, Finset.mul_sum] using hright :
      Tendsto (fun t => Z t * poleSum a α (Z t)) atTop (𝓝 (∑ j, ((α j : ℂ) - 1))))
  have hre := congrArg Complex.re eq
  simp only [neg_re, add_re, ofReal_re, one_re, re_sum, sub_re] at hre
  have hfin : (∑ j, (1 - α j)) = β + 1 := by
    rw [← neg_inj, ← Finset.sum_neg_distrib, hre]
    simp
  exact ⟨hfin, by rw [hfin]; ring⟩

end NotesR057.D12.U135
