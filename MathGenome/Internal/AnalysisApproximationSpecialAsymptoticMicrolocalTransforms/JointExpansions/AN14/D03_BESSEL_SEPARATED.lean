import Mathlib.Analysis.Real.Pi.Bounds
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.D03_BESSEL_SEPARATED
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SeparatedOscillation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.SeparatedDecay

open Real
namespace JointExpansions.AN14

theorem besselSeparated : Specs.besselSeparated := by
  refine ⟨separatedOscillation, ?_⟩
  intro K hK hs
  obtain ⟨C,hC,he⟩ := Decay.estimate K hK hs
  refine ⟨C,hC,?_⟩
  intro n hn z hz
  obtain ⟨hz₀,hz₁⟩ := hs hz
  let d := √(1-z^2)
  let g := √(2*π/(n*d))
  let t := ∫ x in -π..π, Decay.kernel n d x
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := sqrt_pos.mpr (by nlinarith)
  have hd' : d ≤ 1 := sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith [sq_nonneg z]⟩
  have hg : 0 < g := by unfold g; positivity
  have hscale : 1 ≤ √n * g := by
    unfold g
    rw [← sqrt_mul hn'.le, show (n : ℝ) * (2*π/(n*d)) = 2*π/d by field_simp]
    apply le_sqrt (by norm_num) (by positivity) |>.mpr
    rw [le_div_iff₀ hd]
    linarith [pi_gt_three]
  have hnorm : g * √(2*π*n*d) = 2*π := by
    unfold g
    rw [← sqrt_mul (by positivity : 0 ≤ 2*π/(n*d)),
      show 2*π/(n*d) * (2*π*n*d) = (2*π)^2 by field_simp,
      sqrt_sq (by positivity)]
  refine ⟨(t-g)/g, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]
    refine (he n hn z hz).trans ?_
    change C / (n * √n) ≤ C / n * g
    rw [← div_div, div_le_iff₀ (by positivity : 0 < √(n : ℝ))]
    calc
      _ ≤ C / n * (√n * g) := le_mul_of_one_le_right (by positivity) hscale
      _ = _ := by ring
  · rw [(Decay.shift n z hz₀ hz₁).2]
    let e := exp (-(n : ℝ) * (arcosh (1/z) - d))
    change (2 * (π : ℂ))⁻¹ * (e : ℂ) * (t : ℂ) =
      ↑(e / √(2*π*n*d) * (1+(t-g)/g))
    rw [show 1+(t-g)/g = t/g by field_simp; ring,
      div_mul_div_comm, mul_comm (√(2*π*n*d)) g, hnorm]
    push_cast
    ring

end JointExpansions.AN14
