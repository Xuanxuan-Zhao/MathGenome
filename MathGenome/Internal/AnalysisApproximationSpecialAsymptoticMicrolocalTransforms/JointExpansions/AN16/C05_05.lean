import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.C05_05
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MaskedMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.HomogeneousMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_03

open JointExpansions.AN19
namespace JointExpansions.AN16.C05_05
open HomogeneousMultiplier

private lemma fullSymbol {n : ℕ} (hn : 2 ≤ n) :
    MaskedMultiplier.symbol (fun _ : Direction n => (1 : ℂ)) =
      mult (1 - (n : ℝ)) (fun _ : E n => 2 * (2 * (Real.pi : ℂ)) ^ (n - 1)) := by
  have he : 1 - (n : ℝ) = -((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, neg_sub]
  funext ξ
  unfold MaskedMultiplier.symbol mult angular
  rw [he, Real.rpow_neg (norm_nonneg ξ), Real.rpow_natCast, Complex.real_smul]
  by_cases h : ξ = 0
  · subst ξ
    simp [zero_pow (by omega : n - 1 ≠ 0)]
  · simp only [dif_pos h, norm_one, one_pow, Complex.ofReal_one]
    ring

theorem normal : Expected.normal := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  let b := fun _ : E n => 2 * (2 * (Real.pi : ℂ)) ^ (n - 1)
  have hb : SmoothAngular b := by
    unfold SmoothAngular angular b
    exact contDiffOn_const
  have hm := MaskedMultiplier.identity hn (fun _ => 1) continuous_const
  rw [fullSymbol hn] at hm
  refine ⟨hm.1, ?_, ?_⟩
  · intro f
    obtain ⟨hi, u, hu, hv⟩ := hm.2 f
    refine ⟨hi, ⟨u, ?_, hv⟩, fun x => (C05_03.normal hn f x).2.2⟩
    simpa [MaskedMultiplier.normal] using hu
  · intro χ hc
    have hdeg : -(n : ℝ) < 1 - (n : ℝ) := by linarith
    obtain ⟨hi, hs, _, hk⟩ := kernels hdeg hb hc
    exact ⟨high hb hc, hi, hs, hk⟩

end JointExpansions.AN16.C05_05
