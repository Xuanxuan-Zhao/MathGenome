import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TorusDecay
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TorusProduct

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07.TorusProductSpec

namespace JointAnalysis.AN11.TorusDecay

theorem characterBound : TorusDecaySpec.characterBound := by
  intro d r k
  simpa only [mul_pow] using character_partial_bound k r

private theorem weight_le (a b : ℕ) (n : Lattice (a+b)) :
    1 + frequencyNorm (blocks a b ℤ n).1 + frequencyNorm (blocks a b ℤ n).2 ≤
      2 * (1 + frequencyNorm n) := by
  have hs : frequencyNorm n ^ 2 = frequencyNorm (blocks a b ℤ n).1 ^ 2 +
      frequencyNorm (blocks a b ℤ n).2 ^ 2 := by
    simp only [frequencyNorm, EuclideanSpace.norm_sq_eq]
    rw [Fin.sum_univ_add]
    rfl
  nlinarith [frequencyNorm_nonneg n,
    sq_nonneg (frequencyNorm (blocks a b ℤ n).1 - frequencyNorm (blocks a b ℤ n).2)]

theorem decay : TorusDecaySpec.decay := by
  intro a b N
  obtain ⟨A, m, hA⟩ := weighted_estimate (a+b) N
  refine ⟨2^N * (A : ℝ), m, by positivity, ?_⟩
  intro h w c
  obtain ⟨hs, ht⟩ := hA h
  let e := (blocks a b ℤ).symm
  let f := fun n : Lattice (a+b) => (1 + frequencyNorm n)^N * ‖testFourierCoeff h n‖
  have hg : Summable (f ∘ e) := e.summable_iff.mpr hs
  have hw (p : Lattice a × Lattice b) : 0 < w p :=
    add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (frequencyNorm_nonneg _))
      (frequencyNorm_nonneg _)
  have hpos (p) : 0 ≤ w p ^ N * ‖c p‖ :=
    mul_nonneg (pow_nonneg (hw p).le _) (norm_nonneg _)
  have hdom (p) : w p ^ N * ‖c p‖ ≤ (2 : ℝ)^N * (f ∘ e) p := by
    have hle : w p ≤ 2 * (1 + frequencyNorm (e p)) := by
      simpa only [e, Equiv.apply_symm_apply] using weight_le a b (e p)
    have hp := pow_le_pow_left₀ (hw p).le hle N
    rw [mul_pow] at hp
    unfold Function.comp f
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
  have hb := hg.mul_left ((2 : ℝ)^N)
  have hsum := hb.of_nonneg_of_le hpos hdom
  have hbound : (∑' p, w p ^ N * ‖c p‖) ≤
      2^N * (A : ℝ) * smoothPartialSeminorm ℂ (a+b) m h := by
    refine (hsum.tsum_le_tsum hdom hb).trans ?_
    rw [tsum_mul_left, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (e.tsum_eq f).trans_le ht
  refine ⟨hsum, hbound, fun p => (le_div_iff₀ (pow_pos (hw p) N)).mpr ?_⟩
  rw [mul_comm]
  exact (hsum.le_tsum p (fun j _ => hpos j)).trans hbound

end JointAnalysis.AN11.TorusDecay
