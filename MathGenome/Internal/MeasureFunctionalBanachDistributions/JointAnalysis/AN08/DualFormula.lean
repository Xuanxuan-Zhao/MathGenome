import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.DualFormula
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C02_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UniformConvexSmoothDuals

namespace JointAnalysis.AN08.Moduli
open ExpandedFA.P1 ExpandedFA.P1.UniformConvexSmoothDuals
universe u v

theorem dualFormula (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [Nontrivial E] (t : ℝ) (ht : 0 ≤ t) :
    rho 𝕜 (E →L[𝕜] 𝕜) t =
      sSup {r : ℝ | ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 2 ∧ r = t * ε / 2 - delta 𝕜 E ε} := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  let p := evaluationPair 𝕜 E
  let S := {r : ℝ | ∃ ε : ℝ, 0 ≤ ε ∧ ε ≤ 2 ∧ r = t * ε / 2 - delta 𝕜 E ε}
  have hzero : (0 : ℝ) ∈ S := by
    refine ⟨0, le_rfl, by norm_num, ?_⟩
    simp [delta]
  have hub : rho 𝕜 (E →L[𝕜] 𝕜) t ∈ upperBounds S := by
    rintro _ ⟨ε, he, he₂, rfl⟩
    rw [convexity_ball 𝕜 E ε he he₂, sub_le_comm]
    apply le_csInf (RotundDefinitions.convexityDeficits_nonempty 𝕜 E he₂)
    rintro _ ⟨x, y, hx, hy, hsep, rfl⟩
    rw [C14UniformConvexity.norm_midpoint_eq_half]
    have h : ‖x + y‖ + t * ‖x - y‖ ≤ 2 * (rho 𝕜 (E →L[𝕜] 𝕜) t + 1) := by
      apply p.weighted_bound (x + y) (x - y) ht
      intro f g hf hg
      rw [← p.expansion]
      have h₁ := (p.bound x (f + t • g)).trans (mul_le_of_le_one_left (norm_nonneg _) hx)
      have h₂ := (p.bound y (f - t • g)).trans (mul_le_of_le_one_left (norm_nonneg _) hy)
      have hp : (‖f + (t : 𝕜) • g‖ + ‖f - (t : 𝕜) • g‖) / 2 - 1 ≤
          rho 𝕜 (E →L[𝕜] 𝕜) t := norm_pair_le_modulus 𝕜 _ t f g hf hg
      rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) t g] at hp
      linarith only [h₁, h₂, hp]
    linarith only [h, mul_le_mul_of_nonneg_left hsep ht]
  refine le_antisymm ?_ (csSup_le ⟨0, hzero⟩ hub)
  have hS : BddAbove S := ⟨_, hub⟩
  unfold rho SmoothnessDefinitions.modulusOfSmoothness
  refine max_le (le_csSup hS hzero) (csSup_le ?_ ?_)
  · exact ⟨_, 0, 0, by simp, by simp, rfl⟩
  rintro _ ⟨f, g, hf, hg, rfl⟩
  rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜) t g]
  have h : ‖f + t • g‖ + ‖f - t • g‖ ≤ 2 * (sSup S + 1) := by
    apply p.sum_bound
    intro x y hx hy
    refine (p.expansion_le_left x y f g ht hf hg).trans ?_
    have he := norm_nonneg (x - y)
    have he₂ : ‖x - y‖ ≤ 2 := by linarith [norm_sub_le x y]
    have hs : t * ‖x - y‖ / 2 - delta 𝕜 E ‖x - y‖ ≤ sSup S :=
      le_csSup hS ⟨_, he, he₂, rfl⟩
    have hd : delta 𝕜 E ‖x - y‖ ≤ 1 - ‖(2 : 𝕜)⁻¹ • (x + y)‖ := by
      rw [convexity_ball 𝕜 E _ he he₂]
      exact csInf_le (RotundDefinitions.convexityDeficits_bddBelow 𝕜 E _)
        ⟨x, y, hx, hy, le_rfl, rfl⟩
    rw [C14UniformConvexity.norm_midpoint_eq_half] at hd
    linarith only [hs, hd]
  change _ ≤ sSup S
  linarith only [h]

end JointAnalysis.AN08.Moduli
