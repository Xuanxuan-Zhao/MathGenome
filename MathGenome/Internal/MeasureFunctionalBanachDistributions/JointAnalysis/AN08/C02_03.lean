import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_03
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.LpModuli

namespace JointAnalysis.AN08.Moduli
open ExpandedFA.P1
universe u v

theorem banach_reflexive : Spec.banach_reflexive.{u,v} := by
  intro 𝕜 E _ _ _ _ h
  exact h.elim (C14MilmanPettis.milman_pettis 𝕜 E)
    (UniformSmoothDuality.uniformlySmooth_banach_reflexive 𝕜 E)

theorem hilbert_moduli : Spec.hilbert_moduli.{u,v} := by
  intro 𝕜 E _ _ _ _
  constructor
  · intro ε hε h₂
    change 1 - Real.sqrt (1 - ε ^ 2 / 4) ≤ delta 𝕜 E ε
    rw [convexity_ball 𝕜 E ε hε h₂]
    refine le_csInf (RotundDefinitions.convexityDeficits_nonempty 𝕜 E h₂) ?_
    rintro d ⟨x, y, hx, hy, hd, rfl⟩
    rw [C14UniformConvexity.norm_midpoint_eq_half]
    apply sub_le_sub_left
    apply Real.le_sqrt_of_sq_le
    linarith only [parallelogram_law_with_norm 𝕜 x y,
      pow_le_pow_left₀ (norm_nonneg x) hx 2, pow_le_pow_left₀ (norm_nonneg y) hy 2,
      pow_le_pow_left₀ hε hd 2]
  · intro t ht
    change rho 𝕜 E t ≤ Real.sqrt (1 + t ^ 2) - 1
    rw [smoothness_ball 𝕜 E t ht]
    refine csSup_le ⟨_, 0, 0, by simp, by simp, rfl⟩ ?_
    rintro d ⟨x, y, hx, hy, rfl⟩
    refine sub_le_sub ?_ le_rfl
    apply Real.le_sqrt_of_sq_le
    have hty : ‖(t : 𝕜) • y‖ ≤ t := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg ht]
      exact mul_le_of_le_one_right ht hy
    linarith only [parallelogram_law_with_norm 𝕜 x ((t : 𝕜) • y),
      pow_le_pow_left₀ (norm_nonneg x) hx 2, pow_le_pow_left₀ (norm_nonneg _) hty 2,
      sq_nonneg (‖x + (t : 𝕜) • y‖ - ‖x - (t : 𝕜) • y‖)]

theorem classical_lp : Spec.classical_lp.{u} := lp_moduli

end JointAnalysis.AN08.Moduli
