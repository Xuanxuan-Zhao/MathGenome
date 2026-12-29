import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.GradientNorm
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakDirichlet
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace FourVolumes.EQ01.GradientNorm
open FourVolumes.EQ01.Spatial.Spec
open Spec
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

theorem poincare : Spec.Poincare := by
  intro n hn 𝕜 inst Ω hΩ
  obtain ⟨e, a, b, he, hab, hs⟩ := P201.Dirichlet.bounded_in_slab hn Ω hΩ
  let T := P201.hToW 𝕜 Ω 1
  let K := ‖T.symm.toContinuousLinearMap‖ * (b - a + (n : ℝ))
  refine ⟨max (b - a) K, (sub_pos.mpr hab).trans_le (le_max_left _ _), fun u => ?_⟩
  let w : P102.U4.SobolevZero 𝕜 Ω 1 2 :=
    ⟨T u.val, (P201.hZeroClosureBridge 𝕜 Ω).le u.property⟩
  constructor
  · obtain ⟨h₁, h₂⟩ := P102.U4.slab_poincare hn Ω 2 (by norm_num) e a b he hab hs w
    exact (h₁.trans h₂).trans (mul_le_mul_of_nonneg_right (le_max_left _ K) (norm_nonneg _))
  · have h := (P102.U4.slab_norm_equivalence hn Ω 2 (by norm_num) e a b he hab hs w).2
    change ‖T u.val‖ ≤ (b - a + (n : ℝ)) * ‖P201.hGradient u.val‖ at h
    have hi := T.symm.toContinuousLinearMap.le_opNorm (T u.val)
    rw [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply] at hi
    have hb := hi.trans (mul_le_mul_of_nonneg_left h (norm_nonneg T.symm.toContinuousLinearMap))
    rw [← mul_assoc] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right (b - a) K) (norm_nonneg _))

theorem gradMap_apply {n : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Domain n} (u : H10 𝕜 Ω) :
    gradMap 𝕜 Ω u = P201.hGradient u.val :=
  P102.U4.SlabPoincareProof.sobolevGradientCLM_apply (P201.hToW 𝕜 Ω 1 u.val)

theorem gradientEquivalence : Spec.GradientEquivalence := by
  intro n hn 𝕜 inst Ω hΩ
  obtain ⟨C, hC, hb⟩ := poincare hn 𝕜 Ω hΩ
  have ha : AntilipschitzWith ⟨C, hC.le⟩ (gradMap 𝕜 Ω) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, gradMap_apply]
    exact (hb (u - v)).2
  have hc := ha.isClosed_range (gradMap 𝕜 Ω).uniformContinuous
  let E := (gradMap 𝕜 Ω).equivRange ha.injective hc
  have he (u : H10 𝕜 Ω) : (E u).val = P201.hGradient u.val := gradMap_apply u
  refine ⟨hc.completeSpace_coe, E, he, fun u => ?_, fun u v => ?_⟩
  · exact congrArg norm (he u)
  · exact congrArg₂ (inner 𝕜) (he v) (he u)

end FourVolumes.EQ01.GradientNorm
