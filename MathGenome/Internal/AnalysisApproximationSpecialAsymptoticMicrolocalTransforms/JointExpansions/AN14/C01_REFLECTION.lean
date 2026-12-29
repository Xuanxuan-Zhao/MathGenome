import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_REFLECTION
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_BETA
import Mathlib.Analysis.Analytic.Uniqueness

open Complex Filter Set
open scoped Topology Real
namespace JointExpansions.AN14

theorem Gamma_reflection :
  Meromorphic (fun z : ℂ => Gamma z * Gamma (1 - z)) ∧
  Meromorphic (fun z : ℂ => π / sin (π * z)) ∧
  ∀ a : ℂ, ∀ᶠ z in 𝓝[≠] a, Gamma z * Gamma (1 - z) = π / sin (π * z) := by
  have h : Meromorphic (fun z : ℂ => π / sin (π * z)) := by
    intro z
    apply MeromorphicAt.div
    · exact analyticAt_const.meromorphicAt
    · apply AnalyticAt.meromorphicAt
      exact (differentiable_sin.comp (differentiable_const _ |>.mul differentiable_id)).analyticAt z
  refine ⟨?_, h, fun _ => Eventually.of_forall Gamma_mul_Gamma_one_sub⟩
  rw [show (fun z : ℂ => Gamma z * Gamma (1 - z)) = (fun z : ℂ => π / sin (π * z))
    from funext Gamma_mul_Gamma_one_sub]
  exact h

theorem Gamma_reciprocal :
  (∀ z : ℂ, (∀ n : ℕ, z ≠ -(n : ℂ)) → Gamma z ≠ 0) ∧
  Differentiable ℂ (fun z : ℂ => (Gamma z)⁻¹) ∧
  (∀ z : ℂ, (Gamma z)⁻¹ = 0 ↔ ∃ n : ℕ, z = -(n : ℂ)) ∧
  ∀ n : ℕ, meromorphicOrderAt (fun z : ℂ => (Gamma z)⁻¹) (-(n : ℂ)) = 1 := by
  refine ⟨fun _ h => Gamma_ne_zero h, differentiable_one_div_Gamma, fun z => ?_, fun n => ?_⟩
  · rw [inv_eq_zero, Gamma_eq_zero_iff]
  · change meromorphicOrderAt (Gamma⁻¹) _ = _
    rw [meromorphicOrderAt_inv, (Gamma_simplePole n).1, neg_neg]

theorem beta_continuation :
  (∀ a b : ℂ, 0 < a.re → 0 < b.re →
    betaIntegral a b = Gamma a * Gamma b / Gamma (a + b)) ∧
  ∃ f g : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ f univ ∧ AnalyticOnNhd ℂ g univ ∧
    (∀ p, ∃ᶠ q in 𝓝 p, g q ≠ 0) ∧
    (∀ p, 0 < p.1.re → 0 < p.2.re → g p ≠ 0) ∧
    ∀ p, Gamma p.1 * Gamma p.2 / Gamma (p.1 + p.2) = f p / g p := by
  let r := fun z : ℂ => (Gamma z)⁻¹
  let g := fun p : ℂ × ℂ => r p.1 * r p.2
  have hr : ∀ z, AnalyticAt ℂ r z := fun z => differentiable_one_div_Gamma.analyticAt z
  have h₁ : ∀ p, AnalyticAt ℂ (@Prod.fst ℂ ℂ) p := (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt
  have h₂ : ∀ p, AnalyticAt ℂ (@Prod.snd ℂ ℂ) p := (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt
  have hg : AnalyticOnNhd ℂ g univ := fun p _ =>
    ((hr p.1).comp (h₁ p)).mul ((hr p.2).comp (h₂ p))
  refine ⟨betaIntegral_eq_Gamma_mul_div, fun p => r (p.1 + p.2), g, ?_, hg, ?_, ?_, ?_⟩
  · exact fun p _ => (hr (p.1 + p.2)).comp (f := fun q : ℂ × ℂ => q.1 + q.2)
      ((h₁ p).add (h₂ p))
  · intro p
    by_contra h
    have he : g =ᶠ[𝓝 p] (fun _ => 0) := by
      exact (not_frequently.mp h).mono fun _ hq => not_not.mp hq
    have hz := hg.eq_of_eventuallyEq (fun _ _ => analyticAt_const) he
    have hv := congrFun hz (1, 1)
    simp [g, r] at hv
  · exact fun p ha hb => mul_ne_zero (inv_ne_zero (Gamma_ne_zero_of_re_pos ha))
      (inv_ne_zero (Gamma_ne_zero_of_re_pos hb))
  · intro p
    simp only [g, r, div_eq_mul_inv, mul_inv, inv_inv]
    exact mul_comm _ _

end JointExpansions.AN14
