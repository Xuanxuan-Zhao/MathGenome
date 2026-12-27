import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C02_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.RotundDefinitions
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SmoothnessDefinitions
import Batteries.Tactic.OpenPrivate

namespace JointAnalysis.AN08.Moduli
open ExpandedFA.P1 Filter
open scoped Topology
open private ball_values_bddAbove from MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.SmoothnessDefinitions
universe u v
noncomputable section

abbrev delta : RotundDefinitions.Spec.ModulusType.{u,v} :=
  RotundDefinitions.modulusConvexity
abbrev rho : SmoothnessDefinitions.Spec.ModulusType.{u,v} :=
  SmoothnessDefinitions.modulusOfSmoothness
abbrev UniformlyConvex : C14UniformConvexity.Spec.UniformlyConvexType.{u,v} :=
  C14UniformConvexity.UniformlyConvex
abbrev UniformlySmooth : SmoothnessDefinitions.Spec.UniformlySmoothType.{u,v} :=
  SmoothnessDefinitions.UniformlySmooth

variable (𝕜 : Type u) (E : Type v) [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E]

theorem convexity_ball [Nontrivial E] (ε : ℝ) (h : 0 ≤ ε) (h₂ : ε ≤ 2) :
    delta 𝕜 E ε = sInf (RotundDefinitions.convexityDeficits 𝕜 E ε) := by
  rcases h.eq_or_lt with rfl | hp
  · rw [delta, RotundDefinitions.modulusConvexity_zero]
    let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
    obtain ⟨x, hx⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 from zero_le_one)
    have hz : (0 : ℝ) ∈ RotundDefinitions.convexityDeficits 𝕜 E 0 := by
      refine ⟨x, x, hx.le, hx.le, norm_nonneg _, ?_⟩
      rw [C14UniformConvexity.norm_midpoint_eq_half, ← two_smul ℝ x, norm_smul, hx]
      norm_num
    refine le_antisymm (le_csInf ⟨0, hz⟩ ?_)
      (csInf_le (RotundDefinitions.convexityDeficits_bddBelow 𝕜 E 0) hz)
    rintro d ⟨a, b, ha, hb, _, rfl⟩
    rw [C14UniformConvexity.norm_midpoint_eq_half]
    linarith [norm_add_le a b]
  · exact RotundDefinitions.modulusConvexity_eq_inf 𝕜 E ε hp h₂

theorem smoothness_ball [Nontrivial E] (t : ℝ) (_ht : 0 ≤ t) :
    rho 𝕜 E t =
      sSup {r : ℝ | ∃ x y : E, ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        r = (‖x + (t : 𝕜) • y‖ + ‖x - (t : 𝕜) • y‖) / 2 - 1} := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  obtain ⟨x, hx⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 from zero_le_one)
  refine max_eq_right (le_csSup (ball_values_bddAbove 𝕜 E t) ?_)
  exact ⟨x, 0, hx.le, by simp, by norm_num [hx]⟩

theorem convexity_pos : UniformlyConvex 𝕜 E ↔
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 → 0 < delta 𝕜 E ε :=
  RotundDefinitions.uniformlyConvex_iff_modulus_pos 𝕜 E

theorem native_convexity_pos : UniformConvexSpace E ↔
    ∀ ε : ℝ, 0 < ε → ε ≤ 2 → 0 < delta 𝕜 E ε :=
  (C14UniformConvexity.native_iff_uniformlyConvex 𝕜 E).trans (convexity_pos 𝕜 E)

theorem smoothness_limit : UniformlySmooth 𝕜 E ↔
    Tendsto (fun t : ℝ => rho 𝕜 E t / t) (𝓝[>] 0) (𝓝 0) := Iff.rfl

theorem zero_space [Subsingleton E] :
    UniformlyConvex 𝕜 E ∧ UniformlySmooth 𝕜 E ∧ ∀ t : ℝ, rho 𝕜 E t = 0 :=
  ⟨C14UniformConvexity.uniformlyConvex_of_subsingleton 𝕜 E,
    SmoothnessDefinitions.uniformlySmooth_zero_space 𝕜 E,
    SmoothnessDefinitions.modulus_zero_space 𝕜 E⟩

end
end JointAnalysis.AN08.Moduli
