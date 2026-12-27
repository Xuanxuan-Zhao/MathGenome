import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.NetBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Linarith

namespace JointAnalysis.AN08

universe u v w

/-- Bounds on the images of a net extend to the whole unit sphere. -/
theorem netBounds {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →ₗ[𝕜] F) {N : Set E} {δ a b : ℝ}
    (hδ : 0 < δ) (h1 : δ < 1) (_hN : ∀ v ∈ N, ‖v‖ = 1)
    (cover : ∀ x : E, ‖x‖ = 1 → ∃ v ∈ N, ‖x - v‖ ≤ δ)
    (bounds : ∀ v ∈ N, a ≤ ‖T v‖ ∧ ‖T v‖ ≤ b)
    (x : E) (hx : ‖x‖ = 1) :
    a - δ * b / (1 - δ) ≤ ‖T x‖ ∧ ‖T x‖ ≤ b / (1 - δ) := by
  let L : E →L[𝕜] F := T.toContinuousLinearMap
  have approx (y : E) (hy : ‖y‖ = 1) :
      a - δ * ‖L‖ ≤ ‖L y‖ ∧ ‖L y‖ ≤ b + δ * ‖L‖ := by
    obtain ⟨v, hv, hd⟩ := cover y hy
    have hb : a ≤ ‖L v‖ ∧ ‖L v‖ ≤ b := bounds v hv
    have he : |‖L y‖ - ‖L v‖| ≤ δ * ‖L‖ := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [← map_sub, mul_comm δ]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    rcases abs_le.mp he with ⟨hlo, hhi⟩
    constructor <;> linarith
  have hC := (norm_nonneg _).trans (approx x hx).2
  have hop : ‖L‖ ≤ b + δ * ‖L‖ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hC fun y hy => (approx y hy).2
  have hu : ‖L‖ ≤ b / (1 - δ) := by
    apply (le_div_iff₀ (sub_pos.mpr h1)).2
    linarith
  constructor
  · rw [mul_div_assoc]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hu hδ.le) a).trans (approx x hx).1
  · exact (L.le_opNorm x).trans (by rwa [hx, mul_one])

end JointAnalysis.AN08
