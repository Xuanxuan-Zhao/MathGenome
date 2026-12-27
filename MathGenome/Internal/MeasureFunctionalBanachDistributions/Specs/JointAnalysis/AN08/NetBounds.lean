import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Specs.JointAnalysis.AN08

universe u v w

/-- AN08-C05-NET, extension of the two estimates from a net. -/
def netBounds : Prop :=
  ∀ {𝕜 : Type u} [RCLike 𝕜] {E : Type v} {F : Type w}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (T : E →ₗ[𝕜] F) {N : Set E} {δ a b : ℝ},
    0 < δ → δ < 1 →
    (∀ v ∈ N, ‖v‖ = 1) →
    (∀ x : E, ‖x‖ = 1 → ∃ v ∈ N, ‖x - v‖ ≤ δ) →
    (∀ v ∈ N, a ≤ ‖T v‖ ∧ ‖T v‖ ≤ b) →
    ∀ x : E, ‖x‖ = 1 →
      a - δ * b / (1 - δ) ≤ ‖T x‖ ∧ ‖T x‖ ≤ b / (1 - δ)

end Specs.JointAnalysis.AN08
