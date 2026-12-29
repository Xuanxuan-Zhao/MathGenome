import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Best
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Specs.JointExpansions.AN13

universe u v

noncomputable section

def subspaceErrorType := ∀ {𝕂 : Type u} [RCLike 𝕂] {X : Type v}
  [NormedAddCommGroup X] [NormedSpace 𝕂 X], Set X → Submodule 𝕂 X → ℝ

def kolmogorovWidthType := ∀ (𝕂 : Type u) [RCLike 𝕂] {X : Type v}
  [NormedAddCommGroup X] [NormedSpace 𝕂 X], Set X → ℕ → ℝ

def IsWeakGreedyType := ∀ {𝕂 : Type u} [RCLike 𝕂] {X : Type v}
  [NormedAddCommGroup X] [NormedSpace 𝕂 X] [CompleteSpace X],
  Set X → ℝ → (ℕ → Submodule 𝕂 X) → (ℕ → X) → Prop

variable {𝕂 : Type u} [RCLike 𝕂] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕂 X]

def subspaceError (F : Set X) (V : Submodule 𝕂 X) : ℝ :=
  ⨆ f : F, Metric.infDist (f : X) (V : Set X)

variable (𝕂) in
def kolmogorovWidth (F : Set X) (n : ℕ) : ℝ :=
  ⨅ V : {V : Submodule 𝕂 X // FiniteDimensional 𝕂 V ∧ Module.finrank 𝕂 V ≤ n},
    subspaceError F V.val

def IsWeakGreedy [CompleteSpace X] (F : Set X) (γ : ℝ)
    (V : ℕ → Submodule 𝕂 X) (f : ℕ → X) : Prop :=
  F.Nonempty ∧ IsCompact F ∧ 0 < γ ∧ γ ≤ 1 ∧ V 0 = ⊥ ∧
    ∀ j, (0 < subspaceError F (V j) →
      f j ∈ F ∧ γ * subspaceError F (V j) ≤ Metric.infDist (f j) (V j : Set X) ∧
      V (j + 1) = V j ⊔ Submodule.span 𝕂 {f j}) ∧
      (subspaceError F (V j) = 0 → V (j + 1) = V j)

def kolmogorovWidth_zero : Prop :=
  ∀ (K : Type u) [RCLike K] {E : Type v} [NormedAddCommGroup E] [NormedSpace K E]
    (F : Set E), kolmogorovWidth K F 0 = ⨆ f : F, ‖(f : E)‖

end
end Specs.JointExpansions.AN13
