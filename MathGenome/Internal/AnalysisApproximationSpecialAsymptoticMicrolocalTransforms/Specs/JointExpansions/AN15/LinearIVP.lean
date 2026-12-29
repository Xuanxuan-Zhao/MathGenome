import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.ODEData
import Mathlib.Analysis.Normed.Module.RCLike.Basic

namespace JointExpansions.AN15.ODE
open Set
universe u

def LinearIVP : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕂 E] [IsScalarTower ℝ 𝕂 E]
    [FiniteDimensional ℝ E] {l r s : ℝ}, l < r → s ∈ Icc l r →
    ∀ (A : ℝ → E →L[𝕂] E) (b : ℝ → E) (x₀ : E),
    ContinuousOn A (Icc l r) → ContinuousOn b (Icc l r) →
    ∃ x, SolvesIVP l r s (fun t z => A t z + b t) x₀ x ∧
      ∀ y, SolvesIVP l r s (fun t z => A t z + b t) x₀ y → EqOn y x (Icc l r)

def SecondOrderIVP : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] [FiniteDimensional ℝ 𝕂] {l r s : ℝ}, l < r → s ∈ Icc l r →
    ∀ (p q f : ℝ → 𝕂) (u₀ v₀ : 𝕂),
    ContinuousOn p (Icc l r) → ContinuousOn q (Icc l r) → ContinuousOn f (Icc l r) →
    let F := fun t (z : 𝕂 × 𝕂) => (z.2, p t * z.1 + q t * z.2 + f t)
    ∃ x, SolvesIVP l r s F (u₀, v₀) x ∧
      ∀ y, SolvesIVP l r s F (u₀, v₀) y → EqOn y x (Icc l r)

end JointExpansions.AN15.ODE
