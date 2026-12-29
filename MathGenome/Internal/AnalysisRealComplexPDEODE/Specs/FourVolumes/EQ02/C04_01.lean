import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear

open D13Unified FourVolumes.EQ02
open scoped Matrix.Norms.Operator

namespace Specs.FourVolumes.EQ02.C04_01

def initialValue : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (b : ℝ → Fin n → 𝕂)
    (s : ℝ) (ξ : Fin n → 𝕂), LinearSystemData I A b → s ∈ I.carrier →
    ∃ x, LinearIVP I A b x s ξ ∧ ∀ y, LinearIVP I A b y s ξ → Set.EqOn y x I.carrier

def evaluationEquiv : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} (I : TimeInterval)
    (A : ℝ → Matrix (Fin n) (Fin n) 𝕂) (s : I.carrier),
    I.carrier.Nontrivial → ContinuousOn A I.carrier →
    ∃ e : homogeneousSpace I A ≃ₗ[𝕂] (Fin n → 𝕂), e.toLinearMap = solutionEvaluation I A s

end Specs.FourVolumes.EQ02.C04_01
