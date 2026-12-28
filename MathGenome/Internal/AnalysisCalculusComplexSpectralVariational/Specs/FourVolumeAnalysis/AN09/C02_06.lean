import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace FourVolumeAnalysis.AN09.C02_06.Spec

/-- The Banach transpose sends f to f.comp T. -/
def solvable : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [CompleteSpace X] (K : X →L[𝕜] X), IsCompactOperator K →
    ∀ a : 𝕜, a ≠ 0 → ∀ y : X,
      let T := a • (1 : X →L[𝕜] X) - K
      (∃ x, T x = y) ↔ ∀ f : StrongDual 𝕜 X, f.comp T = 0 → f y = 0

def solutions : Prop :=
  ∀ {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (K : X →L[𝕜] X) (a : 𝕜) (y x₀ : X),
      let T := a • (1 : X →L[𝕜] X) - K
      T x₀ = y → {x | T x = y} = (fun z => x₀ + z) '' (T.ker : Set X)

def hilbertSolvable : Prop :=
  ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H), IsCompactOperator K →
    ∀ a : ℂ, a ≠ 0 → ∀ y : H,
      (∃ x, (a • (1 : H →L[ℂ] H) - K) x = y) ↔
        y ∈ (star a • (1 : H →L[ℂ] H) - ContinuousLinearMap.adjoint K).kerᗮ

end FourVolumeAnalysis.AN09.C02_06.Spec
