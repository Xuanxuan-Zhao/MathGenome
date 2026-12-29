import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Linear
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ACCurves
import Mathlib.MeasureTheory.Function.LocallyIntegrable

open Set MeasureTheory
open scoped Matrix Matrix.Norms.Elementwise
namespace FourVolumes.EQ02.LinearACGlobal.Spec

/-- Relative local integrability includes any endpoints belonging to I. -/
def globalIVP : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) 𝕂} {b : ℝ → Fin n → 𝕂},
    SolutionInterval I → LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I → LocallyIntegrableOn b I →
    ∀ s ∈ I, ∀ ξ : Fin n → 𝕂,
      ∃ x, ACIVP univ (fun t u => A t *ᵥ u + b t) I x s ξ ∧
        ∀ y, ACIVP univ (fun t u => A t *ᵥ u + b t) I y s ξ → EqOn y x I

/-- Transport the chosen column norm along e, using its induced operator norm. -/
def segmentBound : Prop :=
  ∀ {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : Set ℝ}
    {A : ℝ → Matrix (Fin n) (Fin n) 𝕂} {b x : ℝ → Fin n → 𝕂},
    LocallyIntegrableOn (fun t => Matrix.of.symm (A t)) I → LocallyIntegrableOn b I →
    ACSolution univ (fun t u => A t *ᵥ u + b t) I x →
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (e : (Fin n → 𝕂) ≃L[ℝ] E), ∀ s ∈ I, ∀ t ∈ I,
    ‖e (x t)‖ ≤ (‖e (x s)‖ + ∫ r in uIcc s t, ‖e (b r)‖) *
      Real.exp (∫ r in uIcc s t, operatorNormIn e (A r))

end FourVolumes.EQ02.LinearACGlobal.Spec
