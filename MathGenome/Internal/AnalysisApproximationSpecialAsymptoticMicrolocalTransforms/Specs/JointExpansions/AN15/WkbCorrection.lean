import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.LinearIVP
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

namespace JointExpansions.AN15.ODE
open Set

/-- Forced WKB correction with constants uniform in both roots and the forcing. -/
def WkbCorrection : Prop :=
  ∀ {S : ℝ}, 0 < S → ∀ R : ℝ → ℂ, ContinuousOn R (Icc 0 S) →
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ (σ z : ℂ), (σ = 1 ∨ σ = -1) → z ^ 2 = σ →
    ∀ h : ℝ, 0 < h → h < δ →
    let E := fun s : ℝ => ‖Complex.exp (z * s / h)‖
    ∀ (M : ℝ) (F : ℝ → ℂ), ContinuousOn F (Icc 0 S) →
      (∀ s ∈ Icc 0 S, ‖F s‖ ≤ M * E s) →
      ∃ D V : ℝ → ℂ,
        D (if z = -1 then S else 0) = 0 ∧ V (if z = -1 then S else 0) = 0 ∧
        C1OnInterval 0 S D V ∧
        C1OnInterval 0 S V (fun s => (σ / (h : ℂ)^2 + R s) * D s + F s) ∧
        ∀ s ∈ Icc 0 S, ‖D s‖ + h * ‖V s‖ ≤ C * h * M * E s

end JointExpansions.AN15.ODE
