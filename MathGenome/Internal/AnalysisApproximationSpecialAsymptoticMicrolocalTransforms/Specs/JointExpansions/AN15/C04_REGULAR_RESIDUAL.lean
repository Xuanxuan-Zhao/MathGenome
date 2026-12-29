import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.Continuation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace JointExpansions.AN15.ODE
open Set
universe u

/-- AN-15, Theorem 4.1. U is the relative open neighborhood of the closed tube. -/
def regularResidualExpected : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Ω : Set E) (T ρ L : ℝ) (v dv : ℝ → E) (U : Set (ℝ × E))
    (F : ℝ → E → E) (x₀ : E),
    IsOpen Ω → 0 < T → 0 < ρ → 0 ≤ L →
    C1OnInterval 0 T v dv → MapsTo v (Icc 0 T) Ω →
    closedTube T ρ v ⊆ U → U ⊆ Icc 0 T ×ˢ Ω → RelativeField T U F →
    (∀ t ∈ Icc 0 T, ∀ x y, ‖x - v t‖ ≤ ρ → ‖y - v t‖ ≤ ρ →
      ‖F t x - F t y‖ ≤ L * ‖x - y‖) →
    Real.exp (L*T) * (initialError x₀ v + ∫ s in (0 : ℝ)..T, ‖residual F v dv s‖) < ρ →
    ∃ x, SolvesIVP 0 T 0 F x₀ x ∧ MapsTo x (Icc 0 T) Ω ∧
      ∀ t ∈ Icc 0 T, ‖x t - v t‖ ≤ initialError x₀ v * Real.exp (L*t) +
        ∫ s in (0 : ℝ)..t, Real.exp (L*(t-s)) * ‖residual F v dv s‖

end JointExpansions.AN15.ODE
