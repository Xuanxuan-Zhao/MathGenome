import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Ginv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open MeasureTheory Set

namespace LocalUniformity.GshortSpec

noncomputable section

/-- The short interval kernel with angular frequency. -/
def shortKernel (z h t : ℝ) : ℂ :=
  ∫ s in z..z + h, Complex.exp ((t : ℂ) * (Real.log s : ℂ) * Complex.I)

def shortKernelType := ℝ → ℝ → ℝ → ℂ

/-- The square estimate on a fixed positive multiplicative range. -/
def shortEnergyOnStatement : Prop :=
  ∀ a d : ℝ, 0 < a → a ≤ d →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X h U V : ℝ) (b : ℝ → ℂ),
      1 ≤ h → h ≤ X → 0 ≤ U → 0 ≤ V → HasCompactSupport b → MemLp b 2 →
      (∀ T : ℝ, X / h ≤ T → (∫ t in Icc (-T) T, ‖b t‖ ^ 2) ≤ U + T * V) →
      X⁻¹ * (∫ z in (a * X)..(d * X), ‖∫ t : ℝ, b t * shortKernel z h t‖ ^ 2)
        ≤ C * (h ^ 2 * U + X * h * V)

/-- The square estimate on the dyadic range of Appendix G. -/
def shortEnergyStatement : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (X h U V : ℝ) (b : ℝ → ℂ),
    1 ≤ h → h ≤ X → 0 ≤ U → 0 ≤ V → HasCompactSupport b → MemLp b 2 →
    (∀ T : ℝ, X / h ≤ T → (∫ t in Icc (-T) T, ‖b t‖ ^ 2) ≤ U + T * V) →
    X⁻¹ * (∫ z in X..2 * X, ‖∫ t : ℝ, b t * shortKernel z h t‖ ^ 2)
      ≤ C * (h ^ 2 * U + X * h * V)

end

end LocalUniformity.GshortSpec
