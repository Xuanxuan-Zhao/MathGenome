import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Filter MeasureTheory
open scoped Topology
open LocalUniformity.GramSpec (primeBand bandSum largeValueSet)

namespace ShiftLimits.Analytic.LargeValuesSpec

/-- Equation (gramreq), written with the exponent of the adopted paper.
Multiplication by the reciprocal of the comparison function expresses little-o. -/
def GramSmall (A₁ : ℝ) (T : ℝ → ℝ) : Prop :=
  Tendsto (fun N : ℝ =>
    (Real.log N * (T N) ^ (-OrdinaryV89.rho0) +
      (T N) ^ (-(1 / 2 : ℝ)) * Real.log (2 * T N) ^ 2) *
      Real.log N ^ (2 * A₁)) atTop (𝓝 0)

/-- The sum of Lebesgue integrals in (massmesh), and the aggregate Lebesgue
measure bound on the same large-value sets. The two Boolean switches give all
four endpoint conventions for the prime band, with `true, false` giving `[T,2T)`. -/
def largeValuesStatement : Prop :=
  ∀ A₁ B : ℝ, 100 ≤ A₁ → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧
      ∀ (T V : ℝ → ℝ) (q : ℝ → ℕ),
        (∀ᶠ N in atTop, 0 < T N ∧ 0 ≤ V N ∧ 0 < q N ∧
          (q N : ℝ) ≤ N ^ B ∧ V N ≤ N ^ B) →
        GramSmall A₁ T →
        ∀ᶠ N in atTop, ∀ a : ℝ, 0 < a → a ≤ A₁ →
          ∀ (l r : Bool) (c : ℕ → ℂ),
            (∀ p ∈ primeBand (T N) l r, ‖c p‖ ≤ 1) →
            (∑' χ : DirichletCharacter ℂ (q N),
              ∫⁻ t in largeValueSet (T N) (V N) (Real.log N) a l r c χ,
                ENNReal.ofReal (‖bandSum (T N) l r c χ t‖ ^ 2)) ≤
              ENNReal.ofReal (C * ((primeBand (T N) l r).card : ℝ) ^ 2) ∧
            (∑' χ : DirichletCharacter ℂ (q N),
              volume (largeValueSet (T N) (V N) (Real.log N) a l r c χ)) ≤
              ENNReal.ofReal (C * Real.log N ^ (2 * a))

/-- The sufficient scale condition of Section 36.2 and the companion's
lifting argument. -/
def sufficientScaleStatement : Prop :=
  ∀ A₁ b : ℝ, 100 ≤ A₁ → max 1100 ((2 * A₁ + 3) / OrdinaryV89.rho0) < b →
    ∀ T : ℝ → ℝ, (∀ᶠ N in atTop, Real.log N ^ b ≤ T N) → GramSmall A₁ T

end ShiftLimits.Analytic.LargeValuesSpec
