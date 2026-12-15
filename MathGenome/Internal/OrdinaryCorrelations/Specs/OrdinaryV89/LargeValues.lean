import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

open Filter MeasureTheory
open scoped Topology
open LocalUniformity.GramSpec (kappa largeValueSet)

namespace OrdinaryV89.LargeValuesSpec

/-- The large-value mass bound in (massmesh) and the aggregate measure bound
at the adopted width. The nonnegative squared norm is integrated against
Lebesgue measure. Both bounds are uniform over the coefficient vector and
all four endpoint conventions. -/
def largeValuesStatement : Prop :=
  ∀ Φ : ℝ → ℝ, GramCutoff Φ →
  ∀ A₁ a B : ℝ, 100 ≤ A₁ → 0 < a → a ≤ A₁ → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧
      ∀ (T V : ℝ → ℝ) (q : ℝ → ℕ),
        (∀ᶠ N in atTop, 2 ≤ T N ∧ 0 ≤ V N ∧ 0 < q N ∧
          (q N : ℝ) ≤ N ^ B ∧ V N ≤ N ^ B) →
        Tendsto (fun N => kappa delta0 N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
        ∀ᶠ N in atTop, ∀ (l r : Bool) (c : ℕ → ℂ),
          (∀ p ∈ primeBand (T N) l r, ‖c p‖ ≤ 1) →
          (∑' χ : DirichletCharacter ℂ (q N),
            ∫⁻ t in largeValueSet (T N) (V N) (Real.log N) a l r c χ,
              ENNReal.ofReal (‖LocalUniformity.GramSpec.bandSum (T N) l r c χ t‖ ^ 2)) ≤
            ENNReal.ofReal (C * ((primeBand (T N) l r).card : ℝ) ^ 2) ∧
          (∑' χ : DirichletCharacter ℂ (q N),
            volume (largeValueSet (T N) (V N) (Real.log N) a l r c χ)) ≤
            ENNReal.ofReal (C * Real.log N ^ (2 * a))

/-- The measure conclusion in `GramSpec.largeValueMeasureStatement` at `delta0`. -/
def largeValueMeasureStatement : Prop :=
  ∀ Φ : ℝ → ℝ, GramCutoff Φ →
  ∀ A₁ a B : ℝ, 100 ≤ A₁ → 0 < a → a ≤ A₁ → 0 ≤ B →
    ∃ C : ℝ, 0 < C ∧
      ∀ (T V : ℝ → ℝ) (q : ℝ → ℕ),
        (∀ᶠ N in atTop, 2 ≤ T N ∧ 0 ≤ V N ∧ 0 < q N ∧
          (q N : ℝ) ≤ N ^ B ∧ V N ≤ N ^ B) →
        Tendsto (fun N => kappa delta0 N (T N) * Real.log N ^ (2 * A₁)) atTop (𝓝 0) →
        ∀ᶠ N in atTop, ∀ (l r : Bool) (c : ℕ → ℂ),
          (∀ p ∈ primeBand (T N) l r, ‖c p‖ ≤ 1) →
          (∑' χ : DirichletCharacter ℂ (q N),
            volume (largeValueSet (T N) (V N) (Real.log N) a l r c χ)) ≤
            ENNReal.ofReal (C * Real.log N ^ (2 * a))

end OrdinaryV89.LargeValuesSpec
