import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BalancedColour
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace ArithmeticShiftLaws.SlopeLinearity.Specs

open BalancedColour.Specs
open MeasureTheory Set
open scoped ENNReal BigOperators

/-- Many time parameters with bounded phase distance in one balanced colour
give a single bounded slope with bounded clipped-square residual mass. -/
def slopeLinearityStatement : Prop :=
  ∀ (d k : ℕ) (α R m T C : ℝ),
    0 < d → 0 < k → 0 < α → α < 1 / 4 → 0 < m →
    ∀ (A : ℝ) (K : ℝ → ℝ),
      ∃ B : ℝ, 0 < B ∧ ∃ N₀ : ℕ, 2 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
        ∀ (D : Finset ℕ), (∀ p ∈ D, p.Prime ∧ p ≤ N) →
        (∑ p ∈ D, (1 : ℝ) / p) ≤ R →
        ∀ (a : primePool N α D → Fin d → ℝ)
          (colour : primePool N α D → Fin k),
          IsBalanced a colour A K →
          ∀ (i : Fin k) (y : primePool N α D → ℝ) (E : Set ℝ),
            MeasurableSet E → E ⊆ Icc (-1) 1 → ENNReal.ofReal m ≤ volume E →
            (∀ t ∈ E, ∃ v : ℝ, |v| ≤ T ∧ colourDistance colour i y t v ≤ C) →
            ∃ c : ℝ, |c| ≤ B ∧
              (∑ p ∈ Finset.univ.filter (fun p : primePool N α D => colour p = i),
                min 1 (|y p - c * Real.log (p.val : ℝ)| ^ 2) / (p.val : ℝ)) ≤ B

end ArithmeticShiftLaws.SlopeLinearity.Specs
