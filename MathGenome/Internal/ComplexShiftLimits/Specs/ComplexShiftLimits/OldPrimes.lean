import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PrimeFlow
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Residues
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial

open Filter
open scoped BigOperators Topology

namespace ComplexShiftLimits.OldPrimesSpec

noncomputable section

/-- The weighted cost of changing the already prescribed prime values. -/
def discrepancy (B : ℕ) (old ideal : ℕ → Circle) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 B).filter Nat.Prime,
    ‖(old p : ℂ) - (ideal p : ℂ)‖ / ((p : ℝ) - 1)

/-- Start at the leading scale when its coefficient is nonzero, and strictly
between the two successive integer scales otherwise. -/
def targetTime (d : ShiftSpec.Positive) (β α : ℝ) (N : ShiftSpec.Positive) : ℝ :=
  if β = 0 then ((N : ℕ) : ℝ) ^ ((((d : ℕ) - 1 : ℕ) : ℝ) + α)
  else β * ((N : ℕ) : ℝ) ^ (d : ℕ)

abbrev discrepancyType := type_of% @discrepancy
abbrev targetTimeType := type_of% @targetTime

/-- The interval length depends only on the old cutoff and tolerance. -/
def fitOldValues : Prop :=
  ∀ (B : ℕ) (τ : ℝ), 0 < τ →
    ∃ L : ℝ, 0 < L ∧
      ∀ (old : ℕ → Circle) (χ : ResidueSpec.ModelCharacter)
        (w : ShiftSpec.Phase) (T : ℝ), ∃ t : ℝ,
          T - L < t ∧ t ≤ T ∧
            discrepancy B old (fun p => ResidueSpec.characterStar χ p * w p * ShiftSpec.twist t p) < τ

def boundedAdjustmentScale : Prop :=
  ∀ (d : ShiftSpec.Positive) (β α : ℝ), 0 < α → α < 1 →
    ∀ (N : ℕ → ShiftSpec.Positive) (t : ℕ → ℝ),
      Tendsto (fun j => (N j : ℕ)) atTop atTop →
      (∃ L : ℝ, ∀ j, |t j - targetTime d β α (N j)| ≤ L) →
      PolynomialSpec.HasPolynomialScale d β N t

/-- The ideal row may include arbitrary new marks. Agreement on the primes
between the old cutoff and the current cutoff is the only restriction on
the unprescribed prime values in this comparison. -/
def restorationCost : Prop :=
  ∀ (B : ℕ) (N : ShiftSpec.Positive) (actual ideal : ShiftSpec.Phase),
    (∀ p : ℕ, p.Prime → B < p → p ≤ (N : ℕ) → actual p = ideal p) →
    ∀ h : ℤ,
      (∑ n ∈ Finset.Icc 1 (N : ℕ),
        ‖(actual.circleExtend ((n : ℤ) + h) : ℂ) -
          (ideal.circleExtend ((n : ℤ) + h) : ℂ)‖) / ((N : ℕ) : ℝ) ≤
        discrepancy B actual ideal + 2 * (h.natAbs : ℝ) / ((N : ℕ) : ℝ)

/-- Every choice of the three blocks of prime data has a completely
multiplicative extension. When the blocks are used, the old cutoff is at
most the current cutoff. -/
def restorePrimeValues : Prop :=
  ∀ (B N : ℕ), B ≤ N →
    ∀ (old future : ℕ → Circle) (ideal : ShiftSpec.Phase),
      ∃ actual : ShiftSpec.Phase,
        (∀ p : ℕ, p.Prime → p ≤ B → actual p = old p) ∧
        (∀ p : ℕ, p.Prime → B < p → p ≤ N → actual p = ideal p) ∧
        (∀ p : ℕ, p.Prime → N < p → actual p = future p)

end
end ComplexShiftLimits.OldPrimesSpec
