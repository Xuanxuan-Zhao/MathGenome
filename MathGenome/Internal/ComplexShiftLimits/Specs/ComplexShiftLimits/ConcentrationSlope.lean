import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace ComplexShiftLimits.ConcentrationSlopeSpec

open MeasureTheory

/-- The squared phase mismatch through the prime cutoff `N`. -/
noncomputable def phaseFrequencyCost (a : ℕ → ℝ) (s v : ℝ) (N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
    ‖(Circle.exp (s * a p) : ℂ) - (ShiftSpec.twist v p : ℂ)‖ ^ 2 / (p : ℝ)

def frequencyUniquenessStatement : Prop :=
  ∀ (a : ℕ → ℝ) (s v w : ℝ),
    (∃ B : ℝ, ∀ N : ℕ, phaseFrequencyCost a s v N ≤ B) →
    (∃ B : ℝ, ∀ N : ℕ, phaseFrequencyCost a s w N ≤ B) →
    v = w

/-- A uniform mismatch bound on a positive-measure set of parameters forces
the finite-cost frequencies to be precisely `v = c * s`. The coefficients
after subtracting `c * log p` have summable truncated squared size. -/
def concentrationSlopeStatement : Prop :=
  ∀ (a : ℕ → ℝ) (E : Set ℝ) (C : ℝ), Bornology.IsBounded E →
    MeasurableSet E → 0 < volume E →
    (∀ s ∈ E, ∃ v : ℝ, |v| ≤ C ∧ ∀ N : ℕ, phaseFrequencyCost a s v N ≤ C) →
    ∃ c : ℝ,
      (∀ s v : ℝ, (∃ B : ℝ, ∀ N : ℕ, phaseFrequencyCost a s v N ≤ B) ↔
        v = c * s) ∧
      Summable (fun p : {p : ℕ // Nat.Prime p} =>
        min 1 (|a p - c * Real.log (p : ℕ)| ^ 2) / ((p : ℕ) : ℝ))

end ComplexShiftLimits.ConcentrationSlopeSpec
