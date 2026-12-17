import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.AffineData
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Approximation

open Filter
open scoped Topology

namespace ComplexShiftLimits.StrongExclusionSpec

/-- Equation (strong), using the infimum of the phase distance over the
frequency interval at each cutoff. -/
def StronglyAperiodic (F : ShiftSpec.Phase) : Prop :=
  ∀ χ : ResidueSpec.ModelCharacter,
    Tendsto (fun N : ℕ => sInf ((fun t =>
      AffineDataSpec.affineDistance N (fun n => (F (n : ℕ) : ℂ)) χ t) ''
        {t : ℝ | |t| ≤ (N : ℝ)})) atTop atTop

abbrev StronglyAperiodicType := type_of% StronglyAperiodic

/-- The strong condition is equivalent to exclusion of a polynomial-height
approximation on every sequence of cutoffs tending to infinity. -/
def strongExclusionStatement : Prop :=
  ∀ F : ShiftSpec.Phase, StronglyAperiodic F ↔
    ∀ N : ℕ → ShiftSpec.Positive,
      ¬ ApproximationSpec.HasFixedCharacterApproximation F N

/-- The exclusion applies also to varying characters of bounded conductor,
as in the correlation inverse theorem. -/
def strongExclusionBoundedConductorStatement : Prop :=
  ∀ (F : ShiftSpec.Phase) (N : ℕ → ShiftSpec.Positive)
    (χ : ℕ → ResidueSpec.ModelCharacter) (t : ℕ → ℝ) (C : ℝ),
    StronglyAperiodic F →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ¬ (∀ᶠ j in atTop, ((χ j).character.conductor : ℝ) ≤ C ∧
      ShiftSpec.delta (N j : ℕ) F (ResidueSpec.characterStar (χ j) * ShiftSpec.twist (t j)) ≤ C ∧
      |t j| ≤ ((N j : ℕ) : ℝ) ^ C)

end ComplexShiftLimits.StrongExclusionSpec
