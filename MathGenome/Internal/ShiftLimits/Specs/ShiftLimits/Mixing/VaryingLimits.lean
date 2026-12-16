import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingRecords

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.VaryingLimitsSpec

open OrdinaryV89.AffineRecords

/-- One common subsequence realizes the varying arithmetic prefixes at every
positive real cutoff. Each row carries its own factors and endpoint. -/
def weakLimitsStatement : Prop :=
  ∀ {k : ℕ} (v : ℕ → Factors k) (N : ℕ → ℕ),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    ∃ (φ : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)),
      StrictMono φ ∧ VaryingRecordsSpec.PrefixLimits (v ∘ φ) (N ∘ φ) M

end ShiftLimits.VaryingLimitsSpec
