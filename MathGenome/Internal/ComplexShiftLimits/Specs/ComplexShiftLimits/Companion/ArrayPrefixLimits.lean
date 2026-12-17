import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayRecords

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.ArrayPrefixLimitsSpec

open OrdinaryV89 (ArithmeticSequence OneBounded ProfiniteInt)
open OrdinaryV89.AffineRecords (Record time phaseLaw)
open OrdinaryV89.AffineMarginalsSpec (project marginalLaw)

/-- The time, residue and phase projections do not depend on the disk readings. -/
def finiteProjectionStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j)) (N t : ℝ),
    (ArrayRecordsSpec.finiteLaw α v hv N t).map project =
      (OrdinaryV89.AffineRecords.finiteLaw (ArrayRecordsSpec.multiplierFactors hk α) N t).map project

/-- A single subsequence works for the entire array at every positive real prefix scale. -/
def extractionStatement : Prop :=
  ∀ {k : ℕ} (_hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (hv : ∀ l j, OneBounded (v l j))
    (N : ℕ → ℕ), (∀ l, 0 < N l) → Tendsto N atTop atTop →
    ∃ (φ : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)), StrictMono φ ∧
      ArrayRecordsSpec.PrefixLimits α (v ∘ φ) (fun l j => hv (φ l) j) (N ∘ φ) M

/-- Reading the time in its original real coordinate yields the product prefix marginal. -/
def realTimeMarginalStatement : Prop :=
  ∀ {k : ℕ} {t : ℝ} (μ : Measure (Record k)),
    μ.map project = marginalLaw k t →
    μ.map (fun y => (time y, y.2.1, y.2.2.1)) =
      (ProbabilityTheory.cond (volume : Measure ℝ) (Set.Ioc 0 t)).prod
        (ProfiniteInt.haar.prod (phaseLaw k))

end ComplexShiftLimits.Companion.ArrayPrefixLimitsSpec
