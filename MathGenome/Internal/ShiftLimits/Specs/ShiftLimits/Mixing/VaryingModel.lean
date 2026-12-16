import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingRecords

open Filter MeasureTheory
open scoped Topology

namespace ShiftLimits.VaryingModelSpec

open OrdinaryV89 OrdinaryV89.AffineRecords
open OrdinaryV89.AffineModelSpec (compactLaw)
open OrdinaryV89.CodingModelSpec (Cutoff uniformPrefix)
open VaryingRecordsSpec (factorsOfPhases Model PrefixLimits Realizes)

/-- Realize varying rows on one affine model using the same subsequence for
every positive real cutoff. -/
def realizationStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (v : ℕ → Fin k → Phase) (N : ℕ → ℕ),
    (∀ l, 0 < N l) → Tendsto N atTop atTop →
    (∀ j, Phase.PrimeConvergence (fun l => v l j)) →
    ∃ (φ : ℕ → ℕ) (M : ℝ → ProbabilityMeasure (Record k)) (A : Model k hk),
      StrictMono φ ∧
      PrefixLimits (fun l => factorsOfPhases hk (v (φ l))) (N ∘ φ) M ∧
      Realizes A (fun l => factorsOfPhases hk (v (φ l))) (N ∘ φ) ∧
      (∀ t : Cutoff, compactLaw A t = (M t.val : Measure (Record k))) ∧
      ∀ t : Cutoff,
        (A.prefixModel.M t).map
          (fun y => (A.prefixModel.u y, A.prefixModel.z y, y.val.2.2.1)) =
          (uniformPrefix t).prod (ProfiniteInt.haar.prod (phaseLaw k))

/-- The independent circle coordinates are fixed by the limiting actions. -/
def phasesFixedStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk) (y : PositiveRecord k),
    (A.prefixModel.S y).val.2.2.1 = y.val.2.2.1 ∧
    ∀ c : ℕ+, (A.prefixModel.D c y).val.2.2.1 = y.val.2.2.1

/-- Central readings are invariant under all dilations on a common set of full measure. -/
def centralReadingStatement : Prop :=
  ∀ {k : ℕ} {hk : 2 ≤ k} (A : Model k hk),
    ∀ᵐ y ∂A.prefixModel.toPrefixData.reference,
      ∀ (j : Fin k) (c : ℕ+),
        centralReading j (A.prefixModel.D c y).val = centralReading j y.val

end ShiftLimits.VaryingModelSpec
