import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayProjection

namespace ComplexShiftLimits.Companion.ProjectedWindowsSpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.CodingModelSpec (Cutoff)
open CubeWindowsSpec (blockGowersValue)
open ArrayProjectionSpec (shiftedReading shiftedProjectedReading)

/-- Companion C20.2, with the same estimate for any chosen site.
The windows start at offset zero, and the constant depends only on the cube order. -/
def shortWindowsStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (t : Cutoff)
      (j : Fin k) (m n : ℕ), 1 ≤ m → m ≤ n →
      A.prefixModel.toPrefixData.expectation t
        (fun y => blockGowersValue s n (fun i => shiftedProjectedReading e A j i y) ^
          (2 ^ s : ℕ)) ≤
      C * (A.prefixModel.toPrefixData.expectation t
        (fun y => blockGowersValue s m (fun i => shiftedReading e A j i y)) +
        (m : ℝ) / (n : ℝ))

end ComplexShiftLimits.Companion.ProjectedWindowsSpec
