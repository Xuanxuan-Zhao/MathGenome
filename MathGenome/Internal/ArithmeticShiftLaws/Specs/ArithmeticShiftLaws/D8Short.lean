import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData

open MeasureTheory
open OrdinaryV89 (K)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.CodingModelSpec (Cutoff)

namespace ArithmeticShiftLaws.D8ShortSpec

/-- The expected (2^s)-th power on the projected first-site window of
length (n) is controlled by the expected norm on the original first-site
window of length (m), at the same positive cutoff. Both windows start at zero. -/
def shortWindowsStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle)
      (A : DAffineDataSpec.Model v) (t : Cutoff) (m n : ℕ), 1 ≤ m → m ≤ n →
      let first : Fin k := ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) v.two_le⟩
      A.prefixModel.toPrefixData.expectation t
        (fun y => ACubeDataSpec.blockGowersValue s n
          (fun i => DAffineDataSpec.shiftedProjectedReading e A first i y) ^
            (2 ^ s : ℕ)) ≤
      C * (A.prefixModel.toPrefixData.expectation t
        (fun y => ACubeDataSpec.blockGowersValue s m
          (fun i => DAffineDataSpec.shiftedReading e A first i y)) +
        (m : ℝ) / (n : ℝ))

end ArithmeticShiftLaws.D8ShortSpec
