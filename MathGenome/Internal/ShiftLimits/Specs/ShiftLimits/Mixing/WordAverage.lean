import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open OrdinaryV89
open LocalUniformity (finiteAverage)
open Finset

namespace ShiftLimits.Mixing.WordAverageSpec

/-- A word is given by its values at the integer indices `0, …, m - 1`.
The values of its representative outside those indices are immaterial. -/
def wordMeanBound : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 0 < m → ∀ v : IntegerSequence,
      ‖finiteAverage (range m) (fun i => v (i : ℤ))‖ ≤ C * blockGowers s m v

/-- Start the words at the `n` consecutive integers beginning at `a`.
The pointwise bound runs through the last letter `a + n + m - 2`, even when
that letter comes after the last start. -/
def intervalMeanBound : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℤ) (n m : ℕ), 0 < n → 0 < m → ∀ (f : IntegerSequence) (B : ℝ),
      0 ≤ B →
      (∀ k ∈ range (n + m - 1), ‖f (a + (k : ℤ))‖ ≤ B) →
      ‖finiteAverage (range n) (fun i => f (a + (i : ℤ)))‖ ≤
        C * finiteAverage (range n) (fun i =>
          blockGowers s m (fun j => f (a + (i : ℤ) + j))) +
        (2 * ((m - 1 : ℕ) : ℝ) / (n : ℝ)) * B

end ShiftLimits.Mixing.WordAverageSpec
