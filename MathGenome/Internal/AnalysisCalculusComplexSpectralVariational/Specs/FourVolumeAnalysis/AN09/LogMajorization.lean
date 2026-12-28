import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset

/-- The first n entries encode the finite lists, starting at index zero. -/
def Specs.FourVolumeAnalysis.AN09.logMajorization : Prop :=
  ∀ (n : ℕ) (x y : ℕ → ℝ),
    AntitoneOn x (Set.Iio n) → AntitoneOn y (Set.Iio n) →
    (∀ i < n, 0 < x i) → (∀ i < n, 0 < y i) →
    (∀ k ≤ n, ∏ i ∈ range k, x i ≤ ∏ i ∈ range k, y i) →
    ∀ r : ℝ, 0 < r → ∑ i ∈ range n, x i ^ r ≤ ∑ i ∈ range n, y i ^ r
