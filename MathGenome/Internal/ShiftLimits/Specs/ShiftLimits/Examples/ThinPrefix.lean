import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Order.Interval.Finset.Nat

open Filter
open scoped Topology

namespace ShiftLimits.ThinPrefixSpec

/-- The integers in a half-open interval with nonnegative lower endpoint. -/
noncomputable def interval (A B : ℝ) : Finset ℕ := Finset.Ioc ⌊A⌋₊ ⌊B⌋₊

noncomputable def ordinaryMean (f : ℕ → ℝ) (N : ℝ) : ℝ :=
  (∑ n ∈ interval 0 N, f n) / N

noncomputable def logMean (f : ℕ → ℝ) (X W : ℝ) : ℝ :=
  (∑ n ∈ interval (X / W) X, f n / (n : ℝ)) / Real.log W

noncomputable def lastHalf (N : ℝ) (n : ℕ) : ℝ :=
  if n ∈ interval (N / 2) N then 1 else 0

def scale (j : ℕ) : ℕ := 2 ^ (2 ^ j : ℕ)

noncomputable def thinIndicator (n : ℕ) : ℝ := by
  classical
  exact if ∃ j : ℕ, 1 ≤ j ∧ n ∈ Finset.Ioc (scale j) (2 * scale j) then 1 else 0

/-- Indices whose real intervals meet the real window, for (X ≥ W ≥ 2). -/
noncomputable def meetingIndices (X W : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 ⌊X⌋₊).filter fun j =>
    (scale j : ℝ) < X ∧ X / W < (2 * scale j : ℕ)

def lastHalfOrdinary : Prop :=
  ∀ N : ℝ, 0 < N → |ordinaryMean (lastHalf N) N - 1 / 2| ≤ 1 / N

def lastHalfLogarithmic : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ (N W : ℝ), 2 ≤ W → W ≤ N →
      logMean (lastHalf N) N W = (Real.log 2 + e N) / Real.log W

def largePrefixes : Prop :=
  ∀ j : ℕ, 1 ≤ j → (1 / 2 : ℝ) ≤ ordinaryMean thinIndicator (2 * scale j : ℕ)

def meetingIndicesExact : Prop :=
  ∀ (X W : ℝ) (j : ℕ), 2 ≤ W → W ≤ X →
    (j ∈ meetingIndices X W ↔
      1 ≤ j ∧ (Set.Ioc (X / W) X ∩ Set.Ioc (scale j : ℝ) (2 * scale j : ℕ)).Nonempty)

def meetingCount : Prop :=
  ∀ X W : ℝ, 2 ≤ W → W ≤ X →
    ((meetingIndices X W).card : ℝ) ≤ 2 + Real.logb 2 (1 + Real.logb 2 W)

def uniformSmallLogMeans : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℝ, ∀ W : ℝ, W₀ ≤ W → ∀ X : ℝ, W ≤ X →
    |logMean thinIndicator X W| < ε

end ShiftLimits.ThinPrefixSpec
