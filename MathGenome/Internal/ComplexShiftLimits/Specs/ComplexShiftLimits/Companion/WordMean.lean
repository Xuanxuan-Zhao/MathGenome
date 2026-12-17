import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCounts

open LocalUniformity (finiteAverage)
open OrdinaryV89 (IntegerSequence)
open OrdinaryV89.AffineCubeCounts (cubesAtBase)
open Finset
open scoped BigOperators

namespace ComplexShiftLimits.Companion.WordMeanSpec

open CubeWindowsSpec (blockGowersValue cubesValue)

/-- The mean of any complex word on `[0,m)`, with the cyclic normalization
at modulus `5(s+1)m`. The representative is arbitrary outside the word. -/
def wordMeanStatement : Prop :=
  ∀ (s m : ℕ), 2 ≤ s → 0 < m → ∀ b : IntegerSequence,
    let M := 5 * (s + 1) * m
    ((m : ℝ) / (M : ℝ)) * ‖finiteAverage (range m) (fun i => b (i : ℤ))‖ ≤
      (((cubesValue s m).card : ℝ) / (M : ℝ) ^ (s + 1)) ^ ((2 ^ s : ℝ)⁻¹) *
        blockGowersValue s m b

/-- The ordinary and base-count-weighted sums of the three-letter example. -/
def baseCountExampleStatement : Prop :=
  let b : ℕ → ℂ := fun i => if i = 1 then -2 else 1
  (cubesAtBase 2 3 0).card = 6 ∧
    (cubesAtBase 2 3 1).card = 7 ∧
    (cubesAtBase 2 3 2).card = 6 ∧
    (∑ i ∈ range 3, b i) = 0 ∧
    (∑ i ∈ range 3, ((cubesAtBase 2 3 (i : ℤ)).card : ℂ) * b i) = -2

/-- Consecutive starts begin at `a`. The bound on letters includes the last
letter at `a + n + m - 2`. -/
def intervalMeanBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℤ) (n m : ℕ), 0 < n → 0 < m → ∀ (f : IntegerSequence) (B : ℝ),
      0 ≤ B →
      (∀ k ∈ range (n + m - 1), ‖f (a + (k : ℤ))‖ ≤ B) →
      ‖finiteAverage (range n) (fun i => f (a + (i : ℤ)))‖ ≤
        C * finiteAverage (range n) (fun i =>
          blockGowersValue s m (fun j => f (a + (i : ℤ) + j))) +
        (2 * ((m - 1 : ℕ) : ℝ) / (n : ℝ)) * B

end ComplexShiftLimits.Companion.WordMeanSpec
