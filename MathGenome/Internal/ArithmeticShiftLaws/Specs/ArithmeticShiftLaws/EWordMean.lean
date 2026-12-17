import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCounts

namespace ArithmeticShiftLaws.EWordMeanSpec

open Finset (range)
open LocalUniformity (finiteAverage)
open OrdinaryV89 (IntegerSequence)
open OrdinaryV89.AffineCubeCounts (cubesAtBase)
open ACubeDataSpec (blockGowersValue cubesValue)
open scoped BigOperators

/-- A complex word on `[0,m)` with cyclic modulus `5(s+1)m`.
Only values on the word enter either side of the bound. -/
def wordMeanStatement : Prop :=
  ∀ (s m : ℕ), 2 ≤ s → 0 < m → ∀ b : IntegerSequence,
    let M := 5 * (s + 1) * m
    ((m : ℝ) / (M : ℝ)) * ‖finiteAverage (range m) (fun i => b (i : ℤ))‖ ≤
      (((cubesValue s m).card : ℝ) / (M : ℝ) ^ (s + 1)) ^ ((2 ^ s : ℝ)⁻¹) *
        blockGowersValue s m b

/-- The order-dependent word-mean estimate is uniform in the word length. -/
def wordMeanBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 0 < m → ∀ b : IntegerSequence,
      ‖finiteAverage (range m) (fun i => b (i : ℤ))‖ ≤ C * blockGowersValue s m b

/-- Base counts at order two and the ordinary and weighted sums of `(1,-2,1)`. -/
def baseCountExampleStatement : Prop :=
  let b : ℕ → ℂ := fun i => if i = 1 then -2 else 1
  (cubesAtBase 2 3 0).card = 6 ∧
    (cubesAtBase 2 3 1).card = 7 ∧
    (cubesAtBase 2 3 2).card = 6 ∧
    (∑ i ∈ range 3, b i) = 0 ∧
    (∑ i ∈ range 3, ((cubesAtBase 2 3 (i : ℤ)).card : ℂ) * b i) = -2

/-- The `n` consecutive starts begin at `a`. The bound on the letters
includes the last letter of the window at the final start. -/
def intervalMeanBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (a : ℤ) (n m : ℕ), 0 < n → 0 < m → ∀ (f : IntegerSequence) (B : ℝ),
      0 ≤ B →
      (∀ k ∈ range (n + m - 1), ‖f (a + (k : ℤ))‖ ≤ B) →
      ‖finiteAverage (range n) (fun i => f (a + (i : ℤ)))‖ ≤
        C * finiteAverage (range n) (fun i =>
          blockGowersValue s m (fun j => f (a + (i : ℤ) + j))) +
        (2 * ((m - 1 : ℕ) : ℝ) / (n : ℝ)) * B

end ArithmeticShiftLaws.EWordMeanSpec
