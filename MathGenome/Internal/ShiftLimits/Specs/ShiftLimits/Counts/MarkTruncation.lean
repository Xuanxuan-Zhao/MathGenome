import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.Marks
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter
open scoped BigOperators Topology

namespace ShiftLimits.MarkTruncationSpec

/-- The primes above a real lower cutoff and at most the original cutoff. -/
noncomputable def discardedPrimes (N : ℕ) (x : ℝ) : Finset ℕ :=
  (MarksSpec.primesUpTo N).filter fun p => x < (p : ℝ)

/-- Bounded reciprocal mass on all tails with lower endpoint at least (N^δ). -/
def reciprocalMassStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ+) (x : ℝ),
      3 ≤ (N : ℝ) ^ δ → (N : ℝ) ^ δ ≤ x →
      MarksSpec.reciprocalPrimeMass (discardedPrimes N x) ≤ C

/-- The product of distinct large divisors of a positive sample is at most the sample. -/
def divisorCountStatement : Prop :=
  ∀ (δ : ℝ), 0 < δ → ∀ (N : ℕ+) (n : ℕ) (x : ℝ),
    1 ≤ n → n ≤ (N : ℕ) → (N : ℝ) ^ δ ≤ x →
    ((discardedPrimes N x).filter (fun p => p ∣ n)).card ≤ (1 / δ : ℝ)

/-- Uniform deletion estimates for the sum, its deterministic centering, and each
covariance entry. A real cutoff retains precisely the primes up to its natural floor. -/
noncomputable def uniformTruncationStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d)
    (δ : ℝ), 0 < δ → δ < 1 →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ x : ℝ,
      ((N j : ℕ+) : ℝ) ^ δ ≤ x → x ≤ (N j : ℝ) →
      (∀ n : ℕ, 1 ≤ n → n ≤ (N j : ℕ) →
        ‖MarksSpec.centeredMarkSum (N j) (data.marks j) n -
          MarksSpec.centeredMarkSum ⌊x⌋₊ (data.marks j) n‖ < ε) ∧
      ‖∑ p ∈ discardedPrimes (N j) x, ((1 : ℝ) / p) • data.marks j p‖ < ε ∧
      (∀ i k, |MarksSpec.primeMarkSecondMoment (N j) (data.marks j) i k -
        MarksSpec.primeMarkSecondMoment ⌊x⌋₊ (data.marks j) i k| < ε)

/-- A moving cutoff between the two powers retains the original marks and limiting
covariance. Eventual cutoff conditions allow arbitrary positive initial cutoffs. -/
noncomputable def movingCutoffStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d)
    (δ : ℝ), 0 < δ → δ < 1 → ∀ M : ℕ → ℕ+,
    (∀ᶠ j in atTop, (N j : ℝ) ^ δ ≤ (M j : ℝ) ∧ M j ≤ N j) →
    (∃ truncated : MarksSpec.MarkData M d,
       truncated.marks = data.marks ∧ truncated.covariance = data.covariance) ∧
    Tendsto (fun j => ∑ p ∈ discardedPrimes (N j) (M j : ℝ),
      ((1 : ℝ) / p) • data.marks j p) atTop (𝓝 0)

end ShiftLimits.MarkTruncationSpec
