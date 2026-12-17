import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure

open Filter MeasureTheory
open scoped Topology BigOperators

namespace ArithmeticShiftLaws.OddBitsSpec

noncomputable section

abbrev BitLabels := ℕ → Bool

/-- Independent fair coordinates. The odd-part model uses only the odd coordinates. -/
def fairLabelLaw : Measure BitLabels :=
  Measure.infinitePi fun _ : ℕ =>
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

/-- The largest odd divisor on positive input. -/
def oddPart (m : ℕ) : ℕ := ordCompl[2] m

def oddBitSequence (first second : Bool) (ξ : BitLabels) (n : ℕ) : Bool :=
  if n = 1 then first else if n = 2 then second else ξ (oddPart (n - 2))

def ordinaryStart (i : ℕ) : ℕ := i + 1

/-- Enumeration of the positive starts of parity r (r = 0 for even starts). -/
def parityStart (r : Fin 2) (i : ℕ) : ℕ := 2 * i + (2 - r.val)

def wordIndicator (b : ℕ → Bool) (n : ℕ) {k : ℕ} (w : Fin k → Bool) : ℝ :=
  if ∀ j, b (n + j.val) = w j then 1 else 0

/-- Normalized count among the first N starts of the specified enumeration. -/
def wordFrequency (b : ℕ → Bool) (start : ℕ → ℕ) {k : ℕ} (w : Fin k → Bool)
    (N : ℕ) : ℝ :=
  (∑ i ∈ Finset.range N, wordIndicator b (start i) w) / N

def HasFairWords (b : ℕ → Bool) (start : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ) (w : Fin k → Bool),
    Tendsto (wordFrequency b start w) atTop (𝓝 ((1 / 2 : ℝ) ^ k))

def oddPartWindowInjectiveStatement : Prop :=
  ∀ (k n : ℕ), k + 2 < n →
    Function.Injective (fun j : Fin k => oddPart (n + j.val - 2))

def oddBitSequenceDilationStatement : Prop :=
  ∀ (first second : Bool) (ξ : BitLabels) (n : ℕ), 4 < n → 2 ∣ n →
    oddBitSequence first second ξ (n / 2) = oddBitSequence first second ξ (n - 2)

def ordinaryWordVarianceStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin k → Bool) (N : ℕ), 0 < N →
    ProbabilityTheory.variance (fun ξ => wordFrequency ξ ordinaryStart w N) fairLabelLaw
      ≤ C / N

def oddWordVarianceStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (first second : Bool) (r : Fin 2) (w : Fin k → Bool) (N : ℕ), 0 < N →
    ProbabilityTheory.variance
      (fun ξ => wordFrequency (oddBitSequence first second ξ) (parityStart r) w N)
      fairLabelLaw ≤ C * Real.log (2 * N) / N

def ordinaryFairWordsAEStatement : Prop :=
  ∀ᵐ ξ ∂fairLabelLaw, HasFairWords ξ ordinaryStart

def oddFairWordsAEStatement : Prop :=
  ∀ (first second : Bool), ∀ᵐ ξ ∂fairLabelLaw,
    HasFairWords (oddBitSequence first second ξ) ordinaryStart ∧
      ∀ r : Fin 2, HasFairWords (oddBitSequence first second ξ) (parityStart r)

def existsOrdinaryFairBitsStatement : Prop :=
  ∃ b : ℕ → Bool, HasFairWords b ordinaryStart

def existsOddFairBitsStatement : Prop :=
  ∀ (first second : Bool), ∃ ξ : BitLabels, ∃ b : ℕ → Bool,
    b = oddBitSequence first second ξ ∧ b 1 = first ∧ b 2 = second ∧
      HasFairWords b ordinaryStart ∧ (∀ r : Fin 2, HasFairWords b (parityStart r)) ∧
      ∀ n : ℕ, 4 < n → 2 ∣ n → b (n / 2) = b (n - 2)

/-- Word frequencies conditional on the starting parity in the original cutoff [1,N]. -/
def parityPrefixFrequency (b : ℕ → Bool) (r : Fin 2) {k : ℕ}
    (w : Fin k → Bool) (N : ℕ) : ℝ :=
  let starts := (Finset.Icc 1 N).filter (fun n => n % 2 = r.val)
  (∑ n ∈ starts, wordIndicator b n w) / starts.card

def parityPrefixFrequency_eqStatement : Prop :=
  ∀ (b : ℕ → Bool) (r : Fin 2) (k : ℕ) (w : Fin k → Bool) (N : ℕ),
    parityPrefixFrequency b r w N = wordFrequency b (parityStart r) w ((N + r.val) / 2)

def oddPrefixWordVarianceStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (first second : Bool) (r : Fin 2) (w : Fin k → Bool) (N : ℕ), 2 ≤ N →
      ProbabilityTheory.variance
        (fun ξ => parityPrefixFrequency (oddBitSequence first second ξ) r w N)
        fairLabelLaw ≤ C * Real.log (2 * N) / N

def parityPrefixFairWordsStatement : Prop :=
  ∀ (b : ℕ → Bool) (r : Fin 2), HasFairWords b (parityStart r) →
    ∀ (k : ℕ) (w : Fin k → Bool),
      Tendsto (parityPrefixFrequency b r w) atTop (𝓝 ((1 / 2 : ℝ) ^ k))

def jointParityFairWordsStatement : Prop :=
  ∀ (b : ℕ → Bool) (r : Fin 2), HasFairWords b (parityStart r) →
    ∀ (k : ℕ) (w : Fin k → Bool), Tendsto
      (fun N : ℕ => (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 2 = r.val),
        wordIndicator b n w) / N) atTop (𝓝 ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k))

abbrev fairLabelLawType := type_of% @fairLabelLaw
abbrev oddPartType := type_of% @oddPart
abbrev oddBitSequenceType := type_of% @oddBitSequence
abbrev ordinaryStartType := type_of% @ordinaryStart
abbrev parityStartType := type_of% @parityStart
abbrev wordIndicatorType := type_of% @wordIndicator
abbrev wordFrequencyType := type_of% @wordFrequency
abbrev HasFairWordsType := type_of% @HasFairWords
abbrev parityPrefixFrequencyType := type_of% @parityPrefixFrequency

end

end ArithmeticShiftLaws.OddBitsSpec
