import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.CountTruncationSpec

noncomputable section

local notation "B" => CountRowsSpec.countPrimeReciprocalSum
local notation "y" => CountModelSpec.countTruncationLevel
local notation "ω" => CountingFunctionsSpec.omega
local notation "P" => ScaleReadingsSpec.primitiveArgument

/-- Endpoint conventions can vary without changing the density of the cell. -/
def countCellCardErrorStatement : Prop :=
  ∀ (q : ℕ+) (r : ZMod q.val) (l u : ℝ) (I : Set ℝ),
    0 ≤ l → l < u → u ≤ 1 → Set.Ioo l u ⊆ I → I ⊆ Set.Icc l u →
    ∀ N : ℕ, 0 < N →
      |((CountModelSpec.countSampleSet N q r I).card : ℝ) -
        (N : ℝ) * (u - l) / q.val| ≤ 2

def countCellDensityStatement : Prop :=
  ∀ (q : ℕ+) (r : ZMod q.val) (l u : ℝ) (I : Set ℝ),
    0 ≤ l → l < u → u ≤ 1 → Set.Ioo l u ⊆ I → I ⊆ Set.Icc l u →
    Tendsto (fun N : ℕ => ((CountModelSpec.countSampleSet N q r I).card : ℝ) / N)
      atTop (𝓝 ((u - l) / q.val))

def omegaScaleErrorStatement : Prop :=
  ∀ (c d : ℕ+) (n : ℕ), 0 < n → d.val ∣ n →
    |(ω (c.val * n / d.val) : ℝ) - ω n| ≤ ω (c.val * d.val)

def omegaPrimitiveErrorStatement : Prop :=
  ∀ (a : ℕ+) (b : ℤ), ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    let s := (b : ℚ) / (a.val : ℚ)
    let L := (a.val : ℤ) * n + b
    0 < L ∧ 0 < P s n ∧
      |(ω L.toNat : ℝ) - ω (P s n).toNat| ≤ ω (a.val.gcd b.natAbs)

def countBadPrimesBoundedStatement : Prop :=
  ∀ (q : ℕ+) (S : Finset ℚ), ∃ K : ℕ, ∀ p : Nat.Primes, K < p.val →
    CountModelSpec.IsGoodCountPrime S q p

def reciprocalCountDivergesStatement : Prop := Tendsto B atTop atTop

def countTruncationSubpowerStatement : Prop :=
  Tendsto (fun N : ℕ => Real.log (y N) / Real.log N) atTop (𝓝 0)

def countLargePrimeFactorsStatement : Prop :=
  ∀ (a : ℕ+) (b : ℤ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop, ∀ n : ℕ, n ≤ N →
      0 < (a.val : ℤ) * n + b →
      ((((a.val : ℤ) * n + b).toNat.primeFactors.filter
        (fun p : ℕ => y N < (p : ℝ))).card : ℝ) ≤ C * B N ^ (1 / 4 : ℝ)

def countTruncationScaleLimitsStatement : Prop :=
  Tendsto (fun N : ℕ => B N ^ (1 / 4 : ℝ) / Real.sqrt (B N)) atTop (𝓝 0) ∧
  Tendsto (fun N : ℕ => (1 + Real.log (B N)) / Real.sqrt (B N)) atTop (𝓝 0)

def retainedCountCenterErrorStatement : Prop :=
  ∀ (q : ℕ+) (S : Finset ℚ), ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N : ℕ in atTop,
      |B N - ∑ p ∈ CountModelSpec.retainedCountPrimes N q S none, 1 / (p.val : ℝ)| ≤
        C * (1 + Real.log (B N))

def countBandBelowTruncationStatement : Prop :=
  ∀ θ : ℝ, 0 < θ → ∀ᶠ N : ℕ in atTop,
    ∀ p ∈ CountRowsSpec.poissonPrimeBand θ N, (p : ℝ) ≤ y N

def countBandMeanBoundStatement : Prop :=
  ∀ (θ : ℝ) (q : ℕ+) (r : ZMod q.val) (l u : ℝ) (I : Set ℝ) (s : ℚ),
    0 < θ → 0 ≤ l → l < u → u ≤ 1 → Set.Ioo l u ⊆ I → I ⊆ Set.Icc l u →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ CountModelSpec.countSampleSet N q r I,
        (CountRowsSpec.poissonPrimeCount θ N (P s n).toNat : ℝ)) /
        (CountModelSpec.countSampleSet N q r I).card ≤ C

/-- Mean absolute normalized cost of deleting the band from the centered sum. -/
def countBandOmissionStatement : Prop :=
  ∀ (θ : ℝ) (q : ℕ+) (r : ZMod q.val) (l u : ℝ) (I : Set ℝ)
    (S : Finset ℚ) (v : ℚ → ℝ),
    0 < θ → 0 ≤ l → l < u → u ≤ 1 → Set.Ioo l u ⊆ I → I ⊆ Set.Icc l u →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ CountModelSpec.countSampleSet N q r I,
        |CountModelSpec.truncatedCountSum N q S none v n -
          CountModelSpec.truncatedCountSum N q S (some θ) v n|) /
        (CountModelSpec.countSampleSet N q r I).card) atTop (𝓝 0)

end
end ArithmeticShiftLaws.CountTruncationSpec
