import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingDraws
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PrimeCounts
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory
open scoped Topology BigOperators

namespace OrdinaryV89.CodingBinsSpec

open CodingDrawsSpec

noncomputable section

/-- The first index of a whole bin. -/
def firstBin (H : ℕ) (C : ℝ) : ℕ :=
  ⌈C * logLogHeight H / Real.log 2⌉₊

/-- Take the middle third, rounding each of the two cut indices down. -/
def middleBins (H : ℕ) (C : ℝ) : Finset ℕ :=
  (bins H C).filter fun i =>
    firstBin H C + binCount H C / 3 ≤ i ∧
    i < firstBin H C + (2 * binCount H C) / 3

def middlePool (H : ℕ) (C : ℝ) : Finset Nat.Primes :=
  (middleBins H C).biUnion binPrimes

def reciprocalMass (s : Finset Nat.Primes) : ℝ := ∑ p ∈ s, (p.val : ℝ)⁻¹

abbrev middlePoolType := ℕ → ℝ → Finset Nat.Primes

def validDrawsStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop,
      (bins H C).Nonempty ∧ (∀ i ∈ bins H C, (binPrimes i).Nonempty) ∧
      (auxiliaryFactors H).Nonempty ∧
      IsProbabilityMeasure (stepLaw H C) ∧
      (∀ j : ℕ, IsProbabilityMeasure (multiplierLaw H C j)) ∧
      IsProbabilityMeasure (auxiliaryLaw H) ∧
      IsProbabilityMeasure (singleMarkLaw H D) ∧
      ∀ j : ℕ, IsProbabilityMeasure (jointLaw H C D j)

def separatedPrimesStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C → ∀ F : Finset Nat.Primes,
    ∀ᶠ H : ℕ in atTop,
      Disjoint (pool H C) (auxiliaryPrimes H) ∧
      Disjoint (pool H C ∪ auxiliaryPrimes H) F ∧
      ∀ p ∈ pool H C ∪ auxiliaryPrimes H, p.val ≤ H

def binCountLimitStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    Tendsto (fun H : ℕ => (binCount H C : ℝ) / (C * logLogHeight H / Real.log 2))
      atTop (𝓝 1)

def binSizeBoundsStatement : Prop :=
  ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ C D : ℝ, 1 < D → D + 20 < C →
      ∀ᶠ H : ℕ in atTop, ∀ i ∈ bins H C,
        c * ((2 : ℝ) ^ i / Real.log ((2 : ℝ) ^ i)) ≤ (binSize i : ℝ) ∧
        (binSize i : ℝ) ≤ K * ((2 : ℝ) ^ i / Real.log ((2 : ℝ) ^ i))

def binsOutgrowWalkStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C → ∀ A : ℝ,
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ bins H C, A * (walkLength H C : ℝ) < (binSize i : ℝ)

def primeDrawBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ bins H C, ∀ p ∈ binPrimes i,
      (p.val : ℝ) / ((binCount H C : ℝ) * (binSize i : ℝ)) ≤ K

def pairComparisonStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop,
      ∀ i ∈ bins H C, ∀ j ∈ bins H C, ∀ k ∈ bins H C, ∀ l ∈ bins H C,
        i + j = k + l →
        (binSize i : ℝ) * (binSize j : ℝ) ≤ K * ((binSize k : ℝ) * (binSize l : ℝ)) ∧
        ∀ p ∈ binPrimes i, ∀ q ∈ binPrimes j, ∀ r ∈ binPrimes k, ∀ s ∈ binPrimes l,
          1 / 4 ≤ ((p.val : ℝ) * q.val) / ((r.val : ℝ) * s.val) ∧
          ((p.val : ℝ) * q.val) / ((r.val : ℝ) * s.val) ≤ 4

def poolMassLimitStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    Tendsto (fun H : ℕ => reciprocalMass (pool H C)) atTop (𝓝 (Real.log 2))

def middleMassLimitStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    Tendsto (fun H : ℕ => reciprocalMass (middlePool H C)) atTop (𝓝 (Real.log (5 / 4)))

def poolProductLimitStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    Tendsto (fun H : ℕ => ∏ p ∈ pool H C, (1 - (p.val : ℝ)⁻¹)) atTop (𝓝 (1 / 2))

def auxiliaryMassLimitStatement : Prop :=
  Tendsto (fun H : ℕ => reciprocalMass (auxiliaryPrimes H) - (2 / 15 : ℝ) * logLogHeight H)
    atTop (𝓝 0)

def multiplierSizesStatement : Prop :=
  ∀ C D : ℝ, 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop,
      (∀ d ∈ auxiliaryFactors H, Real.log (d : ℝ) ≤ logHeight H ^ (7 / 12 : ℝ)) ∧
      (∀ b : ℕ, AdmissibleMultiplier H C b → (b : ℝ) ≤ (H : ℝ) ^ (0.0002 : ℝ)) ∧
      ∀ b : ℕ, AdmissibleMultiplier H C b → ∀ d ∈ auxiliaryFactors H,
        (b * d : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ)

end

end OrdinaryV89.CodingBinsSpec
