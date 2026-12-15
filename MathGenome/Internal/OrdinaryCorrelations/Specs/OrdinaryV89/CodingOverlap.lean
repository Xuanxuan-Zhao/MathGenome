import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingHits
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CodingBins
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Filter MeasureTheory
open scoped BigOperators

namespace OrdinaryV89.CodingOverlapSpec

open CodingDrawsSpec CodingHitsSpec
noncomputable section

/-- Eligible primes compatible with a simultaneous hit at two nonzero offsets. -/
def candidatePrimes (H : ℕ) (C : ℝ) (b d e : ℕ) (F : Finset ℤ) :
    Finset (PoolPrime H C) := by
  classical
  exact (eligiblePrimes H C b).filter fun p =>
    ∃ h ∈ F.erase 0, ∃ k ∈ F.erase 0, (p.val.val : ℤ) ∣ h * (d : ℤ) - k * (e : ℤ)

/-- Eligible primes actually hitting both rows at nonzero offsets. -/
def sharedPrimes (H : ℕ) (C : ℝ) (b d e : ℕ) (F : Finset ℤ) (z : ProfiniteInt) :
    Finset (PoolPrime H C) := by
  classical
  exact ((F.erase 0).biUnion (hitPrimes H C b d z)) ∩
    ((F.erase 0).biUnion (hitPrimes H C b e z))

abbrev candidatePrimesType :=
  ∀ (H : ℕ) (C : ℝ), ℕ → ℕ → ℕ → Finset ℤ → Finset (PoolPrime H C)
abbrev sharedPrimesType :=
  ∀ (H : ℕ) (C : ℝ), ℕ → ℕ → ℕ → Finset ℤ → ProfiniteInt → Finset (PoolPrime H C)

def disjointHitsStatement : Prop :=
  ∀ (F : Finset ℤ) (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ (b d : ℕ), AdmissibleMultiplier H C b →
      d ∈ auxiliaryFactors H → ∀ z : ProfiniteInt,
      (F : Set ℤ).Pairwise fun h k => Disjoint (hitPrimes H C b d z h) (hitPrimes H C b d z k)

def unbiasedWeightsStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ (b d : ℕ), AdmissibleMultiplier H C b →
      d ∈ auxiliaryFactors H → ∀ z : ProfiniteInt,
      (∫ w, originWeight H C D b z w ∂marksLaw H C D) = 1 ∧
      (∫ w, rowWeight H C D b d z F w ∂marksLaw H C D) = 1

def distinctOffsetsStatement : Prop :=
  ∀ (F : Finset ℤ), ∀ᶠ H : ℕ in atTop, ∀ d ∈ auxiliaryFactors H,
    ∀ e ∈ auxiliaryFactors H, d ≠ e →
    ∀ h ∈ F.erase 0, ∀ k ∈ F.erase 0, h * (d : ℤ) ≠ k * (e : ℤ)

def candidateCountStatement : Prop :=
  ∀ (F : Finset ℤ), ∃ K : ℝ, 0 < K ∧ ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ (b d e : ℕ), AdmissibleMultiplier H C b →
      d ∈ auxiliaryFactors H → e ∈ auxiliaryFactors H → d ≠ e →
      ((candidatePrimes H C b d e F).card : ℝ) ≤ K * logHeight H

def sharedSubsetStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (b d e : ℕ) (F : Finset ℤ) (z : ProfiniteInt),
    sharedPrimes H C b d e F z ⊆ candidatePrimes H C b d e F

def markOverlapStatement : Prop :=
  ∀ (F : Finset ℤ), 0 ∈ F → ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ (b d e : ℕ), AdmissibleMultiplier H C b →
      d ∈ auxiliaryFactors H → e ∈ auxiliaryFactors H → d ≠ e → ∀ z : ProfiniteInt,
      (∫ w, originWeight H C D b z w * offOriginWeight H C D b d z F w *
        offOriginWeight H C D b e z F w ∂marksLaw H C D) ≤
      (markProbability H D)⁻¹ ^ (sharedPrimes H C b d e F z).card

/-- The Haar sample represents the independent normalized pool coordinates.
The hit functions themselves take the upper residue, represented by multiplication by b. -/
def residueMomentsStatement : Prop :=
  ∀ (F : Finset ℤ), ∃ K : ℝ, 0 < K ∧ ∀ (C D : ℝ), 1 < D → D + 20 < C →
    ∀ᶠ H : ℕ in atTop, ∀ (b d e : ℕ), AdmissibleMultiplier H C b →
      d ∈ auxiliaryFactors H → e ∈ auxiliaryFactors H → d ≠ e →
      let N (x : ProfiniteInt) := (sharedPrimes H C b d e F ((b : ProfiniteInt) * x)).card
      let θ := markProbability H D
      (∫ x, θ⁻¹ ^ N x ∂ProfiniteInt.haar) ≤ 1 + K * logHeight H ^ (1 - C + D) ∧
      (∫ x, (N x : ℝ) * θ⁻¹ ^ N x ∂ProfiniteInt.haar) ≤ K * logHeight H ^ (1 - C + D)

end
end OrdinaryV89.CodingOverlapSpec
