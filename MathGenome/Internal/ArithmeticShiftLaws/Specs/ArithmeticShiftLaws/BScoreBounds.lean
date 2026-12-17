import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BScores

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ArithmeticShiftLaws.BScoreBoundsSpecs

open BScoresSpecs ResidueSpecs

abbrev dyadicPrimesStatement := OrdinaryV89.PrimeCountsSpec.dyadicPrimesHalfOpenStatement
abbrev reciprocalPrimeIntervalStatement := OrdinaryV89.PrimeCountsSpec.reciprocalPrimeIntervalStatement

/-- All the draw laws are probabilities for sufficiently large heights. -/
def lawsProbabilityStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D → ∀ᶠ H : ℕ in atTop,
    (binsValue H C).Nonempty ∧
    (∀ i ∈ binsValue H C, (binPrimesValue i).Nonempty) ∧
    (auxiliaryFactorsValue H).Nonempty ∧
    IsProbabilityMeasure (binLawValue H C) ∧
    (∀ i ∈ binsValue H C, IsProbabilityMeasure (primeLawInBinValue i)) ∧
    IsProbabilityMeasure (stepLawValue H C) ∧
    IsProbabilityMeasure (auxiliaryLawValue H) ∧
    IsProbabilityMeasure (singleMarkLawValue H D) ∧
    IsProbabilityMeasure (marksLawValue H C D) ∧
    ∀ j : ℕ, IsProbabilityMeasure (stepsLawValue H C j) ∧
      IsProbabilityMeasure (multiplierLawValue H C j) ∧
      IsProbabilityMeasure (jointLawValue H C D j)

/-- For an admissible number of draws the multiplier is a product from the pool. -/
def multiplierSupportStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D → ∀ᶠ H : ℕ in atTop,
    ∀ j ≤ walkLengthValue H C, ∀ᵐ b ∂multiplierLawValue H C j,
      admissibleMultiplierValue H C b

def auxiliarySupportStatement : Prop :=
  ∀ H : ℕ, ∀ᵐ d ∂auxiliaryLawValue H, d ∈ auxiliaryFactorsValue H

def markSupportStatement : Prop :=
  ∀ (H : ℕ) (C D : ℝ), ∀ᵐ w ∂marksLawValue H C D,
    ∀ p, w p = 0 ∨ w p ∈ Set.Ioo 0 1

/-- The two ranges separate from each other and from every fixed finite set. -/
def separatedPrimesStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D → ∀ F : Finset Nat.Primes,
    ∀ᶠ H : ℕ in atTop,
      Disjoint (poolValue H C) (auxiliaryPrimesValue H) ∧
      Disjoint (poolValue H C ∪ auxiliaryPrimesValue H) F ∧
      ∀ p ∈ poolValue H C ∪ auxiliaryPrimesValue H, p.val ≤ H

def primeRangesEscapeStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D → ∀ B : ℕ, ∀ᶠ H : ℕ in atTop,
    ∀ p ∈ poolValue H C ∪ auxiliaryPrimesValue H, B < p.val

/-- The bin count has the asymptotic equivalent C log log H / log 2. -/
def binCountLimitStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D →
    Tendsto (fun H : ℕ => (binCountValue H C : ℝ) / (C * logLogHeightValue H / Real.log 2))
      atTop (𝓝 1)

def binCountBoundsStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D → ∃ c K : ℝ, 0 < c ∧ 0 < K ∧
    ∀ᶠ H : ℕ in atTop, c * logLogHeightValue H ≤ (binCountValue H C : ℝ) ∧
      (binCountValue H C : ℝ) ≤ K * logLogHeightValue H

def poolMassLimitStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D →
    Tendsto (fun H : ℕ => ∑ p ∈ poolValue H C, (p.val : ℝ)⁻¹) atTop (𝓝 (Real.log 2))

def primeDrawBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, allowedParametersValue C D →
    ∀ᶠ H : ℕ in atTop, ∀ i ∈ binsValue H C, ∀ p ∈ binPrimesValue i,
      (p.val : ℝ) / ((binCountValue H C : ℝ) * (binSizeValue i : ℝ)) ≤ K

def multiplierSizesStatement : Prop :=
  ∀ C D : ℝ, allowedParametersValue C D → ∀ᶠ H : ℕ in atTop,
    (∀ d ∈ auxiliaryFactorsValue H, Real.log (d : ℝ) ≤ logHeightValue H ^ (7 / 12 : ℝ)) ∧
    (∀ b : ℕ, admissibleMultiplierValue H C b → (b : ℝ) ≤ (H : ℝ) ^ (0.0002 : ℝ)) ∧
    ∀ b : ℕ, admissibleMultiplierValue H C b → ∀ d ∈ auxiliaryFactorsValue H,
      (b * d : ℝ) ≤ (H : ℝ) ^ (0.001 : ℝ)

/-- The increment is pointwise wherever the pool valuations are finite. -/
def scoreIncrementStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (w : marksValue H C), (∀ q, w q ∈ Set.Icc 0 1) →
    ∀ (p : poolValue H C) (z : profiniteIntValue), (∀ q : poolValue H C, z q.val ≠ 0) →
      scoreValue H C w z + w p ≤ scoreValue H C w ((p.val.val : profiniteIntValue) * z)

/-- One common conull set suffices for every shift, mark vector, and pool prime. -/
def scoreIncrementHaarStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ), ∀ᵐ z ∂haarValue,
    ∀ (i : ℤ) (w : marksValue H C), (∀ q, w q ∈ Set.Icc 0 1) → ∀ p : poolValue H C,
      scoreValue H C w (translateValue i z) + w p ≤
        scoreValue H C w ((p.val.val : profiniteIntValue) * translateValue i z)

open scoped Classical in
def scoreChangeStatement : Prop :=
  ∀ (H : ℕ) (C : ℝ) (w w' : marksValue H C) (p : poolValue H C),
    (∀ q ≠ p, w q = w' q) → ∀ z : profiniteIntValue,
      letI : NeZero p.val.val := ⟨p.val.property.ne_zero⟩
      scoreValue H C w' z - scoreValue H C w z =
        if dividesValue p.val.val z then w' p - w p else 0

/-- The nonnegative iterated expectation of the exponential score is uniformly bounded. -/
def scoreMomentBoundStatement : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ C D : ℝ, allowedParametersValue C D →
    ∀ᶠ H : ℕ in atTop,
      (∫⁻ w, (∫⁻ z, ENNReal.ofReal (logHeightValue H ^ (D * scoreValue H C w z))
        ∂haarValue) ∂marksLawValue H C D) ≤ ENNReal.ofReal K

end ArithmeticShiftLaws.BScoreBoundsSpecs
