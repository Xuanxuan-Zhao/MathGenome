import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApResidues
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory
open scoped BigOperators ENNReal

namespace OrdinaryV89.CodingDrawsSpec

noncomputable section

instance primesMeasurableSpace : MeasurableSpace Nat.Primes :=
  inferInstanceAs (MeasurableSpace {p : ℕ // p.Prime})

instance primesMeasurableSingletonClass : MeasurableSingletonClass Nat.Primes :=
  inferInstanceAs (MeasurableSingletonClass {p : ℕ // p.Prime})

def logHeight (H : ℕ) : ℝ := Real.log H

def logLogHeight (H : ℕ) : ℝ := Real.log (logHeight H)

def markProbability (H : ℕ) (D₀ : ℝ) : ℝ := logHeight H ^ (-D₀)

def walkLength (H : ℕ) (C₀ : ℝ) : ℕ :=
  4 * ⌊(1 / 100000 : ℝ) * logHeight H / (4 * C₀ * logLogHeight H)⌋₊

/-- The indices of the whole dyadic intervals within the prescribed prime range. -/
def bins (H : ℕ) (C₀ : ℝ) : Finset ℕ :=
  let upper := logHeight H ^ (2 * C₀)
  (Finset.range (⌊upper⌋₊ + 1)).filter fun i =>
    logHeight H ^ C₀ ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ (i + 1) ≤ upper

def binPrimes (i : ℕ) : Finset Nat.Primes :=
  ((Finset.range (2 ^ (i + 1) + 1)).filter fun p => 2 ^ i < p).subtype Nat.Prime

def pool (H : ℕ) (C₀ : ℝ) : Finset Nat.Primes :=
  (bins H C₀).biUnion binPrimes

def binCount (H : ℕ) (C₀ : ℝ) : ℕ := (bins H C₀).card

def binSize (i : ℕ) : ℕ := (binPrimes i).card

def binLaw (H : ℕ) (C₀ : ℝ) : Measure ℕ := Measure.uniformOfFinset (bins H C₀)

def primeLawInBin (i : ℕ) : Measure Nat.Primes := Measure.uniformOfFinset (binPrimes i)

/-- First choose a bin uniformly, then draw uniformly within that bin. -/
def stepLaw (H : ℕ) (C₀ : ℝ) : Measure Nat.Primes :=
  ∑ i ∈ bins H C₀, ((binCount H C₀ : ℝ≥0∞)⁻¹) • primeLawInBin i

def stepsLaw (H : ℕ) (C₀ : ℝ) (j : ℕ) : Measure (Fin j → Nat.Primes) :=
  Measure.pi fun _ => stepLaw H C₀

def multiplier {j : ℕ} (steps : Fin j → Nat.Primes) : ℕ :=
  ∏ t, (steps t).val

def multiplierLaw (H : ℕ) (C₀ : ℝ) (j : ℕ) : Measure ℕ :=
  Measure.map (multiplier (j := j)) (stepsLaw H C₀ j)

def AdmissibleMultiplier (H : ℕ) (C₀ : ℝ) (b : ℕ) : Prop :=
  ∃ j ≤ walkLength H C₀, ∃ steps : Fin j → (pool H C₀), ∏ t, (steps t).val.val = b

def auxiliaryCount (H : ℕ) : ℕ := ⌊logHeight H ^ (1 / 4 : ℝ)⌋₊

def auxiliaryPrimes (H : ℕ) : Finset Nat.Primes :=
  let upper := logHeight H ^ (1 / 3 : ℝ)
  ((Finset.range (⌊Real.exp upper⌋₊ + 1)).filter fun p : ℕ =>
    logHeight H ^ (1 / 5 : ℝ) < Real.log p ∧ Real.log p ≤ upper).subtype Nat.Prime

/-- Products of exactly the specified number of distinct auxiliary primes. -/
def auxiliaryFactors (H : ℕ) : Finset ℕ :=
  ((auxiliaryPrimes H).powersetCard (auxiliaryCount H)).image fun s => ∏ p ∈ s, p.val

def auxiliaryNormalizer (H : ℕ) : ℝ≥0∞ :=
  ∑ d ∈ auxiliaryFactors H, (d : ℝ≥0∞)⁻¹

def auxiliaryLaw (H : ℕ) : Measure ℕ :=
  (auxiliaryNormalizer H)⁻¹ •
    ∑ d ∈ auxiliaryFactors H, (d : ℝ≥0∞)⁻¹ • Measure.dirac d

/-- Lebesgue measure on the open unit interval, whose length is one. -/
def uniformUnit : Measure ℝ := volume.restrict (Set.Ioo 0 1)

def singleMarkLaw (H : ℕ) (D₀ : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - markProbability H D₀) • Measure.dirac 0 +
    ENNReal.ofReal (markProbability H D₀) • uniformUnit

abbrev Marks (H : ℕ) (C₀ : ℝ) := (↥(pool H C₀)) → ℝ

def marksLaw (H : ℕ) (C₀ D₀ : ℝ) : Measure (Marks H C₀) :=
  Measure.pi fun _ => singleMarkLaw H D₀

/-- The multiplier, auxiliary integer, and marks are mutually independent. -/
def jointLaw (H : ℕ) (C₀ D₀ : ℝ) (j : ℕ) : Measure (ℕ × ℕ × Marks H C₀) :=
  (multiplierLaw H C₀ j).prod ((auxiliaryLaw H).prod (marksLaw H C₀ D₀))

/-- Finite valuation, used on the common conull set of nonzero local coordinates. -/
def valuationNat (p : Nat.Primes) (z : ProfiniteInt) : ℕ := (z p).valuation

open scoped Classical in
def score (H : ℕ) (C₀ : ℝ) (w : Marks H C₀) (z : ProfiniteInt) : ℝ :=
  ∑ p : pool H C₀,
    ((if ProfiniteInt.Divides p.val.val z then w p else 0) +
      ((valuationNat p.val z - 1 : ℕ) : ℝ))

def totalValuation (H : ℕ) (C₀ : ℝ) (z : ProfiniteInt) : ℕ :=
  ∑ p : pool H C₀, valuationNat p.val z

def totalValuationAtLeastOne (H : ℕ) (C₀ : ℝ) (z : ProfiniteInt) : ℕ :=
  max 1 (totalValuation H C₀ z)

def memBinsStatement : Prop :=
  ∀ (H : ℕ) (C₀ : ℝ) (i : ℕ),
    i ∈ bins H C₀ ↔
      logHeight H ^ C₀ ≤ (2 : ℝ) ^ i ∧ (2 : ℝ) ^ (i + 1) ≤ logHeight H ^ (2 * C₀)

def memBinPrimesStatement : Prop :=
  ∀ (i : ℕ) (p : Nat.Primes), p ∈ binPrimes i ↔ 2 ^ i < p.val ∧ p.val ≤ 2 ^ (i + 1)

def memAuxiliaryPrimesStatement : Prop :=
  ∀ (H : ℕ) (p : Nat.Primes), p ∈ auxiliaryPrimes H ↔
    logHeight H ^ (1 / 5 : ℝ) < Real.log p.val ∧ Real.log p.val ≤ logHeight H ^ (1 / 3 : ℝ)

def stepLawProbabilityStatement : Prop :=
  ∀ (H : ℕ) (C₀ : ℝ), (bins H C₀).Nonempty →
    (∀ i ∈ bins H C₀, (binPrimes i).Nonempty) → IsProbabilityMeasure (stepLaw H C₀)

def multiplierLawProbabilityStatement : Prop :=
  ∀ (H : ℕ) (C₀ : ℝ) (j : ℕ), (bins H C₀).Nonempty →
    (∀ i ∈ bins H C₀, (binPrimes i).Nonempty) →
    IsProbabilityMeasure (multiplierLaw H C₀ j)

def multiplierLawZeroStatement : Prop :=
  ∀ (H : ℕ) (C₀ : ℝ), multiplierLaw H C₀ 0 = Measure.dirac 1

def auxiliaryLawProbabilityStatement : Prop :=
  ∀ H : ℕ, (auxiliaryFactors H).Nonempty → IsProbabilityMeasure (auxiliaryLaw H)

def auxiliaryLawSingletonStatement : Prop :=
  ∀ H d : ℕ, auxiliaryLaw H {d} =
    if d ∈ auxiliaryFactors H then (auxiliaryNormalizer H)⁻¹ * (d : ℝ≥0∞)⁻¹ else 0

def singleMarkLawProbabilityStatement : Prop :=
  ∀ (H : ℕ) (D₀ : ℝ), markProbability H D₀ ∈ Set.Icc 0 1 →
    IsProbabilityMeasure (singleMarkLaw H D₀)

def singleMarkLawZeroStatement : Prop :=
  ∀ (H : ℕ) (D₀ : ℝ), singleMarkLaw H D₀ {0} = ENNReal.ofReal (1 - markProbability H D₀)

def singleMarkLawPositiveStatement : Prop :=
  ∀ (H : ℕ) (D₀ : ℝ), singleMarkLaw H D₀ (Set.Ioo 0 1) = ENNReal.ofReal (markProbability H D₀)

def valuationNatCorrectStatement : Prop :=
  ∀ (p : Nat.Primes) (z : ProfiniteInt), z p ≠ 0 →
    LocalUniformity.Compatible.valuation p.val (z p) = ((valuationNat p z : ℕ) : ℤ)

def translatedCoordinatesNonzeroStatement : Prop :=
  ∀ᵐ z ∂ProfiniteInt.haar, ∀ (i : ℤ) (p : Nat.Primes), (z + (i : ProfiniteInt)) p ≠ 0

-- Declaration types for the definition bindings.
abbrev logHeightType := ℕ → ℝ
abbrev logLogHeightType := ℕ → ℝ
abbrev markProbabilityType := ℕ → ℝ → ℝ
abbrev walkLengthType := ℕ → ℝ → ℕ
abbrev binsType := ℕ → ℝ → Finset ℕ
abbrev binPrimesType := ℕ → Finset Nat.Primes
abbrev poolType := ℕ → ℝ → Finset Nat.Primes
abbrev binCountType := ℕ → ℝ → ℕ
abbrev binSizeType := ℕ → ℕ
abbrev binLawType := ℕ → ℝ → Measure ℕ
abbrev primeLawInBinType := ℕ → Measure Nat.Primes
abbrev stepLawType := ℕ → ℝ → Measure Nat.Primes
abbrev stepsLawType := ∀ (H : ℕ) (C₀ : ℝ) (j : ℕ), Measure (Fin j → Nat.Primes)
abbrev multiplierType := ∀ {j : ℕ}, (Fin j → Nat.Primes) → ℕ
abbrev multiplierLawType := ℕ → ℝ → ℕ → Measure ℕ
abbrev AdmissibleMultiplierType := ℕ → ℝ → ℕ → Prop
abbrev auxiliaryCountType := ℕ → ℕ
abbrev auxiliaryPrimesType := ℕ → Finset Nat.Primes
abbrev auxiliaryFactorsType := ℕ → Finset ℕ
abbrev auxiliaryNormalizerType := ℕ → ℝ≥0∞
abbrev auxiliaryLawType := ℕ → Measure ℕ
abbrev uniformUnitType := Measure ℝ
abbrev singleMarkLawType := ℕ → ℝ → Measure ℝ
abbrev MarksType := ℕ → ℝ → Type
abbrev marksLawType := ∀ (H : ℕ) (C₀ D₀ : ℝ), Measure (Marks H C₀)
abbrev jointLawType := ∀ (H : ℕ) (C₀ D₀ : ℝ) (j : ℕ), Measure (ℕ × ℕ × Marks H C₀)
abbrev valuationNatType := Nat.Primes → ProfiniteInt → ℕ
abbrev scoreType := ∀ (H : ℕ) (C₀ : ℝ), Marks H C₀ → ProfiniteInt → ℝ
abbrev totalValuationType := ℕ → ℝ → ProfiniteInt → ℕ
abbrev totalValuationAtLeastOneType := ℕ → ℝ → ProfiniteInt → ℕ

end

end OrdinaryV89.CodingDrawsSpec
