import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountRows
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ScaleReadings
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws.CountModelSpec

noncomputable section

/-- The positive integers in the fixed residue and position cell at cutoff `N`.
Using the set of positions directly accommodates all interval endpoint conventions. -/
def countSampleSet (N : ℕ) (q : ℕ+) (r : ZMod q.val) (I : Set ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun n =>
    (n : ZMod q.val) = r ∧ (n : ℝ) / N ∈ I

private theorem uniformProbability {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {S : Finset α} (hS : S.Nonempty) :
    IsProbabilityMeasure (Measure.uniformOfFinset S) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by exact_mod_cast hS.card_ne_zero) (by simp)

/-- The uniform draw within the cell, with a point mass at zero for an empty cell. -/
def countSampleLaw (N : ℕ) (q : ℕ+) (r : ZMod q.val) (I : Set ℝ) :
    ProbabilityMeasure ℕ :=
  if h : (countSampleSet N q r I).Nonempty then
    ⟨Measure.uniformOfFinset (countSampleSet N q r I), uniformProbability h⟩
  else
    ⟨Measure.dirac 0, inferInstance⟩

/-- The Gaussian truncation level, with a finite default when `B_N = 0`. -/
def countTruncationLevel (N : ℕ) : ℝ :=
  if 0 < CountRowsSpec.countPrimeReciprocalSum N then
    (N : ℝ) ^ (1 / (CountRowsSpec.countPrimeReciprocalSum N ^ (1 / 4 : ℝ)))
  else 0

/-- The determinant of the two primitive forms at `s` and `t`. -/
def primitiveDeterminant (s t : ℚ) : ℤ :=
  ((ScaleReadingsSpec.primitiveSlope s : ℕ) : ℤ) * ScaleReadingsSpec.primitiveIntercept t -
  ((ScaleReadingsSpec.primitiveSlope t : ℕ) : ℤ) * ScaleReadingsSpec.primitiveIntercept s

/-- The fixed prime exclusions from the modulus, slopes and nonzero determinants. -/
def IsGoodCountPrime (S : Finset ℚ) (q : ℕ+) (p : Nat.Primes) : Prop :=
  ¬ p.val ∣ q.val ∧
  (∀ s ∈ S, ¬ p.val ∣ (ScaleReadingsSpec.primitiveSlope s : ℕ)) ∧
  (∀ s ∈ S, ∀ t ∈ S, primitiveDeterminant s t ≠ 0 →
    ¬ (p.val : ℤ) ∣ primitiveDeterminant s t)

/-- With `omitBand = some θ`, omit the moving band of parameter `θ` from the Gaussian sum. -/
def retainedCountPrimes (N : ℕ) (q : ℕ+) (S : Finset ℚ)
    (omitBand : Option ℝ) : Finset Nat.Primes := by
  classical
  exact ((Finset.range (⌊countTruncationLevel N⌋₊ + 1)).subtype Nat.Prime).filter fun p =>
    (p.val : ℝ) ≤ countTruncationLevel N ∧ IsGoodCountPrime S q p ∧
    match omitBand with
    | none => True
    | some θ => p.val ∉ CountRowsSpec.poissonPrimeBand θ N

/-- The prime indicators use divisibility of the signed primitive argument. -/
def primitivePrimeHit (s : ℚ) (p : Nat.Primes) (n : ℤ) : ℝ :=
  if (p.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s n then 1 else 0

/-- The centered linear combination at a single prime, denoted by `A_p` in §20. -/
def countPrimeContribution (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes) (n : ℤ) : ℝ :=
  ∑ s ∈ S, v s * (primitivePrimeHit s p n - 1 / (p.val : ℝ))

/-- A residue for every prime, with the same coordinate used for all positions at that prime. -/
abbrev PrimeResidues := (p : Nat.Primes) → ZMod p.val

/-- The uniform law on the complete residue set modulo `p`. -/
def uniformPrimeResidue (p : Nat.Primes) : ProbabilityMeasure (ZMod p.val) := by
  letI : NeZero p.val := ⟨p.prop.ne_zero⟩
  exact ⟨Measure.uniformOfFinset Finset.univ, uniformProbability Finset.univ_nonempty⟩

/-- The product law of the independent uniform residues. -/
def independentPrimeResidues : ProbabilityMeasure PrimeResidues :=
  ⟨Measure.infinitePi (fun p => (uniformPrimeResidue p).toMeasure), inferInstance⟩

/-- Evaluate the same divisibility test at a representative of the sampled residue. -/
def modelPrimeHit (s : ℚ) (p : Nat.Primes) (R : PrimeResidues) : ℝ :=
  primitivePrimeHit s p (R p).val

def modelPrimeContribution (S : Finset ℚ) (v : ℚ → ℝ) (p : Nat.Primes)
    (R : PrimeResidues) : ℝ :=
  countPrimeContribution S v p (R p).val

/-- The normalized retained sum in the integer sample. -/
def truncatedCountSum (N : ℕ) (q : ℕ+) (S : Finset ℚ) (omitBand : Option ℝ)
    (v : ℚ → ℝ) (n : ℕ) : ℝ :=
  (∑ p ∈ retainedCountPrimes N q S omitBand, countPrimeContribution S v p n) /
    Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N)

/-- The corresponding normalized sum in the independent residue model. -/
def modelTruncatedCountSum (N : ℕ) (q : ℕ+) (S : Finset ℚ) (omitBand : Option ℝ)
    (v : ℚ → ℝ) (R : PrimeResidues) : ℝ :=
  (∑ p ∈ retainedCountPrimes N q S omitBand, modelPrimeContribution S v p R) /
    Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N)

/-- The model band count uses the same residue vector as the complementary Gaussian sum. -/
def modelPoissonPrimeCount (θ : ℝ) (N : ℕ) (s : ℚ) (R : PrimeResidues) : ℕ :=
  ∑ p ∈ (CountRowsSpec.poissonPrimeBand θ N).subtype Nat.Prime,
    if (p.val : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s (R p).val then 1 else 0

def countSampleLaw_singletonStatement : Prop :=
  ∀ (N : ℕ) (q : ℕ+) (r : ZMod q.val) (I : Set ℝ),
    (countSampleSet N q r I).Nonempty → ∀ n : ℕ,
      (countSampleLaw N q r I).toMeasure {n} =
        if n ∈ countSampleSet N q r I then
          ((countSampleSet N q r I).card : ℝ≥0∞)⁻¹ else 0

def uniformPrimeResidue_singletonStatement : Prop :=
  ∀ (p : Nat.Primes) (r : ZMod p.val),
    (uniformPrimeResidue p).toMeasure {r} = (p.val : ℝ≥0∞)⁻¹

def independentPrimeResidues_evalStatement : Prop :=
  ∀ p : Nat.Primes,
    independentPrimeResidues.toMeasure.map (fun R : PrimeResidues => R p) =
      (uniformPrimeResidue p).toMeasure

def independentPrimeResidues_independentStatement : Prop :=
  iIndepFun (fun (p : Nat.Primes) (R : PrimeResidues) => R p)
    independentPrimeResidues.toMeasure

abbrev countSampleSetType := type_of% @countSampleSet
abbrev countSampleLawType := type_of% @countSampleLaw
abbrev countTruncationLevelType := type_of% @countTruncationLevel
abbrev primitiveDeterminantType := type_of% @primitiveDeterminant
abbrev IsGoodCountPrimeType := type_of% @IsGoodCountPrime
abbrev retainedCountPrimesType := type_of% @retainedCountPrimes
abbrev primitivePrimeHitType := type_of% @primitivePrimeHit
abbrev countPrimeContributionType := type_of% @countPrimeContribution
abbrev PrimeResiduesType := type_of% @PrimeResidues
abbrev uniformPrimeResidueType := type_of% @uniformPrimeResidue
abbrev independentPrimeResiduesType := type_of% @independentPrimeResidues
abbrev modelPrimeHitType := type_of% @modelPrimeHit
abbrev modelPrimeContributionType := type_of% @modelPrimeContribution
abbrev truncatedCountSumType := type_of% @truncatedCountSum
abbrev modelTruncatedCountSumType := type_of% @modelTruncatedCountSum
abbrev modelPoissonPrimeCountType := type_of% @modelPoissonPrimeCount

end

end ArithmeticShiftLaws.CountModelSpec
