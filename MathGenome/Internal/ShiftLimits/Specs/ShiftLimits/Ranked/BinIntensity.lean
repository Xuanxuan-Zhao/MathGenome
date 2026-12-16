import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology BoundedContinuousFunction

namespace ShiftLimits.BinIntensitySpec

noncomputable section

/-- Size of a prime piece at the common cutoff. -/
def piece (N p : ℕ) : ℝ := Real.log (p : ℝ) / Real.log (N : ℝ)

/-- Primes up to the cutoff whose pieces are strictly above the truncation. -/
def largePrimes (δ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun p => p.Prime ∧ δ < piece N p)

/-- The reciprocal-prime measure on the retained pieces. -/
def primePieceMeasure (δ : ℝ) (N : ℕ) : Measure ℝ :=
  ∑ p ∈ largePrimes δ N, ENNReal.ofReal (p : ℝ)⁻¹ • Measure.dirac (piece N p)

/-- The limiting one-coordinate measure, with density dx/x on (δ, 1]. -/
def pieceDensity (δ : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc δ 1)).withDensity (fun x => ENNReal.ofReal x⁻¹)

/-- The product density restricted to the strict simplex. -/
def simplexIntensity (δ : ℝ) (s : ℕ) : Measure (Fin s → ℝ) :=
  (Measure.pi (fun _ : Fin s => pieceDensity δ)).restrict {x | ∑ i, x i < 1}

/-- The counting measure at one integer on ordered tuples of distinct primes. -/
def distinctTupleCount (δ : ℝ) (N s n : ℕ) : Measure (Fin s → ℝ) := by
  classical
  exact ∑ q : Fin s → ↥(largePrimes δ N),
    if Function.Injective q ∧ ∀ i, (q i : ℕ) ∣ n then
      Measure.dirac (fun i => piece N (q i)) else 0

/-- The mean counting measure under the uniform law on 1, ..., N. -/
def distinctTupleMean (δ : ℝ) (N s : ℕ) : Measure (Fin s → ℝ) :=
  (N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 N, distinctTupleCount δ N s n

/-- The same mean expressed using the exact multiple count for each tuple. -/
def divisorTupleWeights (δ : ℝ) (N s : ℕ) : Measure (Fin s → ℝ) := by
  classical
  exact ∑ q : Fin s → ↥(largePrimes δ N),
    if Function.Injective q then
      (((N / ∏ i, (q i : ℕ) : ℕ) : ℝ≥0∞) / (N : ℝ≥0∞)) •
        Measure.dirac (fun i => piece N (q i)) else 0

/-- Counting measure on ordered distinct entries of the factor list, including
the separate entries of a repeated prime. Reordering the list is immaterial. -/
def factorTupleCount (δ : ℝ) (N s n : ℕ) : Measure (Fin s → ℝ) := by
  classical
  exact ∑ q : Fin s → Fin n.primeFactorsList.length,
    if Function.Injective q ∧ ∀ i, δ < piece N (n.primeFactorsList.get (q i)) then
      Measure.dirac (fun i => piece N (n.primeFactorsList.get (q i))) else 0

/-- The mean counting measure under the uniform law, with factor multiplicities. -/
def factorTupleMean (δ : ℝ) (N s : ℕ) : Measure (Fin s → ℝ) :=
  (N : ℝ≥0∞)⁻¹ • ∑ n ∈ Finset.Icc 1 N, factorTupleCount δ N s n

/-- Probability that some retained prime occurs at least twice. -/
def repeatedLargePrimeProbability (δ : ℝ) (N : ℕ) : ℝ := by
  classical
  exact ((Finset.Icc 1 N).filter (fun n => ∃ p ∈ largePrimes δ N, p ^ 2 ∣ n)).card /
    (N : ℝ)

/-- Weak convergence, tested in the ambient spaces of the retained compact sets. -/
def WeakLimit {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℕ → Measure X) (ν : Measure X) : Prop :=
  ∀ f : X →ᵇ ℝ, Tendsto (fun N => ∫ x, f x ∂μ N) atTop (𝓝 (∫ x, f x ∂ν))

def primePieceMeasureLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → WeakLimit (primePieceMeasure δ) (pieceDensity δ)

def distinctTupleMean_eq_divisorTupleWeightsStatement : Prop :=
  ∀ δ : ℝ, ∀ N s : ℕ, 0 < N →
    distinctTupleMean δ N s = divisorTupleWeights δ N s

def distinctTupleMeanLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ s : ℕ,
    WeakLimit (fun N => distinctTupleMean δ N s) (simplexIntensity δ s)

def repeatedLargePrimeProbabilityLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    Tendsto (repeatedLargePrimeProbability δ) atTop (𝓝 0)

def factorTupleMeanLimitStatement : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ s : ℕ,
    WeakLimit (fun N => factorTupleMean δ N s) (simplexIntensity δ s)

abbrev pieceType := type_of% @piece
abbrev largePrimesType := type_of% @largePrimes
abbrev primePieceMeasureType := type_of% @primePieceMeasure
abbrev pieceDensityType := type_of% @pieceDensity
abbrev simplexIntensityType := type_of% @simplexIntensity
abbrev distinctTupleCountType := type_of% @distinctTupleCount
abbrev distinctTupleMeanType := type_of% @distinctTupleMean
abbrev divisorTupleWeightsType := type_of% @divisorTupleWeights
abbrev factorTupleCountType := type_of% @factorTupleCount
abbrev factorTupleMeanType := type_of% @factorTupleMean
abbrev repeatedLargePrimeProbabilityType := type_of% @repeatedLargePrimeProbability

end

end ShiftLimits.BinIntensitySpec
