import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Process
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Probability.Distributions.Gaussian.Multivariate

open Filter MeasureTheory
open scoped BigOperators Topology

namespace ShiftLimits.MarksSpec

noncomputable section

abbrev PrimeCountVector (r : ℕ) := Fin r → ℕ
abbrev MarkVector (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev MarkCovariance (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

/-- Positive prime indices at most the cutoff. -/
def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter Nat.Prime

def countBinsUnion {r : ℕ} (B : Fin r → Finset ℕ) : Finset ℕ :=
  Finset.univ.biUnion B

def reciprocalPrimeMass (B : Finset ℕ) : ℝ :=
  ∑ p ∈ B, (1 : ℝ) / p

/-- The count hypotheses in (8.1), with the bounded mass recorded by a
single bound for the sequence. -/
structure CountData (N : ℕ → ℕ+) (r : ℕ) where
  threshold : ℕ → ℝ
  bins : ℕ → Fin r → Finset ℕ
  cutoff_tendsto : Tendsto (fun j => (N j : ℕ)) atTop atTop
  threshold_tendsto : Tendsto threshold atTop atTop
  disjoint_bins : ∀ j, Pairwise (fun a b => Disjoint (bins j a) (bins j b))
  prime_mem : ∀ j a p, p ∈ bins j a →
    p.Prime ∧ threshold j < (p : ℝ) ∧ p ≤ (N j : ℕ)
  mass_bounded : ∃ C : ℝ, ∀ j, reciprocalPrimeMass (countBinsUnion (bins j)) ≤ C

/-- Maximum prime mark norm, taken to be zero when there are no primes. -/
def maxPrimeMarkNorm {d : ℕ} (N : ℕ) (b : ℕ → MarkVector d) : ℝ :=
  ↑((primesUpTo N).sup fun p => ‖b p‖₊)

/-- The reciprocal-prime-weighted sum of outer products in (8.1). -/
def primeMarkSecondMoment {d : ℕ} (N : ℕ) (b : ℕ → MarkVector d) : MarkCovariance d :=
  Matrix.of fun i k => ∑ p ∈ primesUpTo N, b p i * b p k / (p : ℝ)

/-- The mark hypotheses in (8.1). All limits of matrices are expressed entrywise. -/
structure MarkData (N : ℕ → ℕ+) (d : ℕ) where
  marks : ℕ → ℕ → MarkVector d
  covariance : MarkCovariance d
  cutoff_tendsto : Tendsto (fun j => (N j : ℕ)) atTop atTop
  max_norm_tendsto : Tendsto (fun j => maxPrimeMarkNorm (N j) (marks j)) atTop (𝓝 0)
  second_moment_tendsto : ∀ i k,
    Tendsto (fun j => primeMarkSecondMoment (N j) (marks j) i k) atTop (𝓝 (covariance i k))

/-- The number of primes in the given bin that divide the sample. -/
def primeCount (B : Finset ℕ) (n : ℕ) : ℕ :=
  ∑ p ∈ B, if p ∣ n then 1 else 0

def countVector {r : ℕ} (B : Fin r → Finset ℕ) (n : ℕ) : PrimeCountVector r :=
  fun a => primeCount (B a) n

/-- The total count (D_*) is the sum over the bins. -/
def totalPrimeCount {r : ℕ} (counts : PrimeCountVector r) : ℕ :=
  ∑ a, counts a

def centeredMarkSum {d : ℕ} (N : ℕ) (b : ℕ → MarkVector d) (n : ℕ) : MarkVector d :=
  ∑ p ∈ primesUpTo N, ((if p ∣ n then (1 : ℝ) else 0) - (1 : ℝ) / p) • b p

/-- Extend an observation on `[1,N]` by any prescribed values on its complement. -/
def extendObservation {E : Type*} (N : ℕ+) (inside : ℕ → E)
    (outside : ProcessSpec.Path E) : ProcessSpec.Path E :=
  fun m => if 1 ≤ m ∧ m ≤ ((N : ℕ) : ℤ) then inside m.toNat else outside m

def countRow {r : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ)
    (outside : ProcessSpec.Path (PrimeCountVector r)) : ProcessSpec.Path (PrimeCountVector r) :=
  extendObservation N (countVector B) outside

def markRow {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d)
    (outside : ProcessSpec.Path (MarkVector d)) : ProcessSpec.Path (MarkVector d) :=
  extendObservation N (centeredMarkSum N b) outside

/-- The path of `(D_h,G_h)` for a starting point `n` sampled using `uniformPrefix N`. -/
def shiftedCountMarks {r d : ℕ} (N : ℕ+) (B : Fin r → Finset ℕ) (b : ℕ → MarkVector d)
    (outside : ProcessSpec.Path (PrimeCountVector r × MarkVector d)) (n : ℕ) :
    ProcessSpec.Path (PrimeCountVector r × MarkVector d) :=
  ProcessSpec.shiftedRow
    (extendObservation N (fun m => (countVector B m, centeredMarkSum N b m)) outside) n

/-- The centered Gaussian law, allowing a singular covariance and dimension zero. -/
def markGaussian {d : ℕ} (covariance : MarkCovariance d) : ProbabilityMeasure (MarkVector d) :=
  ⟨ProbabilityTheory.multivariateGaussian 0 covariance, inferInstance⟩

/-- The number `ω(n)` of distinct prime divisors of the positive integer `n`. -/
def distinctPrimeCount (n : ℕ) : ℕ :=
  n.primeFactors.card

/-- The largest prime factor `P⁺(n)`, with value one at `n = 1`. -/
def largestPrimeFactor (n : ℕ) : ℕ :=
  max 1 (n.primeFactors.sup id)

def largestPrimeFactorOneStatement : Prop :=
  largestPrimeFactor 1 = 1

set_option linter.checkUnivs false

abbrev PrimeCountVectorType := type_of% @PrimeCountVector
abbrev MarkVectorType := type_of% @MarkVector
abbrev MarkCovarianceType := type_of% @MarkCovariance
abbrev primesUpToType := type_of% @primesUpTo
abbrev countBinsUnionType := type_of% @countBinsUnion
abbrev reciprocalPrimeMassType := type_of% @reciprocalPrimeMass
abbrev countDataValue := @CountData
abbrev CountDataType := type_of% @countDataValue
abbrev maxPrimeMarkNormType := type_of% @maxPrimeMarkNorm
abbrev primeMarkSecondMomentType := type_of% @primeMarkSecondMoment
abbrev markDataValue := @MarkData
abbrev MarkDataType := type_of% @markDataValue
abbrev primeCountType := type_of% @primeCount
abbrev countVectorType := type_of% @countVector
abbrev totalPrimeCountType := type_of% @totalPrimeCount
abbrev centeredMarkSumType := type_of% @centeredMarkSum
abbrev extendObservationType := type_of% @extendObservation
abbrev countRowType := type_of% @countRow
abbrev markRowType := type_of% @markRow
abbrev shiftedCountMarksType := type_of% @shiftedCountMarks
abbrev markGaussianType := type_of% @markGaussian
abbrev distinctPrimeCountType := type_of% @distinctPrimeCount
abbrev largestPrimeFactorType := type_of% @largestPrimeFactor

end

end ShiftLimits.MarksSpec
