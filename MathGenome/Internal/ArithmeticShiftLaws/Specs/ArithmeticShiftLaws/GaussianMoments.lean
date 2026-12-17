import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.CountModel
import Mathlib.Probability.Distributions.Gaussian.Real

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace ArithmeticShiftLaws.GaussianMomentsSpec

open CountModelSpec CountRowsSpec

noncomputable section

/-- A good prime has a distinct root for each of the retained primitive forms. -/
def goodPrimeRootsStatement : Prop :=
  ∀ (S : Finset ℚ) (q : ℕ+) (p : Nat.Primes), IsGoodCountPrime S q p →
    ∃ root : ℚ → ZMod p.val, Set.InjOn root (↑S : Set ℚ) ∧
      ∀ s ∈ S, ∀ R : PrimeResidues, modelPrimeHit s p R = if R p = root s then 1 else 0

def primeContributionCenteredStatement : Prop :=
  ∀ (S : Finset ℚ) (q : ℕ+) (v : ℚ → ℝ) (p : Nat.Primes), IsGoodCountPrime S q p →
    (∫ R, modelPrimeContribution S v p R ∂independentPrimeResidues.toMeasure) = 0

def primeContributionVarianceStatement : Prop :=
  ∀ (S : Finset ℚ) (q : ℕ+) (v : ℚ → ℝ) (p : Nat.Primes), IsGoodCountPrime S q p →
    (∫ R, modelPrimeContribution S v p R ^ 2 ∂independentPrimeResidues.toMeasure) =
      (∑ s ∈ S, v s ^ 2) / (p.val : ℝ) - (∑ s ∈ S, v s) ^ 2 / (p.val : ℝ) ^ 2

/-- The constant in the single-prime moment estimate is uniform in the prime and modulus. -/
def primeContributionAbsMomentStatement : Prop :=
  ∀ (S : Finset ℚ) (v : ℚ → ℝ) (r : ℕ), 2 ≤ r →
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (q : ℕ+) (p : Nat.Primes), IsGoodCountPrime S q p →
        (∫ R, |modelPrimeContribution S v p R| ^ r ∂independentPrimeResidues.toMeasure) ≤
          C / (p.val : ℝ)

/-- Fixed prime exclusions and omission of the Poisson band preserve the leading reciprocal mass. -/
def retainedReciprocalMassStatement : Prop :=
  ∀ (q : ℕ+) (S : Finset ℚ) (omitBand : Option ℝ),
    (∀ θ, omitBand = some θ → 0 < θ) →
    Tendsto (fun N =>
      (∑ p ∈ retainedCountPrimes N q S omitBand, (1 : ℝ) / p.val) /
        countPrimeReciprocalSum N) atTop (𝓝 1)

/-- Convergence of all ordinary moments of the normalized independent-prime sum,
including the degenerate normal at variance zero. -/
def modelGaussianMomentsStatement : Prop :=
  ∀ (q : ℕ+) (S : Finset ℚ) (omitBand : Option ℝ) (v : ℚ → ℝ) (r : ℕ),
    (∀ θ, omitBand = some θ → 0 < θ) →
    Tendsto (fun N =>
      ∫ R, modelTruncatedCountSum N q S omitBand v R ^ r
        ∂independentPrimeResidues.toMeasure) atTop
      (𝓝 (∫ x, x ^ r ∂gaussianReal 0 (Real.toNNReal (∑ s ∈ S, v s ^ 2))))

end

end ArithmeticShiftLaws.GaussianMomentsSpec
