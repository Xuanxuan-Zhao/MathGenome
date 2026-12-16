import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase
import Mathlib.Analysis.Real.Sqrt

open Filter Finset
open scoped BigOperators Topology

namespace ShiftLimits.Mixing.LargePrimeSignSpec

noncomputable section
open Classical

/-- The primes in the moving interval `(√N,N]`. -/
def band (N : ℕ) : Finset ℕ :=
  LocalUniformity.primesUpTo (N : ℝ) \ LocalUniformity.primesUpTo (Real.sqrt N)

def movingPhase (N : ℕ) : Phase :=
  Phase.ofPrimeValues fun p ↦ if p ∈ band N then -1 else 1

def twoAdicPhase : Phase :=
  Phase.ofPrimeValues fun p ↦ if p = 2 then -1 else 1

def hasLargePrime (N n : ℕ) : Prop := ∃ p ∈ band N, p ∣ n

/-- Probability of a prefix event for the uniform draw from `{1,…,N}`. -/
def prefixProbability (N : ℕ) (E : ℕ → Prop) : ℝ :=
  (((Icc 1 N).filter E).card : ℝ) / (N : ℝ)

def movingPhaseType := ℕ → Phase
def twoAdicPhaseType := Phase

def divisorCount : Prop :=
  ∀ N n : ℕ, 0 < n → n ≤ N → ((band N).filter (· ∣ n)).card ≤ 1

def indicator : Prop :=
  ∀ N n : ℕ, 0 < n → n ≤ N →
    (1 - (movingPhase N n : ℂ)) / 2 =
      if hasLargePrime N n then 1 else 0

def firstSite : Prop :=
  (∀ N : ℕ, 0 < N →
    prefixProbability N (fun n ↦ movingPhase N n = -1) =
      (∑ p ∈ band N, ((N / p : ℕ) : ℝ)) / (N : ℝ)) ∧
  Tendsto (fun N ↦ prefixProbability N (fun n ↦ movingPhase N n = -1))
    atTop (𝓝 (Real.log 2))

def rowProperties : Prop :=
  Phase.PrimeConvergence movingPhase ∧
    Phase.BoundedPrimeDistance id movingPhase ∧
    Tendsto (fun N ↦ Phase.delta N (movingPhase N) 1) atTop (𝓝 (4 * Real.log 2))

/-- Any assignment of the divisor event off the sampled interval yields the
same finite-dimensional limit. -/
def shiftPatterns : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ) (b : Fin k → Bool) (E : ℕ → ℤ → Prop),
    Function.Injective h →
    (∀ (N : ℕ) (m : ℤ), 0 < m → m ≤ N → (E N m ↔ hasLargePrime N m.toNat)) →
    Tendsto (fun N ↦ prefixProbability N
      (fun n ↦ ∀ i, E N ((n : ℤ) + h i) ↔ b i = true)) atTop
      (𝓝 (∏ i, if b i then Real.log 2 else 1 - Real.log 2))

def adjacent : Prop :=
  Tendsto (fun N ↦ prefixProbability N (fun n ↦ hasLargePrime N n ∧ hasLargePrime N (n + 1)))
    atTop (𝓝 ((Real.log 2) ^ 2)) ∧
  ∀ N n p : ℕ, p ∈ band N → ¬ (p ∣ n ∧ p ∣ n + 1)

def absence : Prop :=
  ∀ {k : ℕ} (h : Fin k → ℤ) (E : ℕ → ℤ → Prop),
    Function.Injective h →
    (∀ (N : ℕ) (m : ℤ), 0 < m → m ≤ N → (E N m ↔ hasLargePrime N m.toNat)) →
    Tendsto (fun N ↦ prefixProbability N (fun n ↦ ∀ i, ¬ E N ((n : ℤ) + h i)))
      atTop (𝓝 ((1 - Real.log 2) ^ k))

def fixedContrast : Prop :=
  (∀ n : ℕ, twoAdicPhase n = (-1 : Circle) ^ n.factorization 2) ∧
  Phase.BoundedPrimeDistance id (fun _ ↦ twoAdicPhase) ∧
  ¬ Phase.PrimeConvergence (fun _ ↦ twoAdicPhase) ∧
  Tendsto (fun N ↦ prefixProbability N (fun n ↦ twoAdicPhase n = -1)) atTop (𝓝 (1 / 3)) ∧
  ∀ n : ℕ, ¬ (twoAdicPhase n = -1 ∧ twoAdicPhase (n + 1) = -1)

end
end ShiftLimits.Mixing.LargePrimeSignSpec
