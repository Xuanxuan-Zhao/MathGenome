import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.JointCounts
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ShiftLimits.ThresholdsSpec

open MarksSpec

noncomputable section

/-- Primes in a real interval open at its lower endpoint. -/
def intervalPrimes (x y : ℝ) : Finset ℕ :=
  (primesUpTo ⌊y⌋₊).filter (fun p => x < (p : ℝ) ∧ (p : ℝ) ≤ y)

/-- Unit count vector indicating the bin containing the unique large divisor. -/
def unitCount {r : ℕ} (a : Fin r) : PrimeCountVector r :=
  fun b => if b = a then 1 else 0

/-- The exact, unshifted categorical law for disjoint bins above the square root. -/
def finiteLargeCountsStatement : Prop :=
  ∀ (N : ℕ+) {r : ℕ} (B : Fin r → Finset ℕ),
    Pairwise (fun a b => Disjoint (B a) (B b)) →
    (∀ a, B a ⊆ intervalPrimes ((N : ℝ) ^ (1 / 2 : ℝ)) N) →
    (∀ n ∈ Set.Icc 1 (N : ℕ), countVector B n = 0 ∨
      ∃ a, countVector B n = unitCount a) ∧
    (∀ a, (CountTightnessSpec.countLaw N B : Measure (PrimeCountVector r)) {unitCount a} =
      ENNReal.ofReal (∑ p ∈ B a, ((N : ℕ) / p : ℕ) / (N : ℝ))) ∧
    (CountTightnessSpec.countLaw N B : Measure (PrimeCountVector r)) {0} =
      ENNReal.ofReal (1 - ∑ a, ∑ p ∈ B a, ((N : ℕ) / p : ℕ) / (N : ℝ))

/-- The limiting categorical law and the iid process of counts and marks. -/
def largeCountsLimit {N : ℕ → ℕ+} {r d : ℕ} (B : ℕ → Fin r → Finset ℕ)
    (M : MarkData N d) (outside : ℕ → ℤ → PrimeCountVector r × MarkVector d)
    (m : Fin r → ℝ) : Prop :=
    ∃ ρ : ProbabilityMeasure (PrimeCountVector r),
      (∀ a, (ρ : Measure (PrimeCountVector r)) {unitCount a} = ENNReal.ofReal (m a)) ∧
      (ρ : Measure (PrimeCountVector r)) {0} = ENNReal.ofReal (1 - ∑ a, m a) ∧
      (ρ : Measure (PrimeCountVector r)) {x | x = 0 ∨ ∃ a, x = unitCount a} = 1 ∧
      (∀ a b, a ≠ b → 0 < m a → 0 < m b →
        (ρ : Measure (PrimeCountVector r)) {x | x a = 1 ∧ x b = 1} ≠
        (ρ : Measure (PrimeCountVector r)) {x | x a = 1} *
        (ρ : Measure (PrimeCountVector r)) {x | x b = 1}) ∧
      ProcessSpec.WeakConverges atTop
        (fun j => CountTightnessSpec.countLaw (N j) (B j)) ρ ∧
      ProcessSpec.WeakConverges atTop
        (fun j => JointCountsSpec.processLaw (N j) (B j) (M.marks j) (outside j))
        (JointCountsSpec.limitLaw ρ M.covariance)

/-- Arbitrary disjoint moving subsets of the primes in `(√N,N]`. -/
def largeCountProcessStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {r d : ℕ} (B : ℕ → Fin r → Finset ℕ) (M : MarkData N d)
    (outside : ℕ → ℤ → PrimeCountVector r × MarkVector d) (m : Fin r → ℝ),
    (∀ j, Pairwise (fun a b => Disjoint (B j a) (B j b))) →
    (∀ j a, B j a ⊆ intervalPrimes ((N j : ℝ) ^ (1 / 2 : ℝ)) (N j)) →
    (∀ a, Tendsto (fun j => reciprocalPrimeMass (B j a)) atTop (𝓝 (m a))) →
    largeCountsLimit B M outside m

/-- Both reciprocal mass and the ordinary probability of a divisor in the bin. -/
def powerBinStatement : Prop :=
  ∀ u v : ℝ, 1 / 2 ≤ u → u ≤ v → v ≤ 1 →
    Tendsto (fun N : ℕ => reciprocalPrimeMass
      (intervalPrimes ((N : ℝ) ^ u) ((N : ℝ) ^ v))) atTop (𝓝 (Real.log (v / u))) ∧
    Tendsto (fun N : ℕ => ∑ p ∈ intervalPrimes ((N : ℝ) ^ u) ((N : ℝ) ^ v),
      (N / p : ℕ) / (N : ℝ)) atTop (𝓝 (Real.log (v / u)))

/-- Shrinking reciprocal mass for the interval used to change the normalization. -/
def scaledPowerBinStatement : Prop :=
  ∀ u δ : ℝ, 1 / 2 ≤ u → u ≤ 1 → 0 < δ → δ ≤ 1 →
    Tendsto (fun N : ℕ => reciprocalPrimeMass
      (intervalPrimes ((δ * N) ^ u) ((N : ℝ) ^ u))) atTop (𝓝 0)

/-- The sample event on the prefix. At an out-of-range shifted argument the
per-site truth value may be prescribed freely. -/
def thresholdEvent {d : ℕ} (N : ℕ+) (b : ℕ → MarkVector d) (H : Finset ℤ)
    (E : H → Set (MarkVector d)) (test : H → ℕ → Prop)
    (outside : ℤ → ℤ → Prop) : Set ℕ :=
  {n | ∀ h : H, let m := (n : ℤ) + h
       if 1 ≤ m ∧ m ≤ ((N : ℕ) : ℤ) then
         test h m.toNat ∧ centeredMarkSum N b m.toNat ∈ E h
       else outside h m}

def thresholdLimit {d : ℕ} (covariance : MarkCovariance d) (H : Finset ℤ)
    (u : H → ℝ) (E : H → Set (MarkVector d)) : ℝ :=
  ∏ h, (1 + Real.log (u h)) * (markGaussian covariance : Measure (MarkVector d)).real (E h)

def thresholdConvergence {d : ℕ} {N : ℕ → ℕ+} (M : MarkData N d)
    (test : (j : ℕ) → (H : Finset ℤ) → (H → ℝ) → H → ℕ → Prop) : Prop :=
  ∀ (H : Finset ℤ) (u : H → ℝ) (E : H → Set (MarkVector d))
    (outside : ℕ → ℤ → ℤ → Prop),
    (∀ h, 1 / 2 ≤ u h ∧ u h ≤ 1) →
    (∀ h, MeasurableSet (E h) ∧
      (markGaussian M.covariance : Measure (MarkVector d)) (frontier (E h)) = 0) →
    Tendsto (fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ).real
      (thresholdEvent (N j) (M.marks j) H E (test j H u) (outside j)))
      atTop (𝓝 (thresholdLimit M.covariance H u E))

def cutoffThresholdStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d),
    thresholdConvergence M
      (fun j _ u h n => (largestPrimeFactor n : ℝ) ≤ (N j : ℝ) ^ (u h))

/-- The unsplit square-root bin at any finite set of distinct shifts. -/
def noLargePrimeStatement : Prop :=
  ∀ (N : ℕ → ℕ+) (H : Finset ℤ) (outside : ℕ → ℤ → ℤ → Prop),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => (ProcessSpec.uniformPrefix (N j) : Measure ℕ).real
      (thresholdEvent (N j) (fun _ => (0 : MarkVector 0)) H (fun _ => Set.univ)
        (fun _ n => (largestPrimeFactor n : ℝ) ≤ (N j : ℝ) ^ (1 / 2 : ℝ)) (outside j)))
      atTop (𝓝 ((1 - Real.log 2) ^ H.card))

def argumentThresholdStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d),
    thresholdConvergence M
      (fun _ _ u h n => (largestPrimeFactor n : ℝ) ≤ (n : ℝ) ^ (u h))

def rankedThresholdStatement : Prop :=
  (∀ (n : ℕ) (u : ℝ), 1 ≤ n → 1 / 2 ≤ u → u ≤ 1 →
    ((largestPrimeFactor n : ℝ) ≤ (n : ℝ) ^ u ↔ ListsSpec.primeFactorLengths n 0 ≤ u)) ∧
  ∀ {N : ℕ → ℕ+} {d : ℕ} (M : MarkData N d),
    thresholdConvergence M (fun _ _ u h n => ListsSpec.primeFactorLengths n 0 ≤ u h)

end

end ShiftLimits.ThresholdsSpec
