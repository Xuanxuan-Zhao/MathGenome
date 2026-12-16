import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

open scoped BigOperators

namespace ShiftLimits.ValuationCostSpec

noncomputable section

/-- Uniform average over the positive integer prefix. -/
def average (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 N, f n) / (N : ℝ)

/-- Number of copies of a prime after deleting its first occurrence, if present. -/
def excess (p n : ℕ) : ℕ :=
  n.factorization p - if p ∣ n then 1 else 0

def primesUpTo (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter Nat.Prime

def primeCost (N : ℕ) (a b : Phase) : ℝ :=
  ∑ p ∈ primesUpTo N, ‖(a p : ℂ) - (b p : ℂ)‖ / ((p : ℝ) - 1)

def indicatorCost (S : Finset ℕ) (a : Phase) : ℝ :=
  ∑ p ∈ S, ‖1 - (a p : ℂ)‖ / ((p : ℝ) * ((p : ℝ) - 1))

def indicatorError (S : Finset ℕ) (a : Phase) (n : ℕ) : ℝ :=
  ‖(∏ p ∈ S, (a p : ℂ) ^ n.factorization p) -
    ∏ p ∈ S, if p ∣ n then (a p : ℂ) else 1‖

def valuationMean : Prop :=
  ∀ (N p : ℕ), 0 < N → p.Prime →
    average N (fun n ↦ (n.factorization p : ℝ)) ≤ 1 / ((p : ℝ) - 1)

def excessMean : Prop :=
  ∀ (N p : ℕ), 0 < N → p.Prime →
    average N (fun n ↦ (excess p n : ℝ)) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1))

/-- The interval translated by the shift is contained in the positive prefix up to
`N + h.toNat` once nonpositive arguments are discarded. -/
def shiftedValuationMean : Prop :=
  ∀ (N p : ℕ) (h : ℤ), 0 < N → p.Prime →
    average N (fun n ↦ (((n : ℤ) + h).toNat.factorization p : ℝ)) ≤
      ((N + h.toNat : ℕ) : ℝ) / (N : ℝ) * (1 / ((p : ℝ) - 1))

def shiftedValuationMeanWithinCutoff : Prop :=
  ∀ (N p : ℕ) (h : ℤ), 0 < N → p.Prime → h.natAbs ≤ N →
    average N (fun n ↦ (((n : ℤ) + h).toNat.factorization p : ℝ)) ≤
      2 / ((p : ℝ) - 1)

def phaseMeanError : Prop :=
  ∀ (N : ℕ) (a b : Phase), 0 < N →
    average N (fun n ↦ ‖(a n : ℂ) - (b n : ℂ)‖) ≤ primeCost N a b

def indicatorMeanError : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ) (a : Phase), 0 < N → (∀ p ∈ S, Nat.Prime p) →
    average N (indicatorError S a) ≤ indicatorCost S a

def shiftedPhaseMeanError : Prop :=
  ∀ (N : ℕ) (h : ℤ) (a b : Phase), 0 < N →
    average N (fun n ↦ ‖a.zeroExtend ((n : ℤ) + h) - b.zeroExtend ((n : ℤ) + h)‖) ≤
      ((N + h.toNat : ℕ) : ℝ) / (N : ℝ) * primeCost (N + h.toNat) a b

def shiftedIndicatorMeanError : Prop :=
  ∀ (N : ℕ) (h : ℤ) (S : Finset ℕ) (a : Phase), 0 < N → (∀ p ∈ S, Nat.Prime p) →
    average N (fun n ↦ if 0 < (n : ℤ) + h then indicatorError S a ((n : ℤ) + h).toNat
                      else 0) ≤
      ((N + h.toNat : ℕ) : ℝ) / (N : ℝ) * indicatorCost S a

/-- Endpoint loss for bounded errors, including both types of phase error. -/
def endpointMeanError : Prop :=
  ∀ (N : ℕ) (h : ℤ) (f : ℤ → ℝ) (B : ℝ), 0 < N → (∀ n, 0 ≤ f n) →
    (∀ n, f n ≤ B) →
    |average N (fun n ↦ f ((n : ℤ) + h)) - average N (fun n ↦ f (n : ℤ))| ≤
      B * (h.natAbs : ℝ) / (N : ℝ)

end
end ShiftLimits.ValuationCostSpec
