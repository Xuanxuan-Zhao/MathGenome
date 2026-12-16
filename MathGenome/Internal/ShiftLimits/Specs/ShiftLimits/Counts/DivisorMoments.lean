import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Counts.BernoulliMoments
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter Finset Matrix
open scoped Topology RealInnerProductSpace

namespace ShiftLimits.DivisorMomentsSpec

noncomputable section

/-- The finite average over the positive sample interval. -/
def prefixAverage (N : ℕ+) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ range (N : ℕ), f (n + 1)) / (N : ℝ)

/-- A scalar centered divisibility sum. -/
def divisorSum (P : Finset ℕ) (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, c p * ((if p ∣ n then 1 else 0) - (1 : ℝ) / p)

def retainedPrimes (N : ℕ+) (δ : ℝ) : Finset ℕ :=
  MarksSpec.primesUpTo ⌊(N : ℝ) ^ δ⌋₊

def comparisonStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d)
    (v : MarksSpec.MarkVector d) (ℓ : ℕ), 1 ≤ ℓ →
    ∀ δ : ℝ, 0 < δ → δ < 1 / (4 * (ℓ : ℝ)) →
    ∀ j : ℕ, j ≤ 2 * ℓ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        let P := retainedPrimes (N i) δ
        let c := fun p => ⟪v, data.marks i p⟫
        |prefixAverage (N i) (fun n => divisorSum P c n ^ j) -
          BernoulliMomentsSpec.moment P c j| ≤ C * (N i : ℝ) ^ ((j : ℝ) * δ - 1)

def convergenceStatement : Prop :=
  ∀ {N : ℕ → ℕ+} {d : ℕ} (data : MarksSpec.MarkData N d)
    (v : MarksSpec.MarkVector d),
    let variance := v ⬝ᵥ data.covariance *ᵥ v
    let moment := fun (k i : ℕ) => prefixAverage (N i)
      (fun n => ⟪v, MarksSpec.centeredMarkSum (N i) (data.marks i) n⟫ ^ k)
    (∀ k : ℕ, Tendsto (moment (2 * k + 1)) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (moment (2 * k)) atTop
      (𝓝 (((2 * k).factorial : ℝ) * variance ^ k / (2 ^ k * (k.factorial : ℝ)))))

end

end ShiftLimits.DivisorMomentsSpec
