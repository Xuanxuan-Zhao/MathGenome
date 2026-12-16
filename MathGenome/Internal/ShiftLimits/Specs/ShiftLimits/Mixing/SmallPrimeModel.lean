import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.Phase

open Filter
open scoped Topology BigOperators

namespace ShiftLimits.SmallPrimeModel

noncomputable section

/-- Prime cutoff in the small-prime model on the interval (X, 2X]. -/
def cutoff (X : ℝ) : ℝ := Real.exp (Real.log (Real.log X) ^ 2)

/-- The largest exponent whose prime power is retained at prime p. -/
def exponent (R : ℝ) (p : ℕ) : ℕ := ⌊Real.log R / Real.log (p : ℝ)⌋₊

/-- The valuation capped at l, with value l at zero. Counting the divisibility
levels makes this definition periodic even at the zero residue. -/
def cappedValuation (p l : ℕ) (n : ℤ) : ℕ :=
  ((Finset.Icc 1 l).filter fun k ↦ (p : ℤ) ^ k ∣ n).card

/-- Mean on the dyadic interval with normalization 1/X. -/
def intervalMean (X : ℝ) (f : ℕ → ℂ) : ℂ :=
  (∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊, f n) / (X : ℂ)

/-- The joint local factor evaluated at a common residue at the prime. -/
def localFactor {r : ℕ} (p l : ℕ) (b : Fin r → ℤ) (w : Fin r → Phase) (n : ℤ) : ℂ :=
  ∏ i, (w i p : ℂ) ^ cappedValuation p l (n + b i)

/-- Product of the expectations for independent uniform prime-power residues. -/
def modelMean {r : ℕ} (R : ℝ) (b : Fin r → ℤ) (w : Fin r → Phase) : ℂ :=
  ∏ p ∈ LocalUniformity.primesUpTo R,
    (∑ a ∈ Finset.range (p ^ exponent R p),
      localFactor p (exponent R p) b w (a : ℤ)) / ((p ^ exponent R p : ℕ) : ℂ)

/-- The three errors from valuation truncation, CRT endpoints and the stopped expansion. -/
def comparisonError (r : ℕ) (X : ℝ) : ℝ :=
  let R := cutoff X
  let D := ⌊Real.sqrt (Real.log X / Real.log R)⌋₊
  (r : ℝ) * (∑ p ∈ LocalUniformity.primesUpTo R,
    (((p : ℝ) ^ (exponent R p + 1))⁻¹ + X⁻¹)) +
    ((D : ℝ) + 1) * 2 ^ D * R ^ (2 * D) / X +
    (2 * r * (∑ p ∈ LocalUniformity.primesUpTo R, (p : ℝ)⁻¹)) ^ D / (D.factorial : ℝ)

namespace Spec

/-- Uniform comparison before taking the asymptotic limit. -/
def comparisonBound : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ), Function.Injective b →
    ∃ C X₀ : ℝ, 0 < C ∧ 1 < X₀ ∧
      ∀ (X : ℝ), X₀ ≤ X →
        ∀ (w : Fin r → Phase),
          (∀ i p, Nat.Prime p → cutoff X < (p : ℝ) → w i p = 1) →
          ‖intervalMean X (fun n ↦ ∏ i, (w i).zeroExtend ((n : ℤ) + b i)) -
            modelMean (cutoff X) b w‖ ≤ C * comparisonError r X

/-- The comparison applies to varying rows, including a one-site marginal. -/
def comparison : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ), Function.Injective b →
    ∀ (X : ℕ → ℝ) (w : ℕ → Fin r → Phase), Tendsto X atTop atTop →
      (∀ j i p, Nat.Prime p → cutoff (X j) < (p : ℝ) → w j i p = 1) →
      Tendsto (fun j ↦
        intervalMean (X j) (fun n ↦ ∏ i, (w j i).zeroExtend ((n : ℤ) + b i)) -
          modelMean (cutoff (X j)) b (w j)) atTop (𝓝 0)

/-- Explicit marginal form of the same comparison. -/
def marginalComparison : Prop :=
  ∀ (r : ℕ) (b : Fin r → ℤ) (X : ℕ → ℝ) (w : ℕ → Fin r → Phase),
    Tendsto X atTop atTop →
    (∀ j i p, Nat.Prime p → cutoff (X j) < (p : ℝ) → w j i p = 1) →
    ∀ i, Tendsto (fun j ↦ intervalMean (X j) (fun n ↦ (w j i).zeroExtend ((n : ℤ) + b i)) -
      modelMean (cutoff (X j)) (fun _ : Fin 1 ↦ b i) (fun _ ↦ w j i)) atTop (𝓝 0)

end Spec
end
end ShiftLimits.SmallPrimeModel
