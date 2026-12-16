import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineAbsTail
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter OrdinaryV89
open OrdinaryV89.AffineConvolutionsSpec (reverseCoefficient unitPhase)
open scoped BigOperators Topology

namespace ShiftLimits.Coding.LocalTransferSpec

/-- Count the positive multiples in the prefix and bound the resulting divisor tail. -/
def sumAbsoluteDivisorTailStatement : Prop :=
  ∀ (g : ArithmeticSequence), Summable (fun d : ℕ => ‖g d‖ / (d : ℝ)) →
    ∀ (D : ℕ), 1 ≤ D → ∀ (y : ℝ), 0 ≤ y →
      (∑ u ∈ prefixIndices y, absoluteDivisorTail g D u) =
        (∑' d : ℕ, if D < d then ‖g d‖ * (⌊y / (d : ℝ)⌋₊ : ℝ) else 0) ∧
      (∑ u ∈ prefixIndices y, absoluteDivisorTail g D u) ≤
        y * (∑' d : ℕ, if D < d then ‖g d‖ / (d : ℝ) else 0)

/-- One absolute constant bounds the normalized log average for each fixed shift
and each fixed ratio at least two. -/
def limsupLogAverageAbsoluteDivisorTailStatement : Prop :=
  ∀ (g : ArithmeticSequence), Summable (fun d : ℕ => ‖g d‖ / (d : ℝ)) →
    ∀ (D : ℕ), 1 ≤ D → ∀ (i : ℕ) (R : ℝ), 2 ≤ R →
      limsup (fun x : ℝ =>
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, absoluteDivisorTail g D (n + i) / (n : ℝ)) /
          Real.log R) atTop ≤
        (6 / Real.log 2) * (∑' d : ℕ, if D < d then ‖g d‖ / (d : ℝ) else 0)

/-- The regrouped harmonic sum differs by a term tending to zero at fixed parameters. -/
def affineLogRegroupStatement : Prop :=
  ∀ (A : ArithmeticSequence), OneBounded A →
    ∀ (d m j : ℕ), 0 < d → 0 < m → ∀ (R : ℝ), 2 ≤ R →
      Tendsto (fun x : ℝ =>
        (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, A (⌈(n : ℝ) / (d : ℝ)⌉₊ + j * m) / (n : ℂ)) -
        (∑ u ∈ Finset.Ioc ⌊x / (d : ℝ)⌋₊ ⌊R * x / (d : ℝ)⌋₊, A u / (u : ℂ)))
        atTop (𝓝 0)

/-- The normalized harmonic mass of a fixed logarithmic window tends to one. -/
def harmonicWindowStatement : Prop :=
  ∀ (R : ℝ), 2 ≤ R →
    Tendsto (fun x : ℝ =>
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊R * x⌋₊, (n : ℝ)⁻¹) / Real.log R) atTop (𝓝 1)

/-- The reverse convolution transfer estimate at the common block length D! * m. -/
def affineLimconvStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∃ K : ℝ, 0 < K ∧
    ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
      Summable (fun d : ℕ => ‖reverseCoefficient b d‖ / (d : ℝ)) →
    ∀ (D m : ℕ), 0 < D → 0 < m → ∀ (R : ℝ), 2 ≤ R →
      let M := D.factorial * m
      let g := reverseCoefficient b
      Q s M (unitPhase b) R ^ (2 ^ s : ℕ) ≤
        K * ((∑ d ∈ Finset.Icc 1 D, ‖g d‖ / (d : ℝ)) *
          Q s m b R ^ ((2 ^ s : ℝ)⁻¹) +
          ∑' d : ℕ, if D < d then ‖g d‖ / (d : ℝ) else 0)

/-- The prime phase satisfies the local test at the original order. -/
def affineLocalTransferStatement : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b →
    Summable (fun p : Nat.Primes => (1 - ‖b p.val‖) / (p.val : ℝ)) →
    C_s s b → C_s s (unitPhase b)

end ShiftLimits.Coding.LocalTransferSpec
