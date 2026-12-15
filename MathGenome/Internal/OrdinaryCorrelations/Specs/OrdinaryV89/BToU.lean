import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open Filter
open scoped BigOperators

namespace OrdinaryV89.BToUSpec

noncomputable section

/-- The subdivision estimate for the local cube norm, with an error for the last block. -/
def subdivisionStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (b : ArithmeticSequence), OneBounded b →
      ∀ (m H n : ℕ), 0 < m → m ≤ H → 0 < n →
        A s H b n ^ (2 ^ s : ℕ) ≤
          C * ((m : ℝ) / (H : ℝ) *
            (∑ a ∈ Finset.range (H / m), A s m b (n + a * m)) +
            (m : ℝ) / (H : ℝ))

/-- The joint upper limit of the dyadic mean of the (2^s)-th powers. -/
def dyadicPowerLimsupStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ (b : ArithmeticSequence), OneBounded b → B b →
      ∀ m : ℕ, 0 < m →
        limsup (fun p : ℝ × ℕ =>
          (∑ n ∈ Finset.Ioc ⌊p.1⌋₊ ⌊2 * p.1⌋₊, A s p.2 b n ^ (2 ^ s : ℕ)) / p.1)
          ordinaryWindows ≤ C * ((m : ℝ)⁻¹ ^ ((2 ^ s : ℝ)⁻¹))

/-- Balanced cube cancellation implies ordinary local uniformity. -/
def bToUStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → B b → U b

end

end OrdinaryV89.BToUSpec
