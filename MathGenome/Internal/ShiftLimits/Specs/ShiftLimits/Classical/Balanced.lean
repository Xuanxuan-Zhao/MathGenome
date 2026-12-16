import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedFromE

open Filter OrdinaryV89
open scoped BigOperators

namespace ShiftLimits.Classical.BalancedSpec

/-- The balanced tests of Corollary 1.4. -/
def balancedTestsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (E b ↔ B b) ∧
    (E b ↔ BalancedCorrelations b) ∧
    ((∀ n : ℕ, 0 < n → (b n).im = 0) → (E b ↔ EvenOrderCorrelations b))

/-- The fixed-length prefix estimate in Section 30. -/
def cubePrefixBoundStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ b : ArithmeticSequence, OneBounded b → B b →
      ∀ m : ℕ, 0 < m →
        limsup (fun X : ℝ =>
          (∑ n ∈ prefixIndices X, A s m b n ^ (2 ^ s : ℕ)) / X) atTop ≤
          C / (m : ℝ)

/-- The pointwise subdivision estimate, with one term for the incomplete block. -/
def localCubeSubdivisionStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ b : ArithmeticSequence, OneBounded b →
      ∀ m H n : ℕ, 0 < m → m ≤ H → 0 < n →
        A s H b n ^ (2 ^ s : ℕ) ≤
          C * ((m : ℝ) / (H : ℝ) *
            (1 + ∑ a ∈ Finset.range (H / m), A s m b (n + a * m)))

/-- At fixed short length, the upper bound on the joint dyadic power mean. -/
def dyadicCubePowerLimsupStatement : Prop :=
  ∀ s : ℕ, 2 ≤ s → ∃ C : ℝ, 0 < C ∧
    ∀ b : ArithmeticSequence, OneBounded b → B b →
      ∀ m : ℕ, 0 < m →
        limsup (fun p : ℝ × ℕ =>
          (∑ n ∈ Finset.Ioc ⌊p.1⌋₊ ⌊2 * p.1⌋₊, A s p.2 b n ^ (2 ^ s : ℕ)) / p.1)
          ordinaryWindows ≤ C * ((m : ℝ)⁻¹ ^ ((2 ^ s : ℝ)⁻¹))

/-- Balanced cancellation implies ordinary local uniformity for one-bounded sequences. -/
def balancedImpliesOrdinaryStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → B b → U b

end ShiftLimits.Classical.BalancedSpec
