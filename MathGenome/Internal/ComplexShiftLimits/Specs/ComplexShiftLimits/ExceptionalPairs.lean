import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators

namespace ComplexShiftLimits.ExceptionalPairsSpec

/-- The product of the shifted arguments at the first point and the nonzero
differences from the exceptional shift. -/
def exceptionalProduct (H : Finset ℤ) (h₀ : ℤ) (n : ℕ) : ℕ :=
  (∏ h ∈ H, ((n : ℤ) + h).toNat) * ∏ h ∈ H.erase h₀, (h - h₀).natAbs

/-- The positive points in the prefix whose shifted arguments are all positive
and whose valuations at the exceptional shift pass the given test. -/
noncomputable def exceptionalPoints (H : Finset ℤ) (h₀ : ℤ) (N : ℕ)
    (test : ℕ → Prop) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter fun m =>
    (∀ h ∈ H, 0 < (m : ℤ) + h) ∧ test (((m : ℤ) + h₀).toNat)

/-- The constant is uniform in both the cutoff and the first point. -/
def exceptionalPairsBoundStatement : Prop :=
  ∀ (H : Finset ℤ) (h₀ : ℤ), h₀ ∈ H → ∀ (s : ℕ), 2 ≤ s →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (N n : ℕ), 1 ≤ n → n ≤ N → (∀ h ∈ H, 0 < (n : ℤ) + h) →
    let L := exceptionalProduct H h₀ n
    ((exceptionalPoints H h₀ N
      (fun k => ∀ p : ℕ, p.Prime → ¬p ∣ L → s ∣ k.factorization p)).card : ℝ) ≤
        C * (N : ℝ) ^ (1 / 2 + ε)

/-- The infinite-order case, where every valuation outside the product vanishes. -/
def exceptionalPairsZeroBoundStatement : Prop :=
  ∀ (H : Finset ℤ) (h₀ : ℤ), h₀ ∈ H →
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
  ∀ (N n : ℕ), 1 ≤ n → n ≤ N → (∀ h ∈ H, 0 < (n : ℤ) + h) →
    let L := exceptionalProduct H h₀ n
    ((exceptionalPoints H h₀ N
      (fun k => ∀ p : ℕ, p.Prime → ¬p ∣ L → k.factorization p = 0)).card : ℝ) ≤
        C * (N : ℝ) ^ (1 / 2 + ε)

abbrev exceptionalProductType := type_of% exceptionalProduct
abbrev exceptionalPointsType := type_of% exceptionalPoints

end ComplexShiftLimits.ExceptionalPairsSpec
