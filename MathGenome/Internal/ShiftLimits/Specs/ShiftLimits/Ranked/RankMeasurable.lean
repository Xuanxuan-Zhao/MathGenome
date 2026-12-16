import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists

open MeasureTheory
open scoped ENNReal

namespace ShiftLimits.RankMeasurableSpec

open ListsSpec

/-- The order statistics give a measurable norm-valued decreasing rearrangement.
The equivalence on positive indices counts repeated values with multiplicity. -/
def rankedLengthsStatement : Prop :=
  Measurable rankedLengths ∧
  ∀ (a : ℕ → ℝ), Memℓp a 1 → (∀ i, 0 ≤ a i) →
    (∀ i, 0 ≤ rankedLengths a i) ∧ Antitone (fun i => rankedLengths a i) ∧
    (∑' i, rankedLengths a i) = (∑' i, a i) ∧
    ∃ e : {i : ℕ // 0 < rankedLengths a i} ≃ {i : ℕ // 0 < a i},
      ∀ i : {i : ℕ // 0 < rankedLengths a i}, rankedLengths a i = a (e i)

/-- Strict truncation commutes with rearrangement, including entries tied at the
threshold. Its norm error is the mass of the discarded input pieces. -/
def truncateRankedLengthsStatement : Prop :=
  ∀ (a : ℕ → ℝ) (δ : ℝ), Memℓp a 1 → (∀ i, 0 ≤ a i) → 0 < δ →
    truncateLengths δ (rankedLengths a) =
        rankedLengths (fun i => if δ < a i then a i else 0) ∧
    ‖rankedLengths a - truncateLengths δ (rankedLengths a)‖ =
        ∑' i, if δ < a i then 0 else a i

/-- At most one unit of mass is available for pieces strictly above the cutoff. -/
def retainedLengthCountStatement : Prop :=
  ∀ (a : ℕ → ℝ) (δ : ℝ), Memℓp a 1 → (∀ i, 0 ≤ a i) →
    (∑' i, a i) ≤ 1 → 0 < δ →
    Finite {i : ℕ // δ < a i} ∧
    (Nat.card {i : ℕ // δ < a i} : ℝ) ≤ 1 / δ

/-- Moving each retained piece by at most the bin mesh, allowing the lower
endpoint to be zero, costs at most mesh divided by cutoff after sorting. -/
def roundedRankedLengthsStatement : Prop :=
  ∀ (a b : ℕ → ℝ) (δ ε : ℝ), Memℓp a 1 → (∀ i, 0 ≤ a i) →
    (∑' i, a i) ≤ 1 → 0 < δ → 0 ≤ ε →
    (∀ i, 0 ≤ b i) →
    (∀ i, a i ≤ δ → b i = 0) →
    (∀ i, δ < a i → |a i - b i| ≤ ε) →
    ‖rankedLengths (fun i => if δ < a i then a i else 0) - rankedLengths b‖ ≤ ε / δ

end ShiftLimits.RankMeasurableSpec
