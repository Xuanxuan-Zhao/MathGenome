import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.TaylorPaths
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EntropyRates

open Filter MeasureTheory
open ShiftLimits.ProcessSpec
open scoped BigOperators ENNReal Topology

namespace ArithmeticShiftLaws.BackgroundEntropySpec

/-- Every allowed joint background has zero entropy under the shift on its expanded path. -/
def entropyZeroStatement : Prop :=
  ∀ {I : Type*} [Countable I] (μ : BackgroundSpec.Law I),
    BackgroundSpec.IsAllowedBackground μ →
      ComplexShiftLimits.EntropySpec.processEntropy (BackgroundSpec.expandedBackgroundLaw μ) = 0

/-- The radians coefficient grid for a block of length (l). -/
def coefficientGridStatement : Prop :=
  ∀ (D : ℕ) (η : ℝ), 0 < η →
    ∃ (k : ℕ) (C : ℝ), 0 < k ∧ 0 ≤ C ∧
      ∀ l : ℕ, 0 < l →
        let N := k * (l + 1) ^ D
        Real.logb 2 (Nat.card (Fin (D + 1) → Fin N)) ≤ C * Real.logb 2 (2 * (l : ℝ)) ∧
        ∀ c : Fin (D + 1) → ℝ, ∃ u : Fin (D + 1) → Fin N,
          ∀ i : Fin l, ∃ θ : ℝ, |θ| < η ∧
            Circle.exp (∑ j, c j * (i.val : ℝ) ^ (j : ℕ)) =
              Circle.exp ((∑ j, (2 * Real.pi * (u j).val / N) * (i.val : ℝ) ^ (j : ℕ)) + θ)

/-- Points whose symbols can change under a perturbation of distance less than (r). -/
def correctionSet {A : Type*} (q : Circle → A) (r : ℝ) : Set Circle :=
  {z | ∃ w, dist z w < r ∧ q z ≠ q w}

/-- For finite partitions with null boundaries, the expected correction fraction
is bounded uniformly in block length by a quantity tending to zero. The metric
on the circle is chord distance, which is bounded by angular distance. -/
def correctionFractionStatement : Prop :=
  ∀ {b : ℕ} (μ : ProcessLaw Circle), Stationary μ →
    ∀ (q : Circle → Fin b), Measurable q →
      (∀ a, (marginal 0 μ : Measure Circle) (frontier (q ⁻¹' {a})) = 0) →
      Tendsto (fun r : ℝ => (marginal 0 μ : Measure Circle) (correctionSet q r))
        (𝓝[>] 0) (𝓝 0) ∧
      ∀ (r : ℝ) (l : ℕ) (Y : Fin l → Path Circle → Circle),
        (∀ i, Measurable (Y i)) →
        (∀ i, ∀ᵐ x ∂(μ : Measure (Path Circle)), dist (x (i.val : ℤ)) (Y i x) < r) →
        (∑ i, (μ : Measure (Path Circle)) {x | q (x (i.val : ℤ)) ≠ q (Y i x)}) /
          (l : ℝ≥0∞) ≤ (marginal 0 μ : Measure Circle) (correctionSet q r)

end ArithmeticShiftLaws.BackgroundEntropySpec
