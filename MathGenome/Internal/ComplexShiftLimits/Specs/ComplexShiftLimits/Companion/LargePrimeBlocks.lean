import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoScaleData

namespace ComplexShiftLimits.Companion.LargePrimeBlocksSpec

open Filter MeasureTheory
open OrdinaryV89.AffineModelSpec (Model CorrelationData)
open OrdinaryV89.AffineRecords (Factors)
open TwoScaleDataSpec (VectorPrediction fullCorrelation blockMoment)

noncomputable section

/-- The large-prime full-interval correlation is controlled by the mean of the
order-`k` norms of the first component on blocks of length `P`. The same constant
gives the lower bound on the limiting cube moment whenever the full-interval
correlation has the lower bound in (lowerpublic). The constant and prime-scale
threshold are uniform in the model, weight of the given period and separation. -/
def largePrimeBlocksStatement : Prop :=
  ∀ {k : ℕ} (hk : 2 ≤ k) (h : Fin k → ℤ) (d₀ : ℕ+),
    Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
    ∃ (C : ℝ) (P₀ : ℕ), 0 < C ∧
      ∀ {v : Factors k} (A : Model v) (d : CorrelationData k),
        d.shifts = h → d.period = d₀ →
        (∀ {Aux : Type} [MeasurableSpace Aux] {B : ℕ} {P J : ℕ+} {ν : Measure Aux}
          (D : VectorPrediction A d.period B P J ν), P₀ ≤ P.val →
          ‖fullCorrelation d D‖ ≤ C * blockMoment D (by omega : 0 < k) 1) ∧
        ∀ {B : ℕ} {Aux : ℕ → Type} [∀ n, MeasurableSpace (Aux n)]
          {P J : ℕ → ℕ+} {ν : ∀ n, Measure (Aux n)}
          (D : ∀ n, VectorPrediction A d.period B (P n) (J n) (ν n)) (γ : ℂ),
          γ ≠ 0 → Tendsto (fun n => (P n).val) atTop atTop →
          ‖γ‖ / 2 ≤ liminf (fun n => ‖fullCorrelation d (D n)‖) atTop →
          0 < (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ∧
          (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ≤
            liminf (fun n => blockMoment (D n) (by omega : 0 < k) (2 ^ k)) atTop

end

end ComplexShiftLimits.Companion.LargePrimeBlocksSpec
