import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoScaleData

open Filter MeasureTheory
open scoped Topology

namespace ComplexShiftLimits.Companion.SmallPrimeRowsSpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineRecords (Factors)
open TwoScaleDataSpec

/-- The block cube moment is recovered by marking the base on the small-prime
rows and replacing the empty vertex by the projected reading. The density
sums over every cube with that base, including degenerate cubes. -/
def smallPrimeRowsStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} {A : Model v} {d₀ : ℕ+} {B : ℕ}
    (hk : 2 ≤ k) (e : K ≃ᵐ Circle)
    {Aux : ℕ → Type} [∀ n, MeasurableSpace (Aux n)]
    {P J : ℕ → ℕ+} {ν : ∀ n, Measure (Aux n)}
    (D : ∀ n, VectorPrediction A d₀ B (P n) (J n) (ν n)) (M : ℕ → ℕ+),
    Successful e D M →
    Tendsto (fun n =>
      (cubeMoment (D n) (by omega : 0 < k) : ℂ) -
        ∫ x, primeMean ℂ (smallPrimes B (P n)) (fun r =>
          rowMean ℂ (P n) (J n) r (A.prefixModel.z x.1)
            (replacedDensity e (D n) (by omega : 0 < k) x))
          ∂law A (P n) (ν n)) atTop (𝓝 0)

end ComplexShiftLimits.Companion.SmallPrimeRowsSpec
