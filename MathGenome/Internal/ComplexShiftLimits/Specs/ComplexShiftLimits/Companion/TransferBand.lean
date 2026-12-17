import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.MarkedRowDescent

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace ComplexShiftLimits.Companion.TransferBandSpec

open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model CorrelationData)
open OrdinaryV89.AffineRecords (Factors residueWeight)
open ArrayProjectionSpec (shiftedReading)
open CubeWindowsSpec (blockGowersValue)
open TwoScaleDataSpec (AdmissibleB)

/-- The companion's band bound on the original affine prefix laws. The large-prime
constant depends on the shifts and the period, and the marked-row constants
depend only on the cube order. All three precede the choices of cutoff and window. -/
def transferBandStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k),
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (h : Fin k → ℤ) (d₀ : ℕ+),
        Function.Injective h → (∀ j, j.val = 0 → h j = 0) →
        ∃ C : ℝ, 0 < C ∧
          ∀ {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v)
            (d : CorrelationData k) (γ : ℂ),
            d.shifts = h → d.period = d₀ →
            A.prefixModel.toPrefixData.expectation ⟨1 / 4, by norm_num⟩
              (fun y => residueWeight d.weight d.period (A.prefixModel.z y) *
                ∏ j, conj (y.val.2.2.1 j : ℂ) * shiftedReading e A j (d.shifts j) y) = γ →
            γ ≠ 0 →
            0 < (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ∧
            ∀ (B : ℕ) (hB : AdmissibleB B) (m : ℕ), 1 ≤ m → 4 * m ≤ B →
              (‖γ‖ / (2 * C)) ^ (2 ^ k : ℕ) ≤
                C₁ * (4 * A.prefixModel.toPrefixData.expectation
                  ⟨(B : ℝ), Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 64) hB.1)⟩
                  (fun y => blockGowersValue k m
                    (fun i => shiftedReading e A ⟨0, by omega⟩ i y)) +
                  C₂ * (m : ℝ) / (B : ℝ)) ^ ((2 ^ k : ℝ)⁻¹)

end ComplexShiftLimits.Companion.TransferBandSpec
