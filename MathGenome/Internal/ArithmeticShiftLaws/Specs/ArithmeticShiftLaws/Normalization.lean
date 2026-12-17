import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.RelativeEstimate
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.WideAnnulus

open scoped BigOperators

namespace ArithmeticShiftLaws.NormalizationSpec

open CoreSpec BalancedColour.Specs BandDetectionSpec BinExperimentSpec MaxDetScaleSpec
  NormalizeDataSpec WideAnnulusSpec

/-- A single normalization works for all exceptional-part polynomials and slopes.
The constants, including the annulus thresholds, are uniform in the cutoff and
the prime labels. The growing annulus allows any fixed rate up to `ηmin / 4`. -/
noncomputable def normalizationStatement : Prop := by
  classical
  exact ∀ (m D : ℕ), 1 ≤ m → 1 ≤ D → ∀ R ε : ℝ, 0 < ε → ε < 1 / 4 →
    ∃ (α β ηmin M V ρ : ℝ) (N₀ : ℕ) (w : ℝ → ℝ)
      (Cfixed : ∀ l L : ℝ, 0 < l → l < L → ℝ) (Cgrow : ℝ),
      0 < α ∧ α < β ∧ β < 1 / 4 ∧ 0 < ηmin ∧ 0 < M ∧ 0 < V ∧
      0 < ρ ∧ 3 ≤ N₀ ∧ IsBinWindow w ∧
      (∀ l L hl hlL, 0 < Cfixed l L hl hlL) ∧ 0 < Cgrow ∧
      ∀ N ≥ N₀, ∀ (initial : Finset ℕ), initial ⊆ N.primesLE → bandMass initial ≤ R →
        ∀ a : ℕ → Row m,
          ∃ data : Normalization N D m ε α β ηmin M V w initial a,
            let P := primePool N α data.exceptions
            let r := primePart data.exceptions
            let Y := fun n => matrixMul data.B (primeContribution P data.coordinates.labels n)
            (data.d = 0 → ∀ n : ℕ, primeContribution P a n = 0) ∧
            (0 < data.d →
              ∀ p : ℕ → Polynomial data.d, (∀ r, (p r).totalDegree ≤ D) →
                (((Finset.Icc 1 N).filter fun n =>
                  p (r n) ≠ 0 ∧ ‖evaluate (p (r n)) (Y n)‖ ≤
                    ∑ j ∈ Finset.Icc 1 D,
                      ρ ^ j * ‖iteratedFDeriv ℝ j (evaluate (p (r n))) (Y n)‖).card : ℝ)
                  < ε * N ∧
                (∀ (l L : ℝ) (hl : 0 < l) (hlL : l < L) (direction : Row data.d),
                  Cfixed l L hl hlL < ‖direction‖ →
                    proportion N r Y p direction l L < ε) ∧
                (∀ (direction : Row data.d), Cgrow < ‖direction‖ →
                  ∀ γ : ℝ, 0 < γ → γ ≤ ηmin / 4 →
                    proportion N r Y p direction
                      (Real.exp (-γ * ‖direction‖)) (Real.exp (γ * ‖direction‖)) < ε))

end ArithmeticShiftLaws.NormalizationSpec
