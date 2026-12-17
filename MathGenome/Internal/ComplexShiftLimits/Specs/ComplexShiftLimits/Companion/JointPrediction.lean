import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoScaleData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffinePublic

namespace ComplexShiftLimits.Companion.JointPredictionSpec

open MeasureTheory
open OrdinaryV89 (K)
open OrdinaryV89.AffineModelSpec (Model)
open OrdinaryV89.AffineRecords (Factors)
open OrdinaryV89.AffinePublicSpec (Prediction)

/-- C21.1: one background, message and vector word per scale, with vanishing
conditional message rate and vanishing sum of the two row errors. -/
def jointPredictionStatement : Prop :=
  ∀ {k : ℕ} {v : Factors k} (e : K ≃ᵐ Circle) (A : Model v) (d₀ : ℕ+) (B : ℕ),
    TwoScaleDataSpec.AdmissibleB B →
    ∃ (P J : ℕ → ℕ+) (D : ∀ n, Prediction A d₀ B (P n) (J n)) (M : ℕ → ℕ+),
      TwoScaleDataSpec.Successful e (fun n => (D n).vector) M

end ComplexShiftLimits.Companion.JointPredictionSpec
