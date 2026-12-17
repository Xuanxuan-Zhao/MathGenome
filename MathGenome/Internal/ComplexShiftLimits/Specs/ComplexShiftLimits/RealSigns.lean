import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.GeneralPrediction
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BadPrimes

open Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal

namespace ComplexShiftLimits.RealSignsSpec

open ShiftSpec ResidueSpec PowerCorrectionSpec MaskPredictionSpec

noncomputable section

/-- A complex-valued representation of an arbitrary real multiplicative function. -/
def IsReal (f : Positive → ℂ) : Prop := ∀ n, (f n).im = 0

/-- At every live site the same alternative holds. The one-site law is conditional
on the strict observed past, as specified by `Conclusions` on singleton windows. -/
def ConditionalSigns (f : Positive → ℂ) (N : ℕ → Positive) (ν : ProcessLaw ℂ) : Prop :=
  ∃ (ℓ : ℝ) (e : Positive)
    (joint : ProcessLaw ((ProfiniteInt × Circle) × ℂ))
    (K : Path ((ProfiniteInt × Circle) × ℂ) → Path (ProbabilityMeasure ℂ)),
    Tendsto (fun j => correctionCentre (canonicalLogWeight f) (N j)) atTop (𝓝 ℓ) ∧
    ((e : ℕ) = 1 ∨ (e : ℕ) = 2) ∧ Conclusions joint K ν ∧
    ∀ᵐ x ∂(joint : Measure (Path ((ProfiniteInt × Circle) × ℂ))),
      ∀ h : ℤ,
        let z := translate h (x 0).1.1
        let A := Real.exp ℓ * ‖residueCorrection (canonicalCorrection f) z‖ *
          RadialSpec.unmaskedRadius ∅ (allPrimeLogWeights (canonicalLogWeight f)) z
        ‖(x h).2‖ = A ∧ (0 < A →
          if (e : ℕ) = 1 then
            ∃ s : ℂ, (s = (A : ℂ) ∨ s = -(A : ℂ)) ∧ (K x h : Measure ℂ) = Measure.dirac s
          else
            (K x h : Measure ℂ) =
              (2 : ℝ≥0∞)⁻¹ • (Measure.dirac (A : ℂ) + Measure.dirac (-(A : ℂ))))

def limitsStatement : Prop :=
  ∀ (f : Positive → ℂ) (N : ℕ → Positive) (ν : ProcessLaw ℂ),
    IsMultiplicative f → IsReal f → IsOrdinaryShiftLimitAlong f N ν →
    Ergodic shift (ν : Measure (Path ℂ)) ∧
      (ν ≠ BadPrimesSpec.zeroLaw → ConditionalSigns f N ν)

def fullConvergenceStatement : Prop :=
  ∀ f : Positive → ℂ, IsMultiplicative f → IsReal f → (∀ n, ‖f n‖ ≤ 1) →
    ∃ ν, IsFullShiftLimit (extend f) ν

end
end ComplexShiftLimits.RealSignsSpec
