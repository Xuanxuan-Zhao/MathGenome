import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Examples.TwistProcess
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.Moments
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory Set

namespace ComplexShiftLimits.TopMomentsSpec

noncomputable section

/-- The leading phase with angle (t\log u) and centre `η`. -/
def fixedTop (η : Circle) (t u : ℝ) : Circle :=
  η * Circle.exp (t * Real.log u)

abbrev fixedTopType := type_of% fixedTop

abbrev uniformUnit := ShiftLimits.TwistProcessSpec.unitIntervalUniform
abbrev circleHaar := ShiftLimits.ProcessSpec.circleHaar

/-- Law of the leading phase for the fixed-frequency model. -/
def fixedTopLaw (η : Circle) (t : ℝ) : ProbabilityMeasure Circle :=
  uniformUnit.map (fixedTop η t)

abbrev fixedTopLawType := type_of% fixedTopLaw

/-- Law of the observable (m)-th power of the leading phase. -/
def fixedTopPowerLaw (η : Circle) (t : ℝ) (m : ℕ) : ProbabilityMeasure Circle :=
  (fixedTopLaw η t).map (fun z : Circle => z ^ m)

abbrev fixedTopPowerLawType := type_of% fixedTopPowerLaw

abbrev moment := ShiftLimits.MomentsSpec.fourierMoment

def fixedTopMomentStatement : Prop :=
  ∀ (η : Circle) (t : ℝ) (j : ℤ),
    moment (fixedTopLaw η t) j = (η : ℂ) ^ j / (1 + Complex.I * (j : ℂ) * (t : ℂ))

def fixedTopZeroStatement : Prop :=
  ∀ η : Circle, (fixedTopLaw η 0 : Measure Circle) = Measure.dirac η

def fixedTopAngleDensityStatement : Prop :=
  ∀ t : ℝ, t ≠ 0 →
    Measure.map (fun u : ℝ => t * Real.log u) (uniformUnit : Measure ℝ) =
      (volume.restrict {x : ℝ | x / t < 0}).withDensity
        (fun x => ENNReal.ofReal (|t|⁻¹ * Real.exp (x / t)))

def fixedTopEquivHaarStatement : Prop :=
  ∀ (η : Circle) (t : ℝ), t ≠ 0 →
    ((fixedTopLaw η t : Measure Circle) ≪ (circleHaar : Measure Circle)) ∧
    ((circleHaar : Measure Circle) ≪ (fixedTopLaw η t : Measure Circle))

def fixedTopPowerMomentsStatement : Prop :=
  ∀ (η : Circle) (t : ℝ) (m : ℕ), 0 < m →
    let s := (m : ℝ) * t
    let z₁ := moment (fixedTopPowerLaw η t m) 1
    let z₂ := moment (fixedTopPowerLaw η t m) 2
    z₁ = (η : ℂ) ^ m / (1 + Complex.I * (s : ℂ)) ∧
    z₂ = (η : ℂ) ^ (2 * m) / (1 + 2 * Complex.I * (s : ℂ)) ∧
    z₁ ≠ 0 ∧
    ‖z₁‖ ^ 2 = (1 + s ^ 2)⁻¹ ∧
    (z₂ / z₁ ^ 2).im = 2 * s ^ 3 / (1 + 4 * s ^ 2)

def fixedTopPowerNotHaarStatement : Prop :=
  ∀ (η : Circle) (t : ℝ) (m : ℕ), 0 < m → fixedTopPowerLaw η t m ≠ circleHaar

def fixedTopPowerEqIffStatement : Prop :=
  ∀ (η ξ : Circle) (t s : ℝ) (m : ℕ), 0 < m →
    (fixedTopPowerLaw η t m = fixedTopPowerLaw ξ s m ↔ t = s ∧ η ^ m = ξ ^ m)

end
end ComplexShiftLimits.TopMomentsSpec
