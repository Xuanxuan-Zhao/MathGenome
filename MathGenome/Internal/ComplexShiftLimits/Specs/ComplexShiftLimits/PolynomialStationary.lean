import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial

open MeasureTheory
open scoped BigOperators

namespace ComplexShiftLimits.PolynomialStationarySpec

noncomputable section

abbrev circleHaar := ShiftLimits.ProcessSpec.circleHaar

/-- The independent Haar lower coefficients, with the angles taken modulo (2π). -/
def lowerPhaseHaar (d : ShiftSpec.Positive) : Measure (Fin (d : ℕ) → Circle) :=
  Measure.pi (fun _ => (circleHaar : Measure Circle))

/-- Entry in degree `a` of the translated monomial of degree `b`, for `a ≤ b`. -/
def translationEntry (q : ℤ) (a b : ℕ) : ℤ :=
  (b.choose a : ℤ) * q ^ (b - a)

/-- Translation of a phase polynomial by `q`, in the lower coefficients modulo (2π). -/
def translateLowerPhases (d : ShiftSpec.Positive) (β u : ℝ) (q : ℤ)
    (z : Fin (d : ℕ) → Circle) (a : Fin (d : ℕ)) : Circle :=
  Circle.exp ((translationEntry q a d : ℝ) * PolynomialSpec.leadingPhaseCoefficient d β u) *
    (z a * ∏ b ∈ Finset.univ.filter (fun b => a < b), z b ^ translationEntry q a b)

/-- Evaluation from the lower circle coefficients and the unchanged real highest coefficient. -/
def evaluateLowerPhases (d : ShiftSpec.Positive) (β u : ℝ)
    (z : Fin (d : ℕ) → Circle) (h : ℤ) : Circle :=
  (∏ a : Fin (d : ℕ), z a ^ (h ^ (a : ℕ))) *
    Circle.exp (PolynomialSpec.leadingPhaseCoefficient d β u * (h : ℝ) ^ (d : ℕ))

abbrev lowerPhaseHaarType := type_of% @lowerPhaseHaar
abbrev translateLowerPhasesType := type_of% @translateLowerPhases
abbrev evaluateLowerPhasesType := type_of% @evaluateLowerPhases

def uniformAngleExpStatement : Prop :=
  MeasurePreserving Circle.exp (PolynomialSpec.uniformAngle : Measure ℝ)
    (circleHaar : Measure Circle)

def translateLowerPhasesPreservingStatement : Prop :=
  ∀ (d : ShiftSpec.Positive) (β u : ℝ) (q : ℤ),
    MeasurePreserving (translateLowerPhases d β u q) (lowerPhaseHaar d) (lowerPhaseHaar d)

def evaluateLowerPhasesExpStatement : Prop :=
  ∀ (d : ShiftSpec.Positive) (β u : ℝ) (θ : Fin (d : ℕ) → ℝ) (h : ℤ),
    evaluateLowerPhases d β u (fun a => Circle.exp (θ a)) h =
      PolynomialSpec.polynomialPhasePath d β u θ h

def evaluateTranslateLowerPhasesStatement : Prop :=
  ∀ (d : ShiftSpec.Positive) (β u : ℝ) (q : ℤ) (z : Fin (d : ℕ) → Circle) (h : ℤ),
    evaluateLowerPhases d β u (translateLowerPhases d β u q z) h =
      evaluateLowerPhases d β u z (h + q)

def polynomialPhasePositionStationaryStatement : Prop :=
  ∀ (d : ShiftSpec.Positive) (β : ℝ) (q : ℤ),
    MeasurePreserving (fun x : ℝ × ShiftSpec.Path Circle => (x.1, fun h => x.2 (h + q)))
      (PolynomialSpec.polynomialPhasePositionLaw d β : Measure _)
      (PolynomialSpec.polynomialPhasePositionLaw d β : Measure _)

def polynomialPhaseMarkedStationaryStatement : Prop :=
  ∀ (d : ShiftSpec.Positive) (β : ℝ) (q : ℤ),
    let μ := (PolynomialSpec.polynomialPhasePositionLaw d β).map
      (fun x => fun h : ℤ => (x.1, x.2 h))
    MeasurePreserving (fun x : ShiftSpec.Path (ℝ × Circle) => fun h => x (h + q))
      (μ : Measure _) (μ : Measure _)

def polynomialPhaseOneZeroStatement : Prop :=
  PolynomialSpec.polynomialPhasePositionLaw 1 0 =
    ProbabilityMeasure.map (⟨(PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
      (circleHaar : Measure Circle), inferInstance⟩ : ProbabilityMeasure (ℝ × Circle))
      (fun x => (x.1, fun _ => x.2))

end
end ComplexShiftLimits.PolynomialStationarySpec
