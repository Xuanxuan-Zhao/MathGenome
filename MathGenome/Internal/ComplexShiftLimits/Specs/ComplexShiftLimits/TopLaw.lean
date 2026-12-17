import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.BinomialPhases

open MeasureTheory

namespace ComplexShiftLimits.TopLawSpec

noncomputable section

/-- A polynomial background in the fixed or moving branch. -/
inductive PhaseModel
  | fixed (t : ℝ) (η : Circle)
  | moving (d : ShiftSpec.Positive) (β : ℝ)

def PhaseModel.angleCount : PhaseModel → ℕ
  | .fixed .. => 0
  | .moving d _ => d

def PhaseModel.degree : PhaseModel → ℕ
  | .fixed .. => 0
  | .moving d β => if β = 0 then (d : ℕ) - 1 else d

def PhaseModel.path (m : PhaseModel) (u : ℝ) :
    (Fin m.angleCount → ℝ) → ShiftSpec.Path Circle :=
  match m with
  | .fixed t η => fun _ => PolynomialSpec.fixedPhasePath t η u
  | .moving d β => PolynomialSpec.polynomialPhasePath d β u

abbrev haar : Measure Circle := (ShiftLimits.ProcessSpec.circleHaar : Measure Circle)

def PhaseModel.angleMeasure (m : PhaseModel) : Measure (Fin m.angleCount → ℝ) :=
  Measure.pi fun _ => (PolynomialSpec.uniformAngle : Measure ℝ)

def PhaseModel.lowerMeasure (m : PhaseModel) : Measure (Fin m.degree → Circle) :=
  Measure.pi fun _ => haar

/-- A Haar draw supplies the top only in the branch with vanishing leading drift. -/
def PhaseModel.sampleTop (m : PhaseModel) (u : ℝ) (z : Circle) : Circle :=
  match m with
  | .fixed t η => η * Circle.exp (t * Real.log u)
  | .moving d β =>
    if β = 0 then z else
      Circle.exp ((-1 : ℝ) ^ ((d : ℕ) - 1) * (((d : ℕ) - 1).factorial : ℝ) * β /
        u ^ (d : ℕ))

/-- Extract the top and the lower binomial coefficients of the source path. -/
def PhaseModel.coordinates (m : PhaseModel) (u : ℝ) (θ : Fin m.angleCount → ℝ) :
    Circle × (Fin m.degree → Circle) :=
  (TopCoordinatesSpec.leadingDifference m.degree (m.path u θ),
    fun j => TopCoordinatesSpec.iteratedPhaseDifference j.val (m.path u θ) 0)

def phaseModelDegreeStatement : Prop :=
  ∀ (m : PhaseModel) (u : ℝ) (θ : Fin m.angleCount → ℝ),
    let A := m.coordinates u θ
    m.path u θ = TopCoordinatesSpec.binomialPhase (Fin.snoc A.2 A.1) ∧
    TopCoordinatesSpec.IsPhasePolynomial m.degree (m.path u θ)

def phaseModelCoefficientLawStatement : Prop :=
  ∀ (m : PhaseModel) (u : ℝ),
    (m.angleMeasure).map (m.coordinates u) =
      (haar.map (m.sampleTop u)).prod m.lowerMeasure

/-- The input shares one position. The auxiliary variable may hold the residues
and all innovations, with their joint law. In the output independently sample
one Haar top seed and all Haar lower coefficients at every entry. -/
def jointPhaseModelCoefficientLawStatement : Prop :=
  ∀ (n : ℕ) (m : Fin n → PhaseModel) (R : Type) [MeasurableSpace R]
    (ρ : ProbabilityMeasure R),
    let base := (PolynomialSpec.unitIntervalUniform : Measure ℝ).prod (ρ : Measure R)
    (base.prod (Measure.pi fun i => (m i).angleMeasure)).map
      (fun x => (x.1, fun i => (m i).coordinates x.1.1 (x.2 i))) =
    (base.prod (Measure.pi fun i => haar.prod (m i).lowerMeasure)).map
      (fun x => (x.1, fun i => ((m i).sampleTop x.1.1 (x.2 i).1, (x.2 i).2)))

end
end ComplexShiftLimits.TopLawSpec
