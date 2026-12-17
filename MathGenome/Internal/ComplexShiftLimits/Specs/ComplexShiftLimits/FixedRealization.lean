import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PhaseModel
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

open Filter MeasureTheory
open scoped ENNReal Topology

namespace ComplexShiftLimits.FixedRealizationSpec

open ShiftSpec ResidueSpec PhaseModelSpec
open ShiftLimits.ProcessSpec (circleHaar iid)

noncomputable section

def fixedRealizationStatement : Prop :=
  ∀ (r : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ) (η : Circle)
    (N : ℕ → Positive), AdmissiblePhase w →
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    Tendsto (fun j => fixedPhaseCentre w t (N j)) atTop (𝓝 η) →
    ∃ f : Phase,
      (∀ n : ℕ, f n ^ (r : ℕ) = characterStar χ n * w n * twist t n) ∧
      IsMarkedShiftLimitAlong (fun _ => f.circleExtend) N
        (phaseModelMarkedLaw (.fixed r χ w t η))

def allFixedCentresStatement : Prop :=
  ∀ (r : Positive) (χ : ModelCharacter) (w : Phase) (t : ℝ), AdmissiblePhase w →
    t ≠ 0 → ∀ η : Circle, IsAdmissiblePhaseModel (.fixed r χ w t η)

/-- The primitive Dirichlet character of conductor one. -/
def trivialCharacter : ModelCharacter :=
  ⟨1, 1, DirichletCharacter.isPrimitive_one_level_one⟩

/-- Fair signs regarded as circle-valued observations. -/
def fairSignLaw : ProbabilityMeasure Circle :=
  ⟨(2 : ℝ≥0∞)⁻¹ • (Measure.dirac 1 + Measure.dirac (-1)), by
    constructor
    simp
    rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by simp)]⟩

def fixedFairSignsStatement : Prop :=
  let data := PhaseModelData.fixed 2 trivialCharacter 1 0 1
  IsAdmissiblePhaseModel data ∧
    phaseModelMarkedLaw data =
      ⟨residueHaar.prod ((PolynomialSpec.unitIntervalUniform : Measure ℝ).prod
        (iid fairSignLaw : Measure (Path Circle))), inferInstance⟩

def movingEqualSquaresStatement : Prop :=
  let data := PhaseModelData.moving 2 trivialCharacter 1 1 0
    (⟨Measure.dirac 1, inferInstance⟩ : ProbabilityMeasure Circle)
  let μ := phaseModelLaw data
  IsAdmissiblePhaseModel data ∧
    (∀ h : ℤ, μ.map (fun x => x h) = circleHaar) ∧
    (μ.map (fun x h => x h ^ (2 : ℕ)) =
      circleHaar.map (fun z => ((fun _ : ℤ => z) : Path Circle))) ∧
    (∀ h k : ℤ, h ≠ k →
      μ.map (fun x => (x h, x k)) ≠ circleHaar.prod circleHaar)

end
end ComplexShiftLimits.FixedRealizationSpec
