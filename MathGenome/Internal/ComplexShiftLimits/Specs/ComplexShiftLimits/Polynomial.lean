import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Shift
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Examples.TwistProcess
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace ComplexShiftLimits.PolynomialSpec

noncomputable section

/-- The rescaled starting position has Lebesgue probability on `(0,1)`. -/
abbrev unitIntervalUniform : ProbabilityMeasure ℝ :=
  ShiftLimits.TwistProcessSpec.unitIntervalUniform

/-- Uniform angular probability, in radians, on `[0,2π)`. -/
def uniformAngle : ProbabilityMeasure ℝ := by
  let length : ℝ≥0∞ := ENNReal.ofReal (2 * Real.pi)
  have h₀ : length ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) Real.pi_pos))
  refine ⟨length⁻¹ • volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi)), ⟨?_⟩⟩
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  exact ENNReal.inv_mul_cancel h₀ ENNReal.ofReal_ne_top

/-- Independent uniform lower coefficients, indexed by monomial degree. -/
def lowerAngleLaw (d : ShiftSpec.Positive) : ProbabilityMeasure (Fin (d : ℕ) → ℝ) :=
  ⟨Measure.pi (fun _ : Fin (d : ℕ) => (uniformAngle : Measure ℝ)), inferInstance⟩

/-- The single position is sampled independently of the lower angles. -/
def polynomialInputLaw (d : ShiftSpec.Positive) :
    ProbabilityMeasure (ℝ × (Fin (d : ℕ) → ℝ)) :=
  ⟨(unitIntervalUniform : Measure ℝ).prod (lowerAngleLaw d : Measure _), inferInstance⟩

/-- The fixed phase uses the same position at every signed site. -/
def fixedPhasePath (t : ℝ) (η : Circle) (u : ℝ) : ShiftSpec.Path Circle :=
  fun _ => η * Circle.exp (t * Real.log u)

/-- The leading angular coefficient at position `u`. -/
def leadingPhaseCoefficient (d : ShiftSpec.Positive) (β u : ℝ) : ℝ :=
  (-1 : ℝ) ^ ((d : ℕ) - 1) * β / (((d : ℕ) : ℝ) * u ^ (d : ℕ))

/-- Evaluate the path at every signed integer using the same angles and position. -/
def polynomialPhasePath (d : ShiftSpec.Positive) (β u : ℝ)
    (θ : Fin (d : ℕ) → ℝ) : ShiftSpec.Path Circle :=
  fun h => Circle.exp
    ((∑ a : Fin (d : ℕ), θ a * (h : ℝ) ^ (a : ℕ)) +
      leadingPhaseCoefficient d β u * (h : ℝ) ^ (d : ℕ))

/-- The joint law keeps the position used to form the fixed phase. -/
def fixedPhasePositionLaw (t : ℝ) (η : Circle) :
    ProbabilityMeasure (ℝ × ShiftSpec.Path Circle) :=
  unitIntervalUniform.map (fun u => (u, fixedPhasePath t η u))

/-- The joint law keeps the position used to form the polynomial phase. -/
def polynomialPhasePositionLaw (d : ShiftSpec.Positive) (β : ℝ) :
    ProbabilityMeasure (ℝ × ShiftSpec.Path Circle) :=
  (polynomialInputLaw d).map (fun x => (x.1, polynomialPhasePath d β x.1 x.2))

/-- The fixed phase law on path space. -/
def fixedPhaseLaw (t : ℝ) (η : Circle) : ShiftSpec.ProcessLaw Circle :=
  unitIntervalUniform.map (fixedPhasePath t η)

/-- The polynomial phase law on path space. -/
def polynomialPhaseLaw (d : ShiftSpec.Positive) (β : ℝ) : ShiftSpec.ProcessLaw Circle :=
  (polynomialInputLaw d).map (fun x => polynomialPhasePath d β x.1 x.2)

/-- The two scale limits in the moving branch of the twist proposition. -/
def HasPolynomialScale (d : ShiftSpec.Positive) (β : ℝ) (N : ℕ → ShiftSpec.Positive)
    (t : ℕ → ℝ) : Prop :=
  Tendsto (fun j => |t j| / (((N j : ℕ) : ℝ) ^ ((d : ℕ) - 1))) atTop atTop ∧
  Tendsto (fun j => t j / (((N j : ℕ) : ℝ) ^ (d : ℕ))) atTop (𝓝 β)

abbrev unitIntervalUniformType := type_of% @unitIntervalUniform
abbrev uniformAngleType := type_of% @uniformAngle
abbrev lowerAngleLawType := type_of% @lowerAngleLaw
abbrev polynomialInputLawType := type_of% @polynomialInputLaw
abbrev fixedPhasePathType := type_of% @fixedPhasePath
abbrev leadingPhaseCoefficientType := type_of% @leadingPhaseCoefficient
abbrev polynomialPhasePathType := type_of% @polynomialPhasePath
abbrev fixedPhasePositionLawType := type_of% @fixedPhasePositionLaw
abbrev polynomialPhasePositionLawType := type_of% @polynomialPhasePositionLaw
abbrev fixedPhaseLawType := type_of% @fixedPhaseLaw
abbrev polynomialPhaseLawType := type_of% @polynomialPhaseLaw
abbrev HasPolynomialScaleType := type_of% @HasPolynomialScale

end
end ComplexShiftLimits.PolynomialSpec
