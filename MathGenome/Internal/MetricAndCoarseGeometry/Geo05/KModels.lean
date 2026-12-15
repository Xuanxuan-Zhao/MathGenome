import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelFunctions
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KModels

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Geo05.KModels

/-- The comparison radius, infinite in nonpositive curvature. -/
abbrev D : ℝ → ℝ≥0∞ := Geo0701.ModelFunctions.b

/-- Admissibility of the two legs and the opposite side of a model triangle. -/
abbrev AdmissibleLengths : ℝ → ℝ → ℝ → ℝ → Prop :=
  Specs.Geo0701.ModelTriangle.AdmissibleLengths

/-- The comparison angle requires an admissible triangle and two positive legs. -/
abbrev AngleDefined : ℝ → ℝ → ℝ → ℝ → Prop :=
  Specs.Geo05.KModels.angleDefinedValue

theorem admissibleLengths_iff (k a b c : ℝ) :
    AdmissibleLengths k a b c ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧
        ENNReal.ofReal (a + b + c) < 2 * D k := by
  change
    (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b ∧
      (0 < k → a + b + c < 2 * (D k).toReal)) ↔ _
  by_cases hk : 0 < k
  · have hr : 0 < Real.pi / Real.sqrt k := div_pos Real.pi_pos (Real.sqrt_pos.2 hk)
    have hD : D k = ENNReal.ofReal (Real.pi / Real.sqrt k) := ite_eq_left hk
    have htwo :
        (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi / Real.sqrt k) =
          ENNReal.ofReal (2 * (Real.pi / Real.sqrt k)) := by
      simp only [two_mul, ENNReal.ofReal_add hr.le hr.le]
    rw [hD, htwo, ENNReal.ofReal_lt_ofReal_iff (mul_pos (by norm_num) hr),
      ENNReal.toReal_ofReal hr.le]
    simp only [hk, true_implies]
  · have hD : D k = ⊤ := ite_eq_right hk
    simp [hD, hk]

@[inherit_doc Specs.Geo05.KModels.angleCosineValue]
abbrev angleCosine : ℝ → ℝ → ℝ → ℝ → ℝ :=
  Specs.Geo05.KModels.angleCosineValue

@[inherit_doc Specs.Geo05.KModels.comparisonAngleValue]
abbrev comparisonAngle : ℝ → ℝ → ℝ → ℝ → ℝ :=
  Specs.Geo05.KModels.comparisonAngleValue

@[inherit_doc Specs.Geo05.KModels.oppositeLengthValue]
abbrev oppositeLength : ℝ → ℝ → ℝ → ℝ → ℝ :=
  Specs.Geo05.KModels.oppositeLengthValue

@[inherit_doc Specs.Geo05.KModels.sidePointDistanceValue]
abbrev sidePointDistance : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  Specs.Geo05.KModels.sidePointDistanceValue

@[inherit_doc Specs.Geo05.KModels.sameSideDistanceValue]
abbrev sameSideDistance : ℝ → ℝ → ℝ → ℝ :=
  Specs.Geo05.KModels.sameSideDistanceValue

end Geo05.KModels
