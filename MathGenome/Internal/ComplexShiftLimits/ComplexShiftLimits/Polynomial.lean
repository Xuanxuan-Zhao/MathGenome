import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Polynomial
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Shift

open MeasureTheory

namespace ComplexShiftLimits

noncomputable section

abbrev unitIntervalUniform := PolynomialSpec.unitIntervalUniform
abbrev uniformAngle := PolynomialSpec.uniformAngle
abbrev lowerAngleLaw := PolynomialSpec.lowerAngleLaw
abbrev polynomialInputLaw := PolynomialSpec.polynomialInputLaw
abbrev fixedPhasePath := PolynomialSpec.fixedPhasePath
abbrev leadingPhaseCoefficient := PolynomialSpec.leadingPhaseCoefficient
abbrev polynomialPhasePath := PolynomialSpec.polynomialPhasePath
abbrev fixedPhasePositionLaw := PolynomialSpec.fixedPhasePositionLaw
abbrev polynomialPhasePositionLaw := PolynomialSpec.polynomialPhasePositionLaw
abbrev fixedPhaseLaw := PolynomialSpec.fixedPhaseLaw
abbrev polynomialPhaseLaw := PolynomialSpec.polynomialPhaseLaw
abbrev HasPolynomialScale := PolynomialSpec.HasPolynomialScale

theorem measurable_fixedPhasePath (t : ℝ) (η : Circle) :
    Measurable (fixedPhasePath t η) := by
  apply Measurable.of_eval
  intro h
  change Measurable (fun u : ℝ => η * Circle.exp (t * Real.log u))
  exact measurable_const.mul
    (Circle.exp.continuous.measurable.comp (measurable_const.mul Real.measurable_log))

theorem measurable_polynomialPhasePath (d : Positive) (β : ℝ) :
    Measurable (fun x : ℝ × (Fin (d : ℕ) → ℝ) =>
      polynomialPhasePath d β x.1 x.2) := by
  apply Measurable.of_eval
  intro h
  unfold polynomialPhasePath PolynomialSpec.polynomialPhasePath
    PolynomialSpec.leadingPhaseCoefficient
  apply Circle.exp.continuous.measurable.comp
  refine Measurable.add (Finset.measurable_sum _ fun a _ => ?_) ?_
  · exact ((measurable_pi_apply a).comp measurable_snd).mul_const _
  · exact (measurable_const.div (measurable_const.mul (measurable_fst.pow_const _))).mul_const _

@[simp] theorem fixedPhasePositionLaw_fst (t : ℝ) (η : Circle) :
    (fixedPhasePositionLaw t η).map Prod.fst = unitIntervalUniform := by
  apply Subtype.ext
  change Measure.map Prod.fst (Measure.map (fun u => (u, fixedPhasePath t η u))
    (unitIntervalUniform : Measure ℝ)) = (unitIntervalUniform : Measure ℝ)
  exact (Measure.map_map measurable_fst
    (measurable_id.prodMk (measurable_fixedPhasePath t η))).trans Measure.map_id

@[simp] theorem fixedPhasePositionLaw_snd (t : ℝ) (η : Circle) :
    (fixedPhasePositionLaw t η).map Prod.snd = fixedPhaseLaw t η := by
  apply Subtype.ext
  exact Measure.map_map measurable_snd (measurable_id.prodMk (measurable_fixedPhasePath t η))

@[simp] theorem polynomialPhasePositionLaw_fst (d : Positive) (β : ℝ) :
    (polynomialPhasePositionLaw d β).map Prod.fst = unitIntervalUniform := by
  apply Subtype.ext
  change Measure.map Prod.fst
    (Measure.map (fun x : ℝ × (Fin (d : ℕ) → ℝ) =>
      (x.1, polynomialPhasePath d β x.1 x.2))
      (polynomialInputLaw d : Measure _)) = (unitIntervalUniform : Measure ℝ)
  rw [Measure.map_map measurable_fst
    (measurable_fst.prodMk (measurable_polynomialPhasePath d β))]
  change Measure.map Prod.fst ((unitIntervalUniform : Measure ℝ).prod
    (lowerAngleLaw d : Measure (Fin (d : ℕ) → ℝ))) = (unitIntervalUniform : Measure ℝ)
  simp

@[simp] theorem polynomialPhasePositionLaw_snd (d : Positive) (β : ℝ) :
    (polynomialPhasePositionLaw d β).map Prod.snd = polynomialPhaseLaw d β := by
  apply Subtype.ext
  exact Measure.map_map measurable_snd
    (measurable_fst.prodMk (measurable_polynomialPhasePath d β))

end
end ComplexShiftLimits
