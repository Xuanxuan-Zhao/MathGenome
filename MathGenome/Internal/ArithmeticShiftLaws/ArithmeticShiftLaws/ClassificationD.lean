import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ClassificationD
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.NecessityD
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.Realize

open MeasureTheory

namespace ArithmeticShiftLaws

private theorem realizationEmpiricalLaw_eq_empiricalJoint
    {I : Type} {r : ℕ} (N : ℕ+) (t : I → ℝ) (d : Fin r → ℂ)
    (X : ℕ → Fin r → ℂ) :
    RealizeSpec.realizationEmpiricalLaw N t d X = NecessityDSpec.empiricalJoint d X N t := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [RealizeSpec.realizationEmpiricalLaw, NecessityDSpec.empiricalJoint,
    ComplexShiftLimits.ShiftSpec.markedEmpiricalLaw, ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (by fun_prop) (measurable_of_countable _)]
  rfl

theorem classificationD : ClassificationDSpec.classificationDStatement := by
  refine ⟨ordinaryNecessity, markedNecessity, ?_⟩
  intro I _ r N t μ κ joint d hBackground hModel
  obtain ⟨φ, X, hφ, hN, hPhase, hJoint, hObservation⟩ :=
    deterministicRealization r N t μ κ joint d hBackground hModel
  refine ⟨φ, X, hφ, hN, hPhase, ⟨hN.2, ?_⟩, hObservation⟩
  simpa only [realizationEmpiricalLaw_eq_empiricalJoint] using hJoint

end ArithmeticShiftLaws
