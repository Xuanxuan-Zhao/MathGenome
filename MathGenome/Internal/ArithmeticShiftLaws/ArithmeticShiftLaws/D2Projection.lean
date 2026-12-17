import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.D2Projection
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ProjectionProduct

namespace ArithmeticShiftLaws.D2Projection

open ComplexShiftLimits.Companion
open D2ProjectionSpec

theorem testField_le_dilationInvariant : testFieldSubsetStatement :=
  ArrayResponse.testField_le_dilationInvariant

theorem centralReading_invariant : centralReadingStatement :=
  ArrayResponse.centralReading_invariant

theorem projectedReading_properties : projectedReadingStatement :=
  ArrayResponse.projectedReading_properties

theorem zeroResponse : zeroResponseStatement :=
  ProjectionProduct.zeroResponse

theorem conjugateZeroResponse : conjugateZeroResponseStatement :=
  ProjectionProduct.conjugateZeroResponse

theorem productReplacement : productReplacementStatement :=
  ProjectionProduct.productReplacement

theorem periodicCorrelation : periodicCorrelationStatement := by
  intro k v e A h hh d ψ γ hγ
  let wordOnResidues (r : ZMod (d : ℕ)) := AArrayDataSpec.weightAt ψ (r.val : ℤ)
  exact ProjectionProduct.periodicCorrelation e A h hh d wordOnResidues γ hγ

end ArithmeticShiftLaws.D2Projection
