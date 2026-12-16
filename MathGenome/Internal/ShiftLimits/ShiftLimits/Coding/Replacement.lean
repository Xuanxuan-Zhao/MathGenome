import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Replacement
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineReplace

namespace ShiftLimits.Coding.Replacement

open OrdinaryV89

theorem testField_le_dilationInvariant : ReplacementSpec.fieldSubsetStatement :=
  AffineReference.testField_le_dilationInvariant

theorem projectedReading_properties : ReplacementSpec.projectedReadingStatement :=
  AffineReference.projectedReading_properties

theorem replacement : ReplacementSpec.replacementStatement :=
  AffineReplace.replacement

theorem conjugate_replacement : ReplacementSpec.conjugateReplacementStatement :=
  AffineReplace.conjugate_replacement

theorem projected_correlation : ReplacementSpec.projectedCorrelationStatement :=
  AffineReplace.projected_correlation

end ShiftLimits.Coding.Replacement
