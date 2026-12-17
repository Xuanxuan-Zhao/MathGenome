import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DAffineData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayRecords
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayProjection

namespace ArithmeticShiftLaws.DAffineData

open ComplexShiftLimits.Companion

noncomputable section

abbrev Phases := @OrdinaryV89.AffineRecords.Phases
abbrev Readings := @OrdinaryV89.AffineRecords.Readings
abbrev Record := @OrdinaryV89.AffineRecords.Record
abbrev PositiveRecord := @OrdinaryV89.AffineRecords.PositiveRecord
abbrev compactify := @OrdinaryV89.AffineRecords.compactify
abbrev time := @OrdinaryV89.AffineRecords.time
abbrev phaseLaw := @OrdinaryV89.AffineRecords.phaseLaw

abbrev multiplierFactors := @ArrayRecords.multiplierFactors
abbrev sample := @ArrayRecords.sample
abbrev finiteLaw := @ArrayRecords.finiteLaw
abbrev rowLaw := @ArrayRecords.rowLaw
abbrev ConvergesAt := @ArrayRecords.ConvergesAt
abbrev PrefixLimits := @ArrayRecords.PrefixLimits

abbrev shiftBy := @ArrayRecords.shiftBy
abbrev shift := @ArrayRecords.shift
abbrev dilate := @ArrayRecords.dilate
abbrev reverseDilation := @ArrayRecords.reverseDilation
abbrev Model := @OrdinaryV89.AffineModelSpec.Model

abbrev encodeReading := @DiskCodesSpec.encodeReading
abbrev decodeReading := @DiskCodesSpec.decodeReading
abbrev encode := @DiskCodesSpec.encode
abbrev decode := @DiskCodesSpec.decode
abbrev Presentation := @ArrayModelSpec.Presentation
abbrev DecodesPrefixes := @ArrayLimitTestsSpec.DecodesPrefixes
abbrev periodicResidueWeight := @ArrayLimitTestsSpec.periodicResidueWeight

abbrev raw := @OrdinaryV89.CodingRawSpec.raw
abbrev reference := @ArrayProjection.reference
abbrev completedSpace := @ArrayProjection.completedSpace
abbrev completedReference := @ArrayProjection.completedReference

abbrev dilationInvariant := @ArrayProjection.dilationInvariant
abbrev primeDilationInvariant := @ArrayProjection.primeDilationInvariant
abbrev project := @ArrayProjection.project
abbrev shiftAt := @OrdinaryV89.AffineFieldsSpec.shiftAt
abbrev testCoordinates := @OrdinaryV89.AffineFieldsSpec.testCoordinates
abbrev IsTest := @ArrayProjection.IsTest
abbrev testField := @ArrayProjection.testField

abbrev reading := @ArrayProjection.reading
abbrev centralReading := @ArrayProjection.centralReading
abbrev shiftedReading := @ArrayProjection.shiftedReading
abbrev projectedReading := @ArrayProjection.projectedReading
abbrev shiftedProjectedReading := @ArrayProjection.shiftedProjectedReading

theorem sampleCoordinates : DAffineDataSpec.sampleCoordinatesStatement := by
  intro k α v hv N n ζ
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro j a b
  rfl

theorem measurableSample : DAffineDataSpec.measurableSampleStatement :=
  ArrayRecords.measurableSample

theorem finiteLawProbability : DAffineDataSpec.finiteLawProbabilityStatement :=
  ArrayRecords.finiteLawProbability

theorem normReadingLeOne : DAffineDataSpec.normReadingLeOneStatement :=
  ArrayProjection.normReadingLeOne

end

end ArithmeticShiftLaws.DAffineData
