import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFlightData
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiTargetDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrDefWitness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Fields

noncomputable section

namespace YeChenII

@[inherit_doc HiFlightDataSpec.FlightUnitLebesguePoint]
abbrev FlightUnitLebesguePoint := HiFlightDataSpec.FlightUnitLebesguePoint

@[inherit_doc HiFlightDataSpec.flightUnitsOnSphere]
abbrev flightUnitsOnSphere := @HiFlightDataSpec.flightUnitsOnSphere

@[inherit_doc HiFlightDataSpec.FlightWitnessPrefix]
abbrev FlightWitnessPrefix := HiFlightDataSpec.FlightWitnessPrefix

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment]
abbrev CriticalFlightSegment := @HiFlightDataSpec.CriticalFlightSegment

namespace CriticalFlightSegment

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment.level]
abbrev level := @HiFlightDataSpec.CriticalFlightSegment.level

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment.length]
abbrev length := @HiFlightDataSpec.CriticalFlightSegment.length

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment.criticalValue]
abbrev criticalValue := @HiFlightDataSpec.CriticalFlightSegment.criticalValue

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment.landing]
abbrev landing := @HiFlightDataSpec.CriticalFlightSegment.landing

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment.sourceRadius]
abbrev sourceRadius := @HiFlightDataSpec.CriticalFlightSegment.sourceRadius

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment.suffixRadius]
abbrev suffixRadius := @HiFlightDataSpec.CriticalFlightSegment.suffixRadius

@[inherit_doc HiFlightDataSpec.CriticalFlightSegment.suffixWidth]
abbrev suffixWidth := @HiFlightDataSpec.CriticalFlightSegment.suffixWidth

end CriticalFlightSegment

@[inherit_doc HiFlightDataSpec.CriticalFlightData]
abbrev CriticalFlightData := @HiFlightDataSpec.CriticalFlightData

namespace CriticalFlightData

@[inherit_doc HiFlightDataSpec.CriticalFlightData.prefixLength]
abbrev prefixLength := @HiFlightDataSpec.CriticalFlightData.prefixLength

@[inherit_doc HiFlightDataSpec.CriticalFlightData.source]
abbrev source := @HiFlightDataSpec.CriticalFlightData.source

@[inherit_doc HiFlightDataSpec.CriticalFlightData.firstClearanceTime]
abbrev firstClearanceTime := @HiFlightDataSpec.CriticalFlightData.firstClearanceTime

@[inherit_doc HiFlightDataSpec.CriticalFlightData.totalLength]
abbrev totalLength := @HiFlightDataSpec.CriticalFlightData.totalLength

end CriticalFlightData
end YeChenII
