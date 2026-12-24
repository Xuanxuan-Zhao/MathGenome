import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiBandDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Green
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limitdefs

noncomputable section

namespace YeChenII

@[inherit_doc HiBandSpec.historyBandScale]
abbrev historyBandScale : HiBandSpec.historyBandScale_type := HiBandSpec.historyBandScale

@[inherit_doc HiBandSpec.IsCompleteHistoryBand]
abbrev IsCompleteHistoryBand : HiBandSpec.IsCompleteHistoryBand_type :=
  @HiBandSpec.IsCompleteHistoryBand

@[inherit_doc HiBandSpec.historyBandWidth]
abbrev historyBandWidth : HiBandSpec.historyBandWidth_type := @HiBandSpec.historyBandWidth

@[inherit_doc HiBandSpec.HistoryBandHasConstantStatus]
abbrev HistoryBandHasConstantStatus : HiBandSpec.HistoryBandHasConstantStatus_type :=
  @HiBandSpec.HistoryBandHasConstantStatus

@[inherit_doc HiBandSpec.historyBandGreenValues]
abbrev historyBandGreenValues : HiBandSpec.historyBandGreenValues_type :=
  @HiBandSpec.historyBandGreenValues

@[inherit_doc HiBandSpec.historyBandGreenHeight]
abbrev historyBandGreenHeight : HiBandSpec.historyBandGreenHeight_type :=
  @HiBandSpec.historyBandGreenHeight

@[inherit_doc HiBandSpec.HasHistoryBandRepetition]
abbrev HasHistoryBandRepetition : HiBandSpec.HasHistoryBandRepetition_type :=
  @HiBandSpec.HasHistoryBandRepetition

@[inherit_doc HiBandSpec.HistoryBandData]
abbrev HistoryBandData : HiBandSpec.HistoryBandData_type := @HiBandSpec.HistoryBandData

@[inherit_doc HiBandSpec.IsSmallGreenBandSequence]
abbrev IsSmallGreenBandSequence : HiBandSpec.IsSmallGreenBandSequence_type :=
  @HiBandSpec.IsSmallGreenBandSequence

end YeChenII
