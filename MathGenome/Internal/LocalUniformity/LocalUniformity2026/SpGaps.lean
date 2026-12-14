import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGaps

namespace LocalUniformity.SpGaps

noncomputable def primeBand : SpGapsSpec.primeBandType :=
  SpGapsSpec.primeBand

noncomputable def primeCount : SpGapsSpec.primeCountType :=
  SpGapsSpec.primeCount

abbrev Record : SpGapsSpec.recordType :=
  SpGapsSpec.Record

noncomputable def recordUniverse : SpGapsSpec.recordUniverseType :=
  SpGapsSpec.recordUniverse

noncomputable def gap : SpGapsSpec.gapType :=
  SpGapsSpec.gap

noncomputable def unitOccupancy : SpGapsSpec.unitOccupancyType :=
  SpGapsSpec.unitOccupancy

def IsRetainedList : SpGapsSpec.retainedListType :=
  SpGapsSpec.IsRetainedList

def IsRetainedFamily : SpGapsSpec.retainedFamilyType :=
  SpGapsSpec.IsRetainedFamily

noncomputable def smallGapCutoff : SpGapsSpec.smallGapCutoffType :=
  SpGapsSpec.smallGapCutoff

def IsSelectionScale : SpGapsSpec.selectionScaleType :=
  SpGapsSpec.IsSelectionScale

noncomputable def normalizedGap : SpGapsSpec.normalizedGapType :=
  SpGapsSpec.normalizedGap

noncomputable def densityThreshold : SpGapsSpec.densityThresholdType :=
  SpGapsSpec.densityThreshold

def IsCharacterTestList : SpGapsSpec.characterTestListType :=
  SpGapsSpec.IsCharacterTestList

end LocalUniformity.SpGaps
