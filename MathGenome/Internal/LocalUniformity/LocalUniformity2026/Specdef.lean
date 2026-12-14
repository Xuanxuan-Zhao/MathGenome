import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef

namespace LocalUniformity.Specdef

noncomputable section

def dyadicPrimeBand : SpecdefSpec.dyadicPrimeBandType :=
  SpecdefSpec.dyadicPrimeBand

def logPrimeBand : SpecdefSpec.logPrimeBandType :=
  SpecdefSpec.logPrimeBand

def logPrimeBandLaw : SpecdefSpec.logPrimeBandLawType :=
  SpecdefSpec.logPrimeBandLaw

def logPrimeBandWeight : SpecdefSpec.logPrimeBandWeightType :=
  SpecdefSpec.logPrimeBandWeight

def IsTerminalWeightData.{w} : SpecdefSpec.IsTerminalWeightDataType.{w} :=
  @SpecdefSpec.IsTerminalWeightData.{w}

def IsTerminalScale.{w} : SpecdefSpec.IsTerminalScaleType.{w} :=
  @SpecdefSpec.IsTerminalScale.{w}

def initialWeight : SpecdefSpec.initialWeightType :=
  SpecdefSpec.initialWeight

def intermediateWeight : SpecdefSpec.intermediateWeightType :=
  SpecdefSpec.intermediateWeight

def terminalWeight : SpecdefSpec.terminalWeightType :=
  SpecdefSpec.terminalWeight

def filtrationStretch : SpecdefSpec.filtrationStretchType :=
  SpecdefSpec.filtrationStretch

def characteristicLayer.{u, v} : SpecdefSpec.characteristicLayerType.{u, v} :=
  @SpecdefSpec.characteristicLayer.{u, v}

def IsSmoothMask : SpecdefSpec.IsSmoothMaskType :=
  SpecdefSpec.IsSmoothMask

def IsPeriodicMask : SpecdefSpec.IsPeriodicMaskType :=
  SpecdefSpec.IsPeriodicMask

def IsTerminalNilsequence.{u, v} : SpecdefSpec.IsTerminalNilsequenceType :=
  SpecdefSpec.IsTerminalNilsequence.{u, v}

def terminalAtomValue : SpecdefSpec.terminalAtomValueType :=
  SpecdefSpec.terminalAtomValue

def IsTerminalAtom.{u, v} : SpecdefSpec.IsTerminalAtomType :=
  SpecdefSpec.IsTerminalAtom.{u, v}

def intervalWeight : SpecdefSpec.intervalWeightType :=
  SpecdefSpec.intervalWeight

def HasTerminalBias : SpecdefSpec.HasTerminalBiasType :=
  SpecdefSpec.HasTerminalBias

def IsBiasedList.{u, v} : SpecdefSpec.IsBiasedListType :=
  @SpecdefSpec.IsBiasedList.{u, v}

def HasBiasedLists.{w, u, v} : SpecdefSpec.HasBiasedListsType.{w} :=
  @SpecdefSpec.HasBiasedLists.{w, u, v}

end

end LocalUniformity.Specdef
