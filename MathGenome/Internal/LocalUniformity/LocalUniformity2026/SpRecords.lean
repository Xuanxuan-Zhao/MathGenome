import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpRecords

namespace LocalUniformity.SpRecords

noncomputable section

def bandPrimes : SpRecordsSpec.bandPrimesType :=
  @SpRecordsSpec.bandPrimes

def primeCount : SpRecordsSpec.primeCountType :=
  @SpRecordsSpec.primeCount

def incidence.{w,z} : SpRecordsSpec.incidenceType.{w,z} :=
  @SpRecordsSpec.Incidence.{w,z}

def recordsBetween.{w,z} : SpRecordsSpec.recordsBetweenType.{w,z} :=
  @SpRecordsSpec.recordsBetween.{w,z}

def edgeCount.{w,z} : SpRecordsSpec.edgeCountType.{w,z} :=
  @SpRecordsSpec.edgeCount.{w,z}

def multiplicity.{w,z} : SpRecordsSpec.multiplicityType.{w,z} :=
  @SpRecordsSpec.multiplicity.{w,z}

def positionBounds : SpRecordsSpec.positionBoundsType :=
  @SpRecordsSpec.PositionBounds

def comparisonGraph.{u,v,w,z} : SpRecordsSpec.comparisonGraphType.{u,v,w,z} :=
  @SpRecordsSpec.ComparisonGraph.{u,v,w,z}

def density.{u,v,w,z} : SpRecordsSpec.densityType.{u,v,w,z} :=
  @SpRecordsSpec.density.{u,v,w,z}

def lift.{u,v,w,z} : SpRecordsSpec.liftType.{u,v,w,z} :=
  @SpRecordsSpec.Lift.{u,v,w,z}

def liftLength.{u,v,w,z} : SpRecordsSpec.liftLengthType.{u,v,w,z} :=
  @SpRecordsSpec.liftLength.{u,v,w,z}

def liftWindow.{u,v,w,z} : SpRecordsSpec.liftWindowType.{u,v,w,z} :=
  @SpRecordsSpec.liftWindow.{u,v,w,z}

def liftError.{u,v,w,z} : SpRecordsSpec.liftErrorType.{u,v,w,z} :=
  @SpRecordsSpec.liftError.{u,v,w,z}

def isCompositeLift.{u,v,w,z} : SpRecordsSpec.isCompositeLiftType.{u,v,w,z} :=
  @SpRecordsSpec.IsCompositeLift.{u,v,w,z}

def hasRescaledHeightAtMost.{u,v} : SpRecordsSpec.hasRescaledHeightAtMostType.{u,v} :=
  @SpRecordsSpec.HasRescaledHeightAtMost.{u,v}

def isLeastSamplingInteger.{u,v} : SpRecordsSpec.isLeastSamplingIntegerType.{u,v} :=
  @SpRecordsSpec.IsLeastSamplingInteger.{u,v}

def hasSplit.{u,v,w,z} : SpRecordsSpec.hasSplitType.{u,v,w,z} :=
  @SpRecordsSpec.HasSplit.{u,v,w,z}

def isRationalAbelianAtHeight.{u,v} : SpRecordsSpec.isRationalAbelianAtHeightType.{u,v} :=
  @SpRecordsSpec.IsRationalAbelianAtHeight.{u,v}

def hasControlledLeftFactor.{u,v} : SpRecordsSpec.hasControlledLeftFactorType.{u,v} :=
  @SpRecordsSpec.HasControlledLeftFactor.{u,v}

def hasCommonFlow.{u,v,w,z} : SpRecordsSpec.hasCommonFlowType.{u,v,w,z} :=
  @SpRecordsSpec.HasCommonFlow.{u,v,w,z}

end

end LocalUniformity.SpRecords
