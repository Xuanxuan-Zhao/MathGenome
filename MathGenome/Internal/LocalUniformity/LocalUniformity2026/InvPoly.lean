import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPoly

namespace LocalUniformity.InvPoly

noncomputable section

/- Public names for the ordinary total-degree interfaces used in Appendices N–U. -/
def totalDegree : InvPolySpec.Types.totalDegreeType :=
  @InvPolySpec.totalDegree

abbrev MultiIndex : InvPolySpec.Types.multiIndexType :=
  @InvPolySpec.MultiIndex

def monomial : InvPolySpec.Types.monomialType :=
  @InvPolySpec.monomial

abbrev AdaptedPolynomial.{u, v} : InvPolySpec.Types.adaptedPolynomialType.{u, v} :=
  @InvPolySpec.AdaptedPolynomial.{u, v}

def logPolynomial.{u, v} : InvPolySpec.Types.logPolynomialType.{u, v} :=
  @InvPolySpec.AdaptedPolynomial.logPolynomial.{u, v}

def eval.{u, v} : InvPolySpec.Types.evalType.{u, v} :=
  @InvPolySpec.AdaptedPolynomial.eval.{u, v}

def IsAdapted.{u, v} : InvPolySpec.Types.isAdaptedType.{u, v} :=
  @InvPolySpec.IsAdapted.{u, v}

def SmoothAtScale.{u, v} : InvPolySpec.Types.smoothAtScaleType.{u, v} :=
  @InvPolySpec.SmoothAtScale.{u, v}

def RationalPolynomial.{u, v} : InvPolySpec.Types.rationalPolynomialType.{u, v} :=
  @InvPolySpec.RationalPolynomial.{u, v}

def IntegralFrequency.{u, v} : InvPolySpec.Types.integralFrequencyType.{u, v} :=
  @InvPolySpec.IntegralFrequency.{u, v}

def IsRationalCentralSpace.{u, v} : InvPolySpec.Types.isRationalCentralSpaceType.{u, v} :=
  @InvPolySpec.IsRationalCentralSpace.{u, v}

def HasVerticalFrequency.{u, v} : InvPolySpec.Types.hasVerticalFrequencyType.{u, v} :=
  @InvPolySpec.HasVerticalFrequency.{u, v}

abbrev HorizontalSpace.{u, v} : InvPolySpec.Types.horizontalSpaceType.{u, v} :=
  @InvPolySpec.HorizontalSpace.{u, v}

def horizontalProjection.{u, v} : InvPolySpec.Types.horizontalProjectionType.{u, v} :=
  @InvPolySpec.horizontalProjection.{u, v}

def horizontalLayer.{u, v} : InvPolySpec.Types.horizontalLayerType.{u, v} :=
  @InvPolySpec.horizontalLayer.{u, v}

def leftNestedBracket.{u, v} : InvPolySpec.Types.leftNestedBracketType.{u, v} :=
  @InvPolySpec.leftNestedBracket.{u, v}

def topCharacterWeight.{u, v} : InvPolySpec.Types.topCharacterWeightType.{u, v} :=
  @InvPolySpec.topCharacterWeight.{u, v}

def ControlledHorizontalCoordinates.{u, v} : InvPolySpec.Types.controlledHorizontalCoordinatesType.{u, v} :=
  @InvPolySpec.ControlledHorizontalCoordinates.{u, v}

def HorizontalConclusion.{u, v} : InvPolySpec.Types.horizontalConclusionType.{u, v} :=
  @InvPolySpec.HorizontalConclusion.{u, v}

def CentralFactorization.{u, v} : InvPolySpec.Types.centralFactorizationType.{u, v} :=
  @InvPolySpec.CentralFactorization.{u, v}

end

end LocalUniformity.InvPoly
