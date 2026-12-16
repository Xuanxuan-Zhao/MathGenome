import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApCalculus
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApTaylor
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApExponential
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApPhase

/-!
# Calculus, exponentials, and phases

The propositions for Appendix A.1 use the canonical MathGenome statements.
-/

namespace Specs.ShiftLimits.Classical.Calculus

noncomputable section

/-! ## Calculus on compact intervals and Darboux integration -/

abbrev compactBoxType : Prop := Specs.OrdinaryV89.ApCalculus.compactBoxType
abbrev continuousIntervalType : Prop := Specs.OrdinaryV89.ApCalculus.continuousIntervalType
abbrev rolleType : Prop := Specs.OrdinaryV89.ApCalculus.rolleType
abbrev meanValueType : Prop := Specs.OrdinaryV89.ApCalculus.meanValueType
abbrev fundamentalTheoremType : Prop := Specs.OrdinaryV89.ApCalculus.fundamentalTheoremType
abbrev chainRuleType : Prop := Specs.OrdinaryV89.ApCalculus.chainRuleType
abbrev productRuleType : Prop := Specs.OrdinaryV89.ApCalculus.productRuleType
abbrev scalarProductRuleType : Prop := Specs.OrdinaryV89.ApCalculus.scalarProductRuleType
abbrev integrationByPartsType : Prop := Specs.OrdinaryV89.ApCalculus.integrationByPartsType
abbrev mixedPartialsType : Prop := Specs.OrdinaryV89.ApCalculus.mixedPartialsType
abbrev coordinateMixedPartialsType : Prop := Specs.OrdinaryV89.ApCalculus.coordinateMixedPartialsType
abbrev stepIntegralType : Prop := Specs.OrdinaryV89.ApCalculus.stepIntegralType
abbrev darbouxBoundsType : Prop := Specs.OrdinaryV89.ApCalculus.darbouxBoundsType
abbrev darbouxApproximationType : Prop := Specs.OrdinaryV89.ApCalculus.darbouxApproximationType
abbrev darbouxAgreementType : Prop := Specs.OrdinaryV89.ApCalculus.darbouxAgreementType

/-! ## Taylor's formula with integral remainder along a segment -/

universe u v

abbrev taylorAlongSegmentType : Prop := Specs.OrdinaryV89.ApTaylor.taylorAlongSegmentType.{u, v}

/-! ## The exponential and logarithm -/

abbrev expSeriesType : Prop := Specs.OrdinaryV89.ApExponential.expSeriesType
abbrev expGeometricTailType : Prop := Specs.OrdinaryV89.ApExponential.expGeometricTailType
abbrev expAdditionType : Prop := Specs.OrdinaryV89.ApExponential.expAdditionType
abbrev expNonvanishingType : Prop := Specs.OrdinaryV89.ApExponential.expNonvanishingType
abbrev expDerivativeType : Prop := Specs.OrdinaryV89.ApExponential.expDerivativeType
abbrev realExpType : Prop := Specs.OrdinaryV89.ApExponential.realExpType
abbrev realLogType : Prop := Specs.OrdinaryV89.ApExponential.realLogType
abbrev negLogSeriesType : Prop := Specs.OrdinaryV89.ApExponential.negLogSeriesType
abbrev negLogRemainderType : Prop := Specs.OrdinaryV89.ApExponential.negLogRemainderType
abbrev negLogExponentiationType : Prop := Specs.OrdinaryV89.ApExponential.negLogExponentiationType

/-! ## Trigonometric coordinates and the circle -/

abbrev cType := Specs.OrdinaryV89.ApPhase.cType
def cValue : cType := Specs.OrdinaryV89.ApPhase.cValue
abbrev sType := Specs.OrdinaryV89.ApPhase.sType
def sValue : sType := Specs.OrdinaryV89.ApPhase.sValue
abbrev aType := Specs.OrdinaryV89.ApPhase.aType
def aValue : aType := Specs.OrdinaryV89.ApPhase.aValue
abbrev ExponentialCoordinates : Prop := Specs.OrdinaryV89.ApPhase.ExponentialCoordinates
abbrev CosineAtTwo : Prop := Specs.OrdinaryV89.ApPhase.CosineAtTwo
abbrev FirstPositiveZero : Prop := Specs.OrdinaryV89.ApPhase.FirstPositiveZero
abbrev QuarterTurn : Prop := Specs.OrdinaryV89.ApPhase.QuarterTurn
abbrev SineBounds : Prop := Specs.OrdinaryV89.ApPhase.SineBounds
abbrev CircleIdentification : Prop := Specs.OrdinaryV89.ApPhase.CircleIdentification
abbrev NearestInteger : Prop := Specs.OrdinaryV89.ApPhase.NearestInteger
abbrev ChordBounds : Prop := Specs.OrdinaryV89.ApPhase.ChordBounds
abbrev IntegerEndpoints : Prop := Specs.OrdinaryV89.ApPhase.IntegerEndpoints

end

end Specs.ShiftLimits.Classical.Calculus
