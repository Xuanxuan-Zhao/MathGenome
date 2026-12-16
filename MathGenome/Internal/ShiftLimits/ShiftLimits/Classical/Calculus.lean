import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Calculus
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApCalculus
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApTaylor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApExponential
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPhase

/-!
# Calculus, exponentials, and phases

Appendix A.1 via the corresponding MathGenome proofs.
-/

namespace ShiftLimits.Classical.Calculus

noncomputable section

/-! ## Calculus on compact intervals and Darboux integration -/

theorem compactBox : Specs.ShiftLimits.Classical.Calculus.compactBoxType :=
  OrdinaryV89.ApCalculus.compactBox

theorem continuousInterval : Specs.ShiftLimits.Classical.Calculus.continuousIntervalType :=
  OrdinaryV89.ApCalculus.continuousInterval

theorem rolle : Specs.ShiftLimits.Classical.Calculus.rolleType :=
  OrdinaryV89.ApCalculus.rolle

theorem meanValue : Specs.ShiftLimits.Classical.Calculus.meanValueType :=
  OrdinaryV89.ApCalculus.meanValue

theorem fundamentalTheorem : Specs.ShiftLimits.Classical.Calculus.fundamentalTheoremType :=
  OrdinaryV89.ApCalculus.fundamentalTheorem

theorem chainRule : Specs.ShiftLimits.Classical.Calculus.chainRuleType :=
  OrdinaryV89.ApCalculus.chainRule

theorem productRule : Specs.ShiftLimits.Classical.Calculus.productRuleType :=
  OrdinaryV89.ApCalculus.productRule

theorem scalarProductRule : Specs.ShiftLimits.Classical.Calculus.scalarProductRuleType :=
  OrdinaryV89.ApCalculus.scalarProductRule

theorem integrationByParts : Specs.ShiftLimits.Classical.Calculus.integrationByPartsType :=
  OrdinaryV89.ApCalculus.integrationByParts

theorem mixedPartials : Specs.ShiftLimits.Classical.Calculus.mixedPartialsType :=
  OrdinaryV89.ApCalculus.mixedPartials

theorem coordinateMixedPartials : Specs.ShiftLimits.Classical.Calculus.coordinateMixedPartialsType :=
  OrdinaryV89.ApCalculus.coordinateMixedPartials

theorem stepIntegral : Specs.ShiftLimits.Classical.Calculus.stepIntegralType :=
  OrdinaryV89.ApCalculus.stepIntegral

theorem darbouxBounds : Specs.ShiftLimits.Classical.Calculus.darbouxBoundsType :=
  OrdinaryV89.ApCalculus.darbouxBounds

theorem darbouxApproximation : Specs.ShiftLimits.Classical.Calculus.darbouxApproximationType :=
  OrdinaryV89.ApCalculus.darbouxApproximation

theorem darbouxAgreement : Specs.ShiftLimits.Classical.Calculus.darbouxAgreementType :=
  OrdinaryV89.ApCalculus.darbouxAgreement

/-! ## Taylor's formula with integral remainder along a segment -/

universe u v

theorem taylorAlongSegment : Specs.ShiftLimits.Classical.Calculus.taylorAlongSegmentType.{u, v} :=
  OrdinaryV89.ApTaylor.taylorAlongSegment.{u, v}

/-! ## The exponential and logarithm -/

theorem expSeries : Specs.ShiftLimits.Classical.Calculus.expSeriesType :=
  OrdinaryV89.ApExponential.expSeries

theorem expGeometricTail : Specs.ShiftLimits.Classical.Calculus.expGeometricTailType :=
  OrdinaryV89.ApExponential.expGeometricTail

theorem expAddition : Specs.ShiftLimits.Classical.Calculus.expAdditionType :=
  OrdinaryV89.ApExponential.expAddition

theorem expNonvanishing : Specs.ShiftLimits.Classical.Calculus.expNonvanishingType :=
  OrdinaryV89.ApExponential.expNonvanishing

theorem expDerivative : Specs.ShiftLimits.Classical.Calculus.expDerivativeType :=
  OrdinaryV89.ApExponential.expDerivative

theorem realExp : Specs.ShiftLimits.Classical.Calculus.realExpType :=
  OrdinaryV89.ApExponential.realExp

theorem realLog : Specs.ShiftLimits.Classical.Calculus.realLogType :=
  OrdinaryV89.ApExponential.realLog

theorem negLogSeries : Specs.ShiftLimits.Classical.Calculus.negLogSeriesType :=
  OrdinaryV89.ApExponential.negLogSeries

theorem negLogRemainder : Specs.ShiftLimits.Classical.Calculus.negLogRemainderType :=
  OrdinaryV89.ApExponential.negLogRemainder

theorem negLogExponentiation : Specs.ShiftLimits.Classical.Calculus.negLogExponentiationType :=
  OrdinaryV89.ApExponential.negLogExponentiation

/-! ## Trigonometric coordinates and the circle -/

def c : Specs.ShiftLimits.Classical.Calculus.cType :=
  OrdinaryV89.ApPhase.c

def s : Specs.ShiftLimits.Classical.Calculus.sType :=
  OrdinaryV89.ApPhase.s

def a : Specs.ShiftLimits.Classical.Calculus.aType :=
  OrdinaryV89.ApPhase.a

theorem exponentialCoordinates : Specs.ShiftLimits.Classical.Calculus.ExponentialCoordinates :=
  OrdinaryV89.ApPhase.exponentialCoordinates

theorem cosineAtTwo : Specs.ShiftLimits.Classical.Calculus.CosineAtTwo :=
  OrdinaryV89.ApPhase.cosineAtTwo

theorem firstPositiveZero : Specs.ShiftLimits.Classical.Calculus.FirstPositiveZero :=
  OrdinaryV89.ApPhase.firstPositiveZero

theorem quarterTurn : Specs.ShiftLimits.Classical.Calculus.QuarterTurn :=
  OrdinaryV89.ApPhase.quarterTurn

theorem sineBounds : Specs.ShiftLimits.Classical.Calculus.SineBounds :=
  OrdinaryV89.ApPhase.sineBounds

theorem circleIdentification : Specs.ShiftLimits.Classical.Calculus.CircleIdentification :=
  OrdinaryV89.ApPhase.circleIdentification

theorem nearestInteger : Specs.ShiftLimits.Classical.Calculus.NearestInteger :=
  OrdinaryV89.ApPhase.nearestInteger

theorem chordBounds : Specs.ShiftLimits.Classical.Calculus.ChordBounds :=
  OrdinaryV89.ApPhase.chordBounds

theorem integerEndpoints : Specs.ShiftLimits.Classical.Calculus.IntegerEndpoints :=
  OrdinaryV89.ApPhase.integerEndpoints

end

end ShiftLimits.Classical.Calculus
