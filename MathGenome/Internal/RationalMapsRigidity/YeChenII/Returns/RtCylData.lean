import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData

noncomputable section

namespace YeChenII

abbrev CylinderReturn := @RtCylDataSpec.CylinderReturn

namespace CylinderReturn

abbrev iterate := @RtCylDataSpec.CylinderReturn.iterate

abbrev finiteIterate := @RtCylDataSpec.CylinderReturn.finiteIterate

abbrev displacement := @RtCylDataSpec.CylinderReturn.displacement

abbrev radius := @RtCylDataSpec.CylinderReturn.radius

end CylinderReturn

abbrev CylinderInput := @RtCylDataSpec.CylinderInput

abbrev CylinderEnd := @RtCylDataSpec.CylinderEnd

abbrev CylinderInterval := @RtCylDataSpec.CylinderInterval

namespace CylinderInterval

abbrev interior := @RtCylDataSpec.CylinderInterval.interior

abbrev withEnds := @RtCylDataSpec.CylinderInterval.withEnds

abbrev endpoint := @RtCylDataSpec.CylinderInterval.endpoint

abbrev infinite := @RtCylDataSpec.CylinderInterval.infinite

abbrev atInfiniteEnd := @RtCylDataSpec.CylinderInterval.atInfiniteEnd

abbrev strip := @RtCylDataSpec.CylinderInterval.strip

end CylinderInterval

abbrev CylinderTrajectory := @RtCylDataSpec.CylinderTrajectory

namespace CylinderTrajectory

abbrev d := @RtCylDataSpec.CylinderTrajectory.d

end CylinderTrajectory

abbrev CylinderODE := @RtCylDataSpec.CylinderODE

abbrev CylinderStopTests := @RtCylDataSpec.CylinderStopTests

abbrev CylinderStopLongReturnBound := @RtCylDataSpec.CylinderStopLongReturnBound

abbrev StoppedCylinderCurve := @RtCylDataSpec.StoppedCylinderCurve

abbrev CylinderStopEndpoints := @RtCylDataSpec.CylinderStopEndpoints

abbrev CylinderData := @RtCylDataSpec.CylinderData

namespace CylinderData

abbrev graph := @RtCylDataSpec.CylinderData.graph

abbrev center := @RtCylDataSpec.CylinderData.center

abbrev step := @RtCylDataSpec.CylinderData.step

abbrev chart := @RtCylDataSpec.CylinderData.chart

abbrev inverseChart := @RtCylDataSpec.CylinderData.inverseChart

abbrev lift := @RtCylDataSpec.CylinderData.lift

abbrev truncatedHeights := @RtCylDataSpec.CylinderData.truncatedHeights

end CylinderData

abbrev CylinderGraph := @RtCylDataSpec.CylinderGraph

abbrev CylinderWindowsOn := @RtCylDataSpec.CylinderWindowsOn

abbrev CylinderWindowValueBound := @RtCylDataSpec.CylinderWindowValueBound

abbrev CylinderWindowDerivativeBound := @RtCylDataSpec.CylinderWindowDerivativeBound

abbrev CylinderTranslation := @RtCylDataSpec.CylinderTranslation

abbrev FixedCylinderWindows := @RtCylDataSpec.FixedCylinderWindows

abbrev CylinderLiftOnStrip := @RtCylDataSpec.CylinderLiftOnStrip

abbrev CylinderLiftDerivativeBound := @RtCylDataSpec.CylinderLiftDerivativeBound

abbrev CylinderLiftEquations := @RtCylDataSpec.CylinderLiftEquations

abbrev CylinderLongReturnBound := @RtCylDataSpec.CylinderLongReturnBound

abbrev CylinderEarlierReturnMargin := @RtCylDataSpec.CylinderEarlierReturnMargin

abbrev CylinderReturnConvergence := @RtCylDataSpec.CylinderReturnConvergence

abbrev ImprovedCylinderBounds := @RtCylDataSpec.ImprovedCylinderBounds

abbrev CylinderBoundedHeightConvergence := @RtCylDataSpec.CylinderBoundedHeightConvergence

abbrev CylinderCaps := @RtCylDataSpec.CylinderCaps

abbrev CylinderInfiniteEnds := @RtCylDataSpec.CylinderInfiniteEnds

abbrev CylinderZeros := @RtCylDataSpec.CylinderZeros

abbrev CylinderPartOne := @RtCylDataSpec.CylinderPartOne

abbrev CylinderPartTwo := @RtCylDataSpec.CylinderPartTwo

abbrev CylinderOutput := @RtCylDataSpec.CylinderOutput

end YeChenII
