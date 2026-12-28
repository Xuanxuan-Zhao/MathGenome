import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Thom

/-! Public names for the shared Thom pairs, restriction tests and support maps.
The orientation system and its fiber identifications are inputs to the test.
Construction of that system and existence of normalized classes are separate. -/
noncomputable section
namespace JointTopology.Thom
universe u v w

abbrev punctured : ThomSpec.puncturedType.{w} := @ThomSpec.punctured.{w}
abbrev fiberPair : ThomSpec.fiberPairType.{w} := @ThomSpec.fiberPair.{w}
abbrev fiberIn : ThomSpec.fiberInType.{w} := @ThomSpec.fiberIn.{w}
abbrev disk : ThomSpec.diskType.{w} := @ThomSpec.disk.{w}
abbrev diskPair : ThomSpec.diskPairType.{w} := @ThomSpec.diskPair.{w}
abbrev diskIn : ThomSpec.diskInType.{w} := @ThomSpec.diskIn.{w}
abbrev fiberDisk : ThomSpec.fiberDiskType.{w} := @ThomSpec.fiberDisk.{w}
abbrev compareFiber : ThomSpec.compareFiberType.{w} := @ThomSpec.compareFiber.{w}
abbrev diskFiberIn : ThomSpec.diskFiberInType.{w} := @ThomSpec.diskFiberIn.{w}
abbrev forget : ThomSpec.forgetType.{u,w} := @ThomSpec.forget.{u,w}
abbrev positiveTest : ThomSpec.positiveTestType.{u,w} := @ThomSpec.positiveTest.{u,w}
abbrev oriented : ThomSpec.orientedType.{u,w} := @ThomSpec.oriented.{u,w}
abbrev orientedDisk : ThomSpec.orientedDiskType.{u,w} := @ThomSpec.orientedDisk.{u,w}
abbrev boundaries : ThomSpec.boundariesType.{u,v,w} := @ThomSpec.boundaries.{u,v,w}
abbrev cycles : ThomSpec.cyclesType.{u,v,w} := @ThomSpec.cycles.{u,v,w}
abbrev modSub : ThomSpec.modSubType.{u,v} := @ThomSpec.modSub.{u,v}
abbrev localH : ThomSpec.localHType.{u,v,w} := @ThomSpec.localH.{u,v,w}
abbrev orientationFiber : ThomSpec.orientationFiberType.{w} := @ThomSpec.orientationFiber.{w}
abbrev projection : ThomSpec.projectionType.{w} := @ThomSpec.projection.{w}
abbrev twist : ThomSpec.twistType.{u,v,w} := @ThomSpec.twist.{u,v,w}
abbrev evaluates : ThomSpec.evaluatesType.{u,v,w} := @ThomSpec.evaluates.{u,v,w}
abbrev twisted : ThomSpec.twistedType.{u,v,w} := @ThomSpec.twisted.{u,v,w}
abbrev twistedDisk : ThomSpec.twistedDiskType.{u,v,w} := @ThomSpec.twistedDisk.{u,v,w}
abbrev ambient : ThomSpec.ambientType.{w} := @ThomSpec.ambient.{w}
abbrev normalDisk : ThomSpec.normalDiskType.{w} := @ThomSpec.normalDisk.{w}
abbrev normalPair : ThomSpec.normalPairType.{w} := @ThomSpec.normalPair.{w}
abbrev normalIn : ThomSpec.normalInType.{w} := @ThomSpec.normalIn.{w}
abbrev embedded : ThomSpec.embeddedType.{u,w} := @ThomSpec.embedded.{u,w}
abbrev signedPoints : ThomSpec.signedPointsType.{u,w} := @ThomSpec.signedPoints.{u,w}
abbrev absolutePair : ThomSpec.absolutePairType.{w} := @ThomSpec.absolutePair.{w}
abbrev dropSupport : ThomSpec.dropSupportType.{u,v,w} := @ThomSpec.dropSupport.{u,v,w}
abbrev dropCycles : ThomSpec.dropCyclesType.{u,v,w} := @ThomSpec.dropCycles.{u,v,w}
abbrev forgetLocal : ThomSpec.forgetLocalType.{u,v,w} := @ThomSpec.forgetLocal.{u,v,w}

end JointTopology.Thom
