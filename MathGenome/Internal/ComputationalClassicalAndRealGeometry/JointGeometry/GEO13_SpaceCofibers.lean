import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison

/-!
# Space cofibers

The assembly has its own theorem declarations for the parent specification.
Each is proved by the corresponding child theorem.
-/

universe u v r

namespace JointGeometry.SpaceCofibers.Assembly

theorem cellularApproximation : Specs.Expected.cellularApproximation.{u,v} :=
  JointGeometry.SpaceCofibers.cellularApproximation

theorem compactMapFiniteSkeleton : Specs.Expected.compactMapFiniteSkeleton.{u,v} :=
  JointGeometry.SpaceCofibers.compactMapFiniteSkeleton

theorem skeletalCohomology : Specs.Expected.skeletalCohomology.{u,r} :=
  JointGeometry.SpaceCofibers.skeletalCohomology

theorem quotientHomotopyEquivalence : Specs.Expected.quotientHomotopyEquivalence.{u} :=
  JointGeometry.SpaceCofibers.quotientHomotopyEquivalence

theorem quotientCohomology : Specs.Expected.quotientCohomology.{u,r} :=
  JointGeometry.SpaceCofibers.quotientCohomology

theorem mappingConeExact : Specs.Expected.mappingConeExact.{u} :=
  JointGeometry.SpaceCofibers.mappingConeExact

theorem mappingConeBoundaryExact : Specs.Expected.mappingConeBoundaryExact.{u} :=
  JointGeometry.SpaceCofibers.mappingConeBoundaryExact

theorem suspensionExact : Specs.Expected.suspensionExact.{u} :=
  JointGeometry.SpaceCofibers.suspensionExact

theorem suspensionCohomology : Specs.Expected.suspensionCohomology.{u,r} :=
  JointGeometry.SpaceCofibers.suspensionCohomology

theorem connectingNatural : Specs.Expected.connectingNatural.{u,r} :=
  JointGeometry.SpaceCofibers.connectingNatural

theorem puppeNaturality : Specs.Expected.puppeNaturality.{u} :=
  JointGeometry.SpaceCofibers.puppeNaturality

theorem puppeExact : Specs.Expected.puppeExact.{u} :=
  JointGeometry.SpaceCofibers.puppeExact

theorem reducedQuotientIdentification : Specs.Expected.reducedQuotientIdentification.{u,r} :=
  JointGeometry.SpaceCofibers.reducedQuotientIdentification

theorem subcomplexSuspension : Specs.Expected.subcomplexSuspension.{u,r} :=
  JointGeometry.SpaceCofibers.subcomplexSuspension

theorem reducedPairLongExact : Specs.Expected.reducedPairLongExact.{u,r} :=
  JointGeometry.SpaceCofibers.reducedPairLongExact

theorem contractiblePairConnecting : Specs.Expected.contractiblePairConnecting.{u,r} :=
  JointGeometry.SpaceCofibers.contractiblePairConnecting

theorem connectingThroughCofiber : Specs.Expected.connectingThroughCofiber.{u,r} :=
  JointGeometry.SpaceCofibers.connectingThroughCofiber

end JointGeometry.SpaceCofibers.Assembly
