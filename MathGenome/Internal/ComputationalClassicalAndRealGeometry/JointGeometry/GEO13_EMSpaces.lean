import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EMSpaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_Representability
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_LoopEquivalences
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_EMSpaces_HomotopyGroups

/-! The based mod-two Eilenberg–Mac Lane family. -/

universe u

namespace JointGeometry.EMSpaces

/-- The representing stages with their normalized suspension maps, based
loop equivalences, and homotopy groups. -/
theorem existsFamily : Specs.Expected.existsFamily.{u} := by
  obtain ⟨structureMap, hstructureMap⟩ := stageStructureMaps.{u}
  exact ⟨stageModel, stageClass, structureMap, stageHomotopyGroups, stageRepresents,
    cohomologySuspension, cohomologySuspension_normalized, cohomologySuspension_natural,
    hstructureMap⟩

end JointGeometry.EMSpaces
