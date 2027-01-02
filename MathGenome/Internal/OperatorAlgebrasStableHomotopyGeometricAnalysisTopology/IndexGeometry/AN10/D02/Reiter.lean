import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.D02.Reiter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Reiter
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.AbelianVectors

namespace IndexGeometry.AN10.D02
universe u

theorem reiter : Spec.reiter.{u} := by
  refine ⟨Reiter.equivalences, ?_⟩
  intro G _ _ _ _ _
  obtain ⟨μ, hμ⟩ := Haar.exists_leftHaar G
  obtain ⟨mean_iff_one, one_iff_two⟩ := Reiter.equivalences μ hμ
  exact mean_iff_one.mpr (one_iff_two.mpr (AbelianVectors.reiterTwo μ hμ))

end IndexGeometry.AN10.D02
