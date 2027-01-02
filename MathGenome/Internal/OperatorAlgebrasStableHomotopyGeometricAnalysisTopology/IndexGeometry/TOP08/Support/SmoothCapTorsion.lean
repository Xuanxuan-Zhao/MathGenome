import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothCapTorsion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapFlagFactor
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapDualBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.CapFlagSubdivision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SimpleMaps

namespace IndexGeometry.TOP08.SmoothCapTorsion

/-- The relative-first cap map has zero torsion on the chosen component.
The two comparisons use the same lifted flag basis. -/
theorem simple : SmoothCapTorsionSpec.statement := by
  intro M _ P
  let _ := P.cw
  intro z hz b R T hR hT C D U P₁ P₂ E f w hw hf
  obtain ⟨J, y, l, a, r, hy, hc, he, hs, hl, ha, hr, hom⟩ :=
    factor M P z hz b R T hR hT C D U P₁ P₂ E f w hw hf
  have dual := CapDualBlocks.simple M P z hz b R hR C U P₁ E J y l a hy hc he hs hl ha
  have subdivision := CapFlagSubdivision.simple M P b T hT D P₂ J r hr
  apply (SimpleMaps.chainHomotopyProof (SimpleMaps.comp r a) f hom 0).mp
  simpa only [add_zero] using SimpleMaps.chainCompositionProof a r 0 0 dual subdivision

end IndexGeometry.TOP08.SmoothCapTorsion
