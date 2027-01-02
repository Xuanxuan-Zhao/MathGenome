import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamVertex
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SeamMiddle

/-! Shared marked seam data for TOP-08 4.A17. The three propositions
are exposed here so their proofs can use the same definitions. -/

noncomputable section
namespace IndexGeometry.TOP08.SeamData

abbrev Product : SeamTopSpec.ProductType := @SeamTopSpec.Product
abbrev Switch : SeamTopSpec.SwitchType := @SeamTopSpec.Switch
abbrev Geometric : SeamTopSpec.GeometricType := @SeamTopSpec.Geometric
abbrev CapBoundary : SeamTopSpec.CapBoundaryType := @SeamTopSpec.CapBoundary
abbrev CapData : SeamTopSpec.CapDataType := @SeamTopSpec.CapData
abbrev Middle : SeamTopSpec.MiddleType := @SeamTopSpec.Middle

abbrev topStatement : Prop := SeamTopSpec.statement
abbrev vertexStatement : Prop := SeamVertexSpec.statement
abbrev middleStatement : Prop := SeamMiddleSpec.statement

end IndexGeometry.TOP08.SeamData
