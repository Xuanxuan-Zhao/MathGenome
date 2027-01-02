import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Simplex

noncomputable section
namespace PC2D1.TOP01
open Specs.PC2D1.TOP01

abbrev delta : deltaType := @deltaValue

abbrev originalFace : originalFaceType := @originalFaceValue

abbrev barycenter : barycenterType := @barycenterValue

abbrev Triangulates : TriangulatesType := @TriangulatesValue

abbrev IsTriangulation : IsTriangulationType := @IsTriangulationValue

abbrev restrictFace : restrictFaceType := @restrictFaceValue

abbrev FaceCompatible : FaceCompatibleType := @FaceCompatibleValue

abbrev mesh : meshType := @meshValue

abbrev topCells : topCellsType := @topCellsValue

abbrev Labeling : LabelingType := @LabelingValue

abbrev PositiveLabels : PositiveLabelsType := @PositiveLabelsValue

abbrev cellLabels : cellLabelsType := @cellLabelsValue

abbrev FullyLabeled : FullyLabeledType := @FullyLabeledValue

abbrev fullyLabeledCells : fullyLabeledCellsType := @fullyLabeledCellsValue

theorem mem_delta : Specs.PC2D1.TOP01.mem_delta := by
  intro n t
  change t ∈ D10Topology.Ch17.simplexHull (D10Topology.Ch17.standardAffineSimplex n) ↔ _
  rw [D10Topology.Ch17.standardAffineSimplex_hull]
  exact D10Topology.Ch17.mem_standardSimplex n t

theorem empty_diameter : Specs.PC2D1.TOP01.empty_diameter := by
  intro n
  change Metric.diam (convexHull ℝ (↑(∅ : Cell n) : Set (Point n))) = 0
  simp

end PC2D1.TOP01
