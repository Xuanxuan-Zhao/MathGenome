import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripBlocks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripSaddle
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripDescent
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleStripCurve

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing

namespace Cancellation

/-- At any nonempty stage, the two branches of a remaining saddle give a
cancellation curve inside the open part of the block where edits are allowed. -/
theorem curve_existence : CurveExistence := by
  intro U B f d u v C A hU hf hd hu reg morse distinct D i base seed g stage nonempty
  obtain ⟨x, hx, saddle⟩ :=
    stage_saddle A hU hf hd hu reg morse distinct D i base seed g stage nonempty
  have branches := stage_descent A hU hf hd hu reg morse distinct D i base seed g stage
    nonempty x hx saddle
  obtain ⟨P, inside, hit⟩ := curve_of_branches (D.edits_open i hU hf hd)
    (stage.smooth.mono (D.edits_subset i)) branches
  exact ⟨P, inside, x, hx, hit⟩

end Cancellation

/-- Eliminate the critical points of the height on the closed core while
preserving properness and the prescribed germs along both sides. -/
theorem strip_cancel : strip_cancelSpec :=
  Cancellation.reduce_to_curves Cancellation.curve_existence

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.Original.StripSmoothing
