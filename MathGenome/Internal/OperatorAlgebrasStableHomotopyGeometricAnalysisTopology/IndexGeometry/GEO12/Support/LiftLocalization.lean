import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftLocalization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftHorizontalExpansion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LiftVerticalExpansion

noncomputable section
namespace IndexGeometry.GEO12.LiftLocalization.Results

abbrev LocalExpansion := @LiftLocalization.LocalExpansion

/-- The two finite expansions realize the slice actions and their lifted symbols
on the same associated bundle. Each direction also admits rapid remainders. -/
theorem localizeLifts : LiftLocalization.Spec.localization := by
  intro charts slices diag sep rect partialActions d frames
  obtain ⟨⟨H, h, hAction, hSymbol, hExpansion⟩, hSmooth⟩ :=
    horizontalExpansion charts slices diag sep rect partialActions d frames
  obtain ⟨⟨W, w, vAction, vSymbol, vExpansion⟩, vSmooth⟩ :=
    verticalExpansion charts slices diag sep rect partialActions d frames
  exact ⟨⟨H, W, h, w, ⟨hAction, vAction⟩, ⟨hSymbol, vSymbol⟩, hExpansion, vExpansion⟩,
    hSmooth, vSmooth⟩

end IndexGeometry.GEO12.LiftLocalization.Results
