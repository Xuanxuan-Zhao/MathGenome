import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureLimit

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.YM
open _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202

def punctureOriginal : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G),
    d.decay → ∃ a : ℝ, 0 < a ∧ a ≤ p.R ∧
      ∀ R : ℝ, 0 < R → R < a → ∃ A F, Puncture.Limit.original d R A F
end Specs.IndexGeometry.GEO12
