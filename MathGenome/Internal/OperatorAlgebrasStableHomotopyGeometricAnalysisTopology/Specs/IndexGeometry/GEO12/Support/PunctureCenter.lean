import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureCutoff
open MeasureTheory Metric Set

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.YM
open _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202
def punctureCenter : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G),
    IntegrableOn d.energy (ball 0 p.R) →
    ∃ C ε a : ℝ, 0 < C ∧ 0 < ε ∧ 0 < a ∧
    ∀ z : V, ∀ s : ℝ, 0 < s → s < a →
      ball z s ⊆ ball 0 (min a p.R) \ {0} → (∫ w in ball z s, d.energy w) < ε →
      s^2 * d.magnitude (p.e z) ≤ C * Real.sqrt (∫ w in ball z s, d.energy w)
end Specs.IndexGeometry.GEO12
