import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.PunctureCutoff

open MeasureTheory Metric Filter
open scoped Topology
namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Gauge _root_.IndexGeometry.GEO12.YM
open _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202

def punctureTruncation : Prop :=
  ∀ {n : ℕ} {G : StructureGroup n} {p : Patch} (d : Puncture.Data p G),
    IntegrableOn d.energy (ball 0 p.R) → d.decay →
    ∃ a : ℝ, 0 < a ∧ ∀ R : ℝ, 0 < R → R < a →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∃ (B : Form p.M n 1) (H : Form p.M n 2),
      SmoothOnForm (p.domain R) B ∧
      (∀ x ∈ p.domain R, ∀ v, part B x v ∈ G.lie) ∧
      Curvature (p.domain R) B H ∧
      (∀ z : V, ‖z‖ ≤ r/2 → B (p.e z) = 0) ∧ d.exterior B R r ∧
      let E := fun z => p.density z * size p.g H G (p.e z) ^ 2
      IntegrableOn E (ball 0 R) ∧ (∀ z ∈ {z : V | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ r}, r^4 * E z ≤ δ) ∧
      (∀ z ∈ ball 0 R, z ∉ {z : V | r/2 ≤ ‖z‖ ∧ ‖z‖ ≤ r} → E z ≤ d.energy z)
end Specs.IndexGeometry.GEO12
