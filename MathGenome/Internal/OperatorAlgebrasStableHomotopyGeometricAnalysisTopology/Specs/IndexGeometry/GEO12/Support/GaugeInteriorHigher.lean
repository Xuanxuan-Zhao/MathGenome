import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeInteriorFirst
open scoped ContDiff Matrix.Norms.Elementwise
namespace Specs.IndexGeometry.GEO12.GaugeInteriorHigher
open _root_.IndexGeometry.GEO12.BoundaryHodge _root_.IndexGeometry.GEO12.GaugeCompact
open _root_.IndexGeometry.GEO12.GaugeInteriorFirst

def bound : Prop :=
  ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] (m : Metrics T)
    (r : ℕ) (t : ℕ → T) (A : ℕ → X → One r),
    (∀ n, ContDiffOn ℝ ∞ (A n) ball) →
    (∀ n l x, x ∈ (ball : Set X) → principal m (t n) (A n) l x = forcing m (t n) (A n) l x) →
    FirstControl A → BoundedJets ball A
end Specs.IndexGeometry.GEO12.GaugeInteriorHigher
