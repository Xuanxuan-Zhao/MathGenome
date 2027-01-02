import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceParallel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASD.Moduli
open Geometry Gauge GaugeSpaces GaugeBundleAtlas ASDSlice Obstruction
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

def samplingBoundsStatement : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∀ (P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (Z : Presentation B q) (a : Forms Z), Background Z A a →
    ∃ C D : ℝ, ∀ b : Loc M r 1, (AdjointForm B b ∧ ∀ j x, x ∉ B.patch j → b j x = 0) →
      ∀ v : Forms Z, (∀ i k, value (v i k) =ᵐ[ASDSlice.μ] localCoefficient b (Z.patch i) k) →
        ‖v‖ ≤ C * wOne g A P (q : ℝ) G b ∧ wOne g A P (q : ℝ) G b ≤ D * ‖v‖
end IndexGeometry.GEO12.ASD.Moduli
