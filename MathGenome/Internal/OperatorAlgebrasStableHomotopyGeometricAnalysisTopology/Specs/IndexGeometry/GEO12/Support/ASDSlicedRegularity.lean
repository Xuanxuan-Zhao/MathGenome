import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSliceParallel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDObstruction

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASD.Moduli
open Geometry Gauge Obstruction GaugeSpaces GaugeBundleAtlas ASDSlice
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

def Spec.slicedRegularity : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : Loc M r 1), AntiSelfDual B g o dim A →
    ∀ (_P : ChartPartition M) (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (Z : Presentation B q) (a : Forms Z), Background Z A a →
    ∀ (b : Loc M r 1) (_hb : AdjointForm B b ∧ ∀ j x, x ∉ B.patch j → b j x = 0)
      (v z : Forms Z),
      (∀ i k, value (v i k) =ᵐ[ASDSlice.μ] localCoefficient b (Z.patch i) k) →
      AntiSelfDual B g o dim (A + b) → Adjoint Z g a z 0 →
      ∀ u : Maps Z, Transports Z (a + v) (a + z) u →
      ∀ i k, ∃ f : GaugeSpaces.X → Mat r, ContDiffOn ℝ ∞ f Ω ∧ value (z i k) =ᵐ[ASDSlice.μ] f

end IndexGeometry.GEO12.ASD.Moduli
