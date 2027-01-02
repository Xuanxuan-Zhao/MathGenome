import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSlice

noncomputable section
open MeasureTheory Filter P102.U4 P102.Sobolev
open scoped ENNReal NNReal Topology Manifold ContDiff Matrix Matrix.Norms.Operator
namespace IndexGeometry.GEO12.ASDSlice
open Gauge GaugeSpaces GaugeBundleAtlas
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def localCoefficient {M : Manifold} {r : ℕ} {G : StructureGroup r}
    {B : Principal M G} (A : ASD.Loc M r 1) (b : Patch B) (k : I) (x : X) :=
  part (A b.frame) (b.param x)
    (mfderiv 𝓘(ℝ,X) M.model b.param x (coordinateVector 4 k))

def parallelSmoothStatement : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : ASD.Loc M r 1), ASD.AntiSelfDual B g o dim A →
    ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (P : Presentation B q) (a : Forms P), Background P A a →
    ∀ u : Maps P, Parallel P a u → ∀ i : Fin P.n, ∃ f : X → Mat r,
      ContDiffOn ℝ ∞ f Ω ∧ f =ᵐ[μ] value (u i) ∧
      ∀ x ∈ Ω, ∀ k : I, fderiv ℝ f x (coordinateVector 4 k) +
        (localCoefficient A (P.patch i) k x * f x -
          f x * localCoefficient A (P.patch i) k x) = 0
end IndexGeometry.GEO12.ASDSlice
