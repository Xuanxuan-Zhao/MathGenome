import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ASDSlice

noncomputable section
open MeasureTheory P102.U4 P102.Sobolev
open scoped ENNReal NNReal ContDiff Matrix Matrix.Norms.Operator
namespace Specs.IndexGeometry.GEO12.ASDSliceEstimateInterior
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge
  _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.GaugeBundleAtlas
  _root_.IndexGeometry.GEO12.ASDSlice
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

def estimate : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (g : RiemannianMetric M) (o : Orientation M)
    (dim : M.dim = 4) (A : ASD.Loc M r 1), ASD.AntiSelfDual B g o dim A →
    ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 2 < q → q < 4 →
    ∀ (P : Presentation B q) (a : Forms P), Background P A a →
    (∀ i j k, ContDiffOn ℝ ∞ (fun x => metric P g i x j k) (P.patch i).D) →
    (∀ i, ∀ x ∈ (P.patch i).D, (metric P g i x).PosDef) →
    ∀ i : Fin P.n, ∀ y ∈ (Ω : Set X),
      ∃ V : Set X, ∃ C : ℝ, IsOpen V ∧ y ∈ V ∧ V ⊆ (Ω : Set X) ∧ 0 ≤ C ∧
      ∀ u : Maps P, LogSection P u → Perp P g a (fun i => value (u i)) →
      ∀ b : Forms P, Connections P.pieces (a + b) →
      (∀ i k, ∀ᵐ x ∂μ, value (b i k) x = cov P a u i k x) →
      ∀ z : Data P, Target P g a z → Adjoint P g a b z → ∀ j k α,
        (eLpNorm (sobolevDerivative (u i j k) α) (q : ℝ≥0∞) (μ.restrict V)).toReal ≤
          C * (‖z‖ + ‖(fun i j k => sobolevUnderlying (u i j k) : Data P)‖)

end Specs.IndexGeometry.GEO12.ASDSliceEstimateInterior
