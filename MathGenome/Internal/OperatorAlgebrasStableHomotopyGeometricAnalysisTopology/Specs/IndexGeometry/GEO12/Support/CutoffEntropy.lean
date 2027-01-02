import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DefectTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_A06

noncomputable section
open MeasureTheory Set Filter
open scoped Manifold ContDiff InnerProductSpace Topology
namespace IndexGeometry.GEO12.CutoffEntropy
open Geometry RicciFlow DefectTransport ChartEntropy Gaussian
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold}

def weight (g : RiemannianMetric M) (q : M) (φ : ℝ → ℝ) (L : ℝ) (x : M) :=
  φ (distReal g q x / L)

structure Slice (M : Manifold) where
  g : RiemannianMetric M
  V : Volume g
  u : M → ℝ
  q : M
  e : OpenPartialHomeomorph (Space M.dim) M
  G : Space M.dim → MetricOp M.dim
  b : ℝ
  H : ℝ
  η : ℝ

namespace Slice
variable (s : Slice M)
def mass (φ : ℝ → ℝ) (L : ℝ) :=
  ∫ x, weight s.g s.q φ L x * s.u x ∂s.V.measure.μ

def Data (φ : ℝ → ℝ) (B : ℝ) : Prop :=
  Normalized s.V s.u ∧ 0 < s.b ∧ s.b ≤ s.H ∧ s.H ≤ 1 ∧ 0 ≤ s.η ∧
  s.e.source = Metric.ball 0 1 ∧
  ContMDiffOn 𝓘(ℝ, Space M.dim) M.model ∞ s.e s.e.source ∧
  ContMDiffOn M.model 𝓘(ℝ, Space M.dim) ∞ s.e.symm s.e.target ∧
  distReal s.g (s.e 0) s.q ≤ 1/10 ∧
  ContDiffOn ℝ ∞ s.G (Metric.ball 0 1) ∧
  (∀ y ∈ Metric.ball (0 : Space M.dim) 1,
    (∀ v w, let D := mfderiv 𝓘(ℝ, Space M.dim) M.model s.e y
            ⟪s.G y v, w⟫_ℝ = s.g.g (s.e y) (D v) (D w)) ∧
    ‖s.G y - ContinuousLinearMap.id ℝ _‖ ≤ s.η ∧ ‖fderiv ℝ s.G y‖ ≤ s.η ∧
    -s.η ≤ scalar s.g (s.e y)) ∧
  ∀ L : ℝ, L = 1/10 ∨ L = 1/20 → Real.exp (-(B/L^2)*s.b) ≤ s.mass φ L

def pairing (φ : ℝ → ℝ) :=
  ∫ x, weight s.g s.q φ (1/10) x * defect s.g s.b (potential s.b s.u) x ∂s.V.measure.μ

def Conclusion (φ : ℝ → ℝ) (B C : ℝ) : Prop :=
  let L : ℝ := 1/10
  let h := weight s.g s.q φ L
  let m := s.mass φ L
  let K := Metric.closedBall (0 : Space M.dim) (3/4)
  let z := s.e.source.indicator fun y => Real.sqrt (h (s.e y) * s.u (s.e y) / m)
  let p := fderiv ℝ z
  let Wz := chartW K s.G (scalar s.g ∘ s.e) z (metricGrad s.G p) s.b
  let A := s.b * ∫ x in {x | 0 < h x}, gradSq s.g h x / h x * s.u x ∂s.V.measure.μ
  let E := ∫ x, h x * s.u x * Real.log (h x) ∂s.V.measure.μ
  tsupport h ⊆ s.e '' K ∧ 0 < m ∧ m ≤ 1 ∧ WeakH1 K z p ∧
  (∫ y in K, (Real.exp (logRoot (s.G y)) * z y)^2) = 1 ∧
  s.pairing φ = m * Wz - m * Real.log m - A + E ∧
  0 ≤ A ∧ A ≤ B/L^2*s.b ∧ -(4*B/L^2*s.H) ≤ E ∧ E ≤ 0 ∧
  -C*s.η ≤ Wz ∧ -C*s.η - 5*B/L^2*s.H ≤ s.pairing φ
end Slice

def estimateType : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M], Closed M →
  ∀ φ B, DistanceCutoff.Profile φ B →
  ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ s : Slice M, s.Data φ B → s.η ≤ ε → s.Conclusion φ B C

def limitType : Prop :=
  ∀ (M : Manifold) [ConnectedSpace M], Closed M →
  ∀ φ B, DistanceCutoff.Profile φ B →
  ∀ s : ℕ → Slice M, (∀ᶠ k in atTop, (s k).Data φ B) →
  Tendsto (fun k => (s k).η) atTop (𝓝 0) → Tendsto (fun k => (s k).H) atTop (𝓝 0) →
  ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, -δ ≤ (s k).pairing φ

end IndexGeometry.GEO12.CutoffEntropy
