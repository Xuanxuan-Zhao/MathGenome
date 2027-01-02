import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.OrdinaryDensity
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.SupportDistribution IndexGeometry.GEO12.MetricVariation
namespace IndexGeometry.GEO12.OrdinaryChartCalculus
variable {M : Manifold}

def patch (p a : M) (b : ℝ) : Set (Domain 1 M.dim) :=
  (fun z => (z.1 0,z.2)) ⁻¹' LengthFirst.region p a b

def lift (a : M) (F : ℝ → M → ℝ) (z : Domain 1 M.dim) :=
  F (z.1 0) ((extChartAt M.model a).symm z.2)

def field (g : ℝ → RiemannianMetric M) (a : M) : MetricField 1 M.dim := fun z =>
  let x := (extChartAt M.model a).symm z.2
  Matrix.of fun i j => (g (z.1 0)).g x (coordField a i x) (coordField a j x)
end IndexGeometry.GEO12.OrdinaryChartCalculus

namespace Specs.IndexGeometry.GEO12.OrdinaryChartCalculus
open _root_.IndexGeometry.GEO12.OrdinaryChartCalculus

def regular : Prop :=
  ∀ (M : Manifold) (g : ℝ → RiemannianMetric M) (T C : ℝ),
  Closed M → 0 < T → IsFlow g (Ico 0 T) → TypeIBound g T C →
  ∀ (b : ℝ) (p : M), b ∈ Ioo 0 T → ∀ a, Regular (patch p a b) (field g a)

def pairing_eq : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a : M) (z : Domain 1 M.dim),
  Closed M → z.2 ∈ (extChartAt M.model a).target → ∀ F H : ℝ → M → ℝ,
  let t := z.1 0
  let x := (extChartAt M.model a).symm z.2
  MDifferentiableAt M.model 𝓘(ℝ, ℝ) (F t) x →
  MDifferentiableAt M.model 𝓘(ℝ, ℝ) (H t) x →
  pairing (field g a) (lift a F) (lift a H) z = d (H t) x (gradient (g t) (F t) x)

def pullback : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a : M) (z : Domain 1 M.dim),
  Closed M → z.2 ∈ (extChartAt M.model a).target → ∀ (f : M → ℝ) (U : Set M), IsOpen U →
  let x := (extChartAt M.model a).symm z.2
  let h := f ∘ (extChartAt M.model a).symm
  let B := hess (g (z.1 0)) f x
  x ∈ U → ScalarOn M U f →
  (∀ᶠ y in 𝓝 z.2, ContDiffAt ℝ ∞ h y) ∧
  (∀ i j, dx (fun y => dx h y j) z.2 i -
    ∑ k, gamma (field g a) z k i j * dx h z.2 k =
    B (coordField a i x) (coordField a j x)) ∧
  traceHess (field g a) h z = laplacian (g (z.1 0)) f x ∧
  ∀ u v, 2 * B u v = B (u + v) (u + v) - B u u - B v v
end Specs.IndexGeometry.GEO12.OrdinaryChartCalculus
