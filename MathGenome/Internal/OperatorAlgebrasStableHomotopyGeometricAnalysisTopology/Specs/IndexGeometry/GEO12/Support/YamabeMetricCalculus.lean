import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeRegular
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open MeasureTheory Set Bundle
open scoped ContDiff
namespace IndexGeometry.GEO12.YamabeMetricCalculus
open Sobolev
local instance (M : Manifold) : MeasurableSpace M := borel M
variable {M : Manifold} (g : RiemannianMetric M)
abbrev E (M : Manifold) := EuclideanSpace ℝ (Fin M.dim)
abbrev ψ (x : M) (y : E M) := (chart x).symm y.ofLp

-- The trivialization basis, also used in WeakEmbedding.
open scoped Classical in
def frame (a x : M) : Frame M x :=
  let e := trivializationAt (X M) (TangentSpace M.model) a
  let b := Pi.basisFun ℝ (Fin M.dim)
  if hx : x ∈ e.baseSet then b.map (e.linearEquivAt (R := ℝ) x hx).symm else b

def chartGram (x : M) (y : E M) := Geometry.gram g (ψ x y) (frame x (ψ x y))
def chartInverse (x : M) (y : E M) := (chartGram g x y)⁻¹
def chartDensity (x : M) (y : E M) := Real.sqrt (chartGram g x y).det
def partialAt (x : M) (f : M → ℝ) (y : E M) (i : Fin M.dim) :=
  fderiv ℝ (f ∘ ψ x) y (EuclideanSpace.single i 1)

def metricCoordinatesType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (d : PositiveDensity M), d.value = Geometry.volumeDensity g →
  ∀ (ν : DensityMeasure d) (x : M),
    FrameOn M (chart x).source (frame x) ∧
    (ν.μ.restrict (chart x).source).map (chart x) =
      (volume.restrict (chart x).target).withDensity
        (fun z => ENNReal.ofReal (chartDensity g x (WithLp.toLp 2 z))) ∧
    ∃ r l L : ℝ, 0 < r ∧ 0 < l ∧ 0 < L ∧
      let B := Metric.ball (WithLp.toLp 2 (chart x x)) r
      (∀ y ∈ B, y.ofLp ∈ (chart x).target) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun y => chartGram g x y i j) B) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun y => chartInverse g x y i j) B) ∧
      ContDiffOn ℝ ∞ (chartDensity g x) B ∧
      (∀ y ∈ B, l ≤ chartDensity g x y ∧ chartDensity g x y ≤ L) ∧
      (∀ y ∈ B, (chartInverse g x y).IsSymm ∧ ∀ v : E M,
        let q := v.ofLp ⬝ᵥ (chartInverse g x y).mulVec v.ofLp
        l * ‖v‖ ^ 2 ≤ q ∧ q ≤ L * ‖v‖ ^ 2) ∧
      ∀ f h : M → ℝ, ScalarOn M univ f → ScalarOn M univ h → ∀ y ∈ B,
        g.g (ψ x y) (Geometry.gradient g f (ψ x y)) (Geometry.gradient g h (ψ x y)) =
        ∑ i, ∑ j, chartInverse g x y i j * partialAt x f y i * partialAt x h y j

def gradientCalculusType : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M → 3 ≤ M.dim →
  ∀ (g : RiemannianMetric M) (f h : M → ℝ), ScalarOn M univ f → ScalarOn M univ h →
    ScalarOn M univ (fun x => g.g x (Geometry.gradient g f x) (Geometry.gradient g h x)) ∧
    (∀ x, Geometry.gradient g (f - h) x = Geometry.gradient g f x - Geometry.gradient g h x) ∧
    ∀ F : ℝ → ℝ, ContDiff ℝ ∞ F → ∀ x,
      Geometry.gradient g (F ∘ f) x = deriv F (f x) • Geometry.gradient g f x
end IndexGeometry.GEO12.YamabeMetricCalculus
