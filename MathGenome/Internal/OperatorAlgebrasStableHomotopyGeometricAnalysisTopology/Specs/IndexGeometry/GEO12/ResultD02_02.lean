import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CurvatureInequality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanValue

noncomputable section
open MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace
namespace IndexGeometry.GEO12.YM.CurvatureRegularityD0202
open Geometry Gauge
abbrev V := EuclideanSpace ℝ (Fin 4)
def zoom (y : V) (s : ℝ) (z : V) := y + s • z

/-- Coordinate representation on a four-ball. The density and densitized
inverse metric are specified by their actions on compactly supported functions
and pairs of differentials. We give these coordinate conventions also in the
translated and dilated coordinates of each interior ball. -/
structure Coordinates {M : Manifold} (g : RiemannianMetric M) (U : Set M)
    (c : V) (r : ℝ) (e : V → M) (ρ : V → ℝ) (a : V → V →L[ℝ] V) where
  chart : OpenPartialHomeomorph V M
  eq_chart : ⇑chart = e
  source : chart.source = ball c r
  target : chart.target = U
  interior : Disjoint U (M.model.boundary M)
  density : ContinuousOn ρ (ball c r)
  coeff : ContinuousOn a (ball c r)
  partition : ChartPartition M
  pull : ∀ y s, 0 < s → ball y s ⊆ ball c r →
    ∀ u : M → ℝ, ScalarOn M U u → ContDiffOn ℝ ∞ (u ∘ e ∘ zoom y s) (ball 0 1)
  push : ∀ y s, 0 < s → ball y s ⊆ ball c r →
    ∀ φ, Specs.IndexGeometry.GEO12.MeanValue.Test 0 (d := 4) φ →
    ∃ ψ : M → ℝ, ScalarOn M Set.univ ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ e '' ball y s ∧ EqOn (ψ ∘ e ∘ zoom y s) φ (ball 0 1)
  volume_coord : ∀ y s, 0 < s → ball y s ⊆ ball c r →
    ∀ h : M → ℝ, Continuous h → HasCompactSupport h → tsupport h ⊆ e '' ball y s →
      Gauge.integral g partition h =
        s^4 * ∫ z in ball (0 : V) 1, ρ (zoom y s z) * h (e (zoom y s z))
  cometric : ∀ y s, 0 < s → ball y s ⊆ ball c r →
    ∀ u v : M → ℝ, ScalarOn M U u → ScalarOn M U v → ∀ z ∈ ball (0 : V) 1,
    let w := zoom y s z
    ⟪a w (_root_.gradient (u ∘ e ∘ zoom y s) z),
      _root_.gradient (v ∘ e ∘ zoom y s) z⟫_ℝ =
      s^2 * ρ w * g.g (e w) (Geometry.gradient g u (e w)) (Geometry.gradient g v (e w))

end IndexGeometry.GEO12.YM.CurvatureRegularityD0202

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge
open _root_.IndexGeometry.GEO12.YM _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202

/-- Uniform in the scaled geometry bound B. In particular Euclidean coordinates
have density one, identity coefficient and zero metric curvature at every radius.
For an unscaled curvature bound B one may take r₀ = 1 within the coordinate range. -/
def smallEnergy : Prop :=
  ∀ {n : ℕ} (G : StructureGroup n) (B : ℝ), 1 ≤ B →
  ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
  ∀ {M : Manifold}, M.dim = 4 → ∀ (g : RiemannianMetric M) (U : Set M)
    (c : V) (r : ℝ), 0 < r → ∀ e ρ a, Coordinates g U c r e ρ a →
    (∀ x ∈ ball c r, B⁻¹ ≤ ρ x ∧ ρ x ≤ B ∧ ‖a x‖ ≤ B ∧
      (∀ ξ, B⁻¹ * ‖ξ‖ ^ 2 ≤ ⟪a x ξ, ξ⟫_ℝ) ∧ r^2 * rmNorm g (e x) ≤ B) →
    ∀ A : Form M n 1, SmoothOnForm U A →
    (∀ x ∈ U, ∀ v, part A x v ∈ G.lie) → YangMillsOn U g A →
    ∀ F : Form M n 2, Curvature U A F →
    let f := size g F G ∘ e
    let energy := fun x => ρ x * f x ^ 2
    IntegrableOn energy (ball c r) → (∫ x in ball c r, energy x) < ε →
    ∀ x ∈ ball c (r/2), r^2 * f x ≤ C * Real.sqrt (∫ z in ball c r, energy z)
end Specs.IndexGeometry.GEO12

namespace IndexGeometry.GEO12.YM.CurvatureRegularityD0202
open Geometry Gauge
open scoped _root_.Manifold ENNReal

def unitVec := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis

/-- A distance-normal chart. Only radial distance is prescribed. -/
structure Patch where
  M : Manifold
  dim : M.dim = 4
  g : RiemannianMetric M
  R : ℝ
  pos : 0 < R
  e : OpenPartialHomeomorph V M
  src : e.source = ball 0 R
  smooth : ContMDiffOn 𝓘(ℝ,V) M.model ∞ e e.source
  invSmooth : ContMDiffOn M.model 𝓘(ℝ,V) ∞ e.symm e.target
  inside : Disjoint e.target (M.model.boundary M)
  radial : ∀ z ∈ e.source, distance g (e 0) (e z) = ENNReal.ofReal ‖z‖
  covers : ∀ x, distance g (e 0) x < ENNReal.ofReal R → x ∈ e.target

namespace Patch
variable (p : Patch)
def push (z : V) : V →L[ℝ] Tangent p.M (p.e z) :=
  mfderiv 𝓘(ℝ,V) p.M.model p.e z
def metric (z u v : V) := p.g.g (p.e z) (p.push z u) (p.push z v)
def density (z : V) := Real.sqrt (Matrix.of fun i j =>
  p.metric z (unitVec i) (unitVec j)).det
def domain (r : ℝ) := {x | distance p.g (p.e 0) x < ENNReal.ofReal r}

/-- Riemannian energy in the single normal chart with the Gram volume element. -/
def estimate {n : ℕ} (G : StructureGroup n) (r ε C : ℝ) : Prop :=
  ∀ A : Form p.M n 1, SmoothOnForm (p.domain r) A →
  (∀ x ∈ p.domain r, ∀ v, part A x v ∈ G.lie) → YangMillsOn (p.domain r) p.g A →
  ∀ F : Form p.M n 2, Curvature (p.domain r) A F →
  let E := fun z => p.density z * size p.g F G (p.e z) ^ 2
  IntegrableOn E (ball 0 r) → (∫ z in ball 0 r, E z) < ε →
  BddAbove (size p.g F G '' p.domain (r/2)) ∧
  r^2 * sSup (size p.g F G '' p.domain (r/2)) ≤ C * Real.sqrt (∫ z in ball 0 r, E z)
end Patch

/-- Continuous data of the smooth normal family, indexed also by the centres.
The inverse tensor is specified on tangent vectors, independently of scalar functions. -/
structure Family (K : Type) [TopologicalSpace K] where
  p : K → Patch
  inv : K → V → V →L[ℝ] V
  dual : ∀ k z, z ∈ (p k).e.source → ∀ u v,
    (p k).metric z (inv k z u) v = ⟪u,v⟫_ℝ
  normal : ∀ k u v, (p k).metric 0 u v = ⟪u,v⟫_ℝ
  varying : IsOpen {q : K × V | q.2 ∈ (p q.1).e.source}
  tensor : ∀ u v, ContinuousOn (fun q : K × V => (p q.1).metric q.2 u v)
    {q | q.2 ∈ (p q.1).e.source}
  inverse : ContinuousOn (fun q : K × V => inv q.1 q.2)
    {q | q.2 ∈ (p q.1).e.source}
  curvature : ContinuousOn (fun q : K × V => rmNorm (p q.1).g ((p q.1).e q.2))
    {q | q.2 ∈ (p q.1).e.source}

end IndexGeometry.GEO12.YM.CurvatureRegularityD0202

namespace Specs.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Gauge
open _root_.IndexGeometry.GEO12.YM _root_.IndexGeometry.GEO12.YM.CurvatureRegularityD0202

def smallEnergyNormal : Prop :=
  ∀ {n : ℕ} (G : StructureGroup n) {K : Type} [TopologicalSpace K] [CompactSpace K]
    (f : Family K), ∃ r₀ ε C : ℝ, 0 < r₀ ∧ 0 < ε ∧ 0 < C ∧
    ∀ k, r₀ ≤ (f.p k).R ∧ ∀ r, 0 < r → r ≤ r₀ → (f.p k).estimate G r ε C

def smallEnergyFlat : Prop :=
  ∀ {n : ℕ} (G : StructureGroup n), ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ p : Patch, (∀ z ∈ p.e.source, ∀ u v, p.metric z u v = ⟪u,v⟫_ℝ) →
    p.estimate G p.R ε C
end Specs.IndexGeometry.GEO12
