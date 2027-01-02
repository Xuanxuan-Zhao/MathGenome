import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_11

noncomputable section
open Filter
open scoped Topology ContDiff
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open P202.ExponentialData
namespace IndexGeometry.GEO12.Yamabe.NormalFamily
open Geometry
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)

abbrev Params (n : ℕ) := Euclidean n × (Fin n → Euclidean n)

def expPoint (j : ℕ) (z : Flat M.dim) : M :=
  fiberExponential s.normal.F (s.x j) ((s.frame j).symm z.ofLp)

def components (c : TangentIndex s.normal.S) (j : ℕ) : Fin M.dim → Euclidean M.dim :=
  fun i => ((P202.ConnectionData.tangentBundle s.normal.S).trivialization c
    ⟨s.x j,(s.frame j).symm (Pi.single i 1)⟩).2

def params (c : TangentIndex s.normal.S) (j : ℕ) : Params M.dim :=
  ((c.val (s.x j)).val, components s c j)

def limitParams {n : ℕ} {X : Type} [TopologicalSpace X] {S : SmoothManifold n .euclidean X}
    (c : TangentIndex S) (o : X) (W : Fin n → Euclidean n) : Params n :=
  ((c.val o).val, W)

def Represents (c : TangentIndex s.normal.S) (o : M) (W : Fin M.dim → Euclidean M.dim)
    (F : ℕ → Flat M.dim → ℝ) : Prop :=
  ∃ G : Params M.dim × Flat M.dim → ℝ, ContDiffAt ℝ 1 G (limitParams c o W, 0) ∧
    ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim), F p.1 p.2 = G (params s c p.1, p.2)

def expFamilyType : Prop :=
  ∀ {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
    (c : TangentIndex s.normal.S) (o : M) (W : Fin M.dim → Euclidean M.dim),
    o ∈ c.val.source → Tendsto s.x atTop (𝓝 o) → Tendsto (components s c) atTop (𝓝 W) →
    ∃ H : Params M.dim × Flat M.dim → Euclidean M.dim,
      ContDiffAt ℝ ∞ H (limitParams c o W, 0) ∧ H (limitParams c o W, 0) = (c.val o).val ∧
      (∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 (0 : Flat M.dim),
        expPoint s p.1 p.2 ∈ c.val.source ∧
        (c.val (expPoint s p.1 p.2)).val = H (params s c p.1, p.2)) ∧
      Function.Bijective (fderiv ℝ (fun z => H (limitParams c o W, z)) 0)

def scalarFamilyType : Prop :=
  ∀ {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
    (c : TangentIndex s.normal.S) (o : M) (W : Fin M.dim → Euclidean M.dim),
    o ∈ c.val.source → Tendsto s.x atTop (𝓝 o) → Tendsto (components s c) atTop (𝓝 W) →
    Represents s c o W (fun j z => scalar g₀ (expPoint s j z))
end IndexGeometry.GEO12.Yamabe.NormalFamily
