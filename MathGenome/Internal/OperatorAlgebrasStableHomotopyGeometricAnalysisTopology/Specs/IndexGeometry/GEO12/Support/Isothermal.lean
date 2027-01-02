import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MapEnergy

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Isothermal
open Geometry MapEnergy

abbrev Plane := Fin 2 → ℝ

def Coordinates (M : Manifold) (n : M.dim = 2) (g : RiemannianMetric M)
    (o : Option (Orientation M)) (p : M) (e : OpenPartialHomeomorph M Plane) : Prop :=
  p ∈ e.source ∧ e p = 0 ∧
  ContMDiffOn M.model 𝓘(ℝ, Plane) ∞ e e.source ∧
  ContMDiffOn 𝓘(ℝ, Plane) M.model ∞ e.symm e.target ∧
  ∃ r : M → ℝ, ScalarOn M e.source r ∧ ∀ x ∈ e.source,
    let A := mfderiv M.model 𝓘(ℝ, Plane) e x
    0 < r x ∧
    (∀ v w : Tangent M x, g.g x v w = r x * ∑ i, A v i * A w i) ∧
    ∀ O, o = some O →
      0 < O.sign x (basis x) *
        (Matrix.of fun i j : Fin 2 => A (basis x (Fin.cast n.symm j)) i).det

def localType : Prop :=
  ∀ (M : Manifold) (n : M.dim = 2) (g : RiemannianMetric M)
    (o : Option (Orientation M)) (p : M), p ∈ M.model.interior M →
    ∃ e, Coordinates M n g o p e

def ConformalOn {M : Manifold} (g G : RiemannianMetric M) (U : Set M) (r : M → ℝ) :=
  IsOpen U ∧ ScalarOn M U r ∧ ∀ x ∈ U, 0 < r x ∧
    ∀ v w, G.g x v w = r x * g.g x v w

def energyType : Prop :=
  ∀ {M N : Manifold}, M.dim = 2 → ∀ (g G : RiemannianMetric M)
    (U : Set M) (r : M → ℝ), ConformalOn g G U r →
    ∀ (h : RiemannianMetric N) (u : M → N) (P : ChartPartition M) (V : Set M),
      V ⊆ U → energyIntegral G h u P V = energyIntegral g h u P V

def tensionType : Prop :=
  ∀ {M N : Manifold}, M.dim = 2 → ∀ (g G : RiemannianMetric M)
    (U : Set M) (r : M → ℝ), ConformalOn g G U r →
    ∀ (h : RiemannianMetric N) (u : M → N) (x : M), x ∈ U →
      tension G h u x = (r x)⁻¹ • tension g h u x
end IndexGeometry.GEO12.Isothermal
