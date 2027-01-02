import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeFlow

noncomputable section
namespace IndexGeometry.GEO12.Yamabe
open Geometry
variable {M : Manifold} (P : ChartPartition M) (I : Set ℝ)
  (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M) (u : ℝ → M → ℝ)

def factorODE : Prop :=
  ∀ t ∈ I, ∀ x : M, HasDerivWithinAt (fun s => u s x)
    (-c M.dim * (scalar (g t) x - r P (g t)) * u t x) I t

def powerPDE : Prop :=
  ∀ t ∈ I, ∀ x : M, HasDerivWithinAt (fun s => (u s x) ^ p M.dim)
    (p M.dim * c M.dim * (a M.dim * laplacian g₀ (u t) x -
      scalar g₀ x * u t x + r P (g t) * (u t x) ^ p M.dim)) I t

end IndexGeometry.GEO12.Yamabe

namespace Specs.IndexGeometry.GEO12.Yamabe
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe

def reduction : Prop :=
  ∀ (M : Manifold) (P : ChartPartition M) (I : Set ℝ)
    (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M),
    flow P I g₀ g → ∃ u, factor I g₀ g u ∧ factorODE P I g u ∧ powerPDE P I g₀ g u

def recovery : Prop :=
  ∀ (M : Manifold) (P : ChartPartition M) (I : Set ℝ)
    (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M) (u : ℝ → M → ℝ),
    Closed M → 3 ≤ M.dim → 0 ∈ I → I.OrdConnected → I ⊆ Set.Ici 0 →
    (∃ t ∈ I, 0 < t) → factor I g₀ g u →
    factorODE P I g u ∨ powerPDE P I g₀ g u → flow P I g₀ g

def conservation : Prop :=
  ∀ (M : Manifold) (P : ChartPartition M) (I : Set ℝ)
    (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M),
    flow P I g₀ g → ∀ t ∈ I, volume P (g t) = volume P g₀ ∧
      ∀ u, factor I g₀ g u → integral P g₀ (fun x => (u t x) ^ q M.dim) = volume P g₀

def evolution : Prop :=
  ∀ (M : Manifold) (P : ChartPartition M) (I : Set ℝ)
    (g₀ : RiemannianMetric M) (g : ℝ → RiemannianMetric M),
    flow P I g₀ g → ∀ t ∈ I,
    (∀ x, HasDerivWithinAt (fun s => scalar (g s) x)
      (((M.dim : ℝ) - 1) * laplacian (g t) (scalar (g t)) x +
       scalar (g t) x * (scalar (g t) x - r P (g t))) I t) ∧
    HasDerivWithinAt (fun s => r P (g s))
      (-((M.dim : ℝ) - 2) / (2 * volume P g₀) *
       integral P (g t) (fun x => (scalar (g t) x - r P (g t)) ^ 2)) I t
end Specs.IndexGeometry.GEO12.Yamabe
