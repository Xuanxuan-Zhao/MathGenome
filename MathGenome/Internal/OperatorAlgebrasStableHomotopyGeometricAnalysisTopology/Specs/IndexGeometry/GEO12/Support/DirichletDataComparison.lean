import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletDataEnergy

open MeasureTheory Set
namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow Geometry Galerkin
local instance (M : Manifold) : MeasurableSpace M := borel M

def forwardBarrierType : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 →
    ∀ B, GoodForm V a b A B → ∀ s ∈ Ico a b,
    ∀ w W, Trajectory A.J s b w (fun t => B t (w t)) W →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ p, SmoothOnCylinder (Icc s b) univ (M := M) p →
    (∀ t ∈ Icc s b, ∀ x ∈ frontier D, 0 ≤ p t x) →
    (∀ᵐ x ∂((V b).measure.μ.restrict D), σ * W s x ≤ p s x) →
    (∀ t ∈ Ioo s b, ∀ x ∈ D, laplacian (g t) (p t) x ≤
      derivWithin (fun r => p r x) (Icc s b) t) →
    ∀ t ∈ Icc s b, ∀ᵐ x ∂((V b).measure.μ.restrict D), σ * W t x ≤ p t x

def backwardBarrierType : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 →
    ∀ B, GoodForm V a b A B →
    ∀ z U, Trajectory A.J a b z (fun t => -(B t).flip (z t)) U →
    ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ p, SmoothOnCylinder (Icc a b) univ (M := M) p →
    (∀ t ∈ Icc a b, ∀ x ∈ frontier D, 0 ≤ p t x) →
    (∀ᵐ x ∂((V b).measure.μ.restrict D), σ * (U b x / weight (g b) (g b) x) ≤ p b x) →
    (∀ t ∈ Ioo a b, ∀ x ∈ D, laplacian (g t) (p t) x - scalar (g t) x * p t x ≤
      -derivWithin (fun r => p r x) (Icc a b) t) →
    ∀ t ∈ Icc a b, ∀ᵐ x ∂((V b).measure.μ.restrict D),
      σ * (U t x / weight (g t) (g b) x) ≤ p t x

end IndexGeometry.GEO12.DirichletKernels.SmoothData
