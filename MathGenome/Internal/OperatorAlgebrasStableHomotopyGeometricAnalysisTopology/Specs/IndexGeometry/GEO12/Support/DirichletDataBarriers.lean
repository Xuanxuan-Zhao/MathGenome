import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletDataEnergy

open MeasureTheory Set
namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow Geometry Galerkin
local instance barrierSpecMeasure (M : Manifold) : MeasurableSpace M := borel M

def forwardBoundaryType : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 →
    ∀ B, GoodForm V a b A B → ∀ s ∈ Ico a b,
    ∀ w W, Trajectory A.J s b w (fun t => B t (w t)) W →
    ∀ φ : core D, W s = A.J (A.lift φ) →
    ∀ h, SmoothOnCylinder (Ioc s b) D h →
    (∀ t ∈ Ioc s b, ∀ᵐ x ∂((V b).measure.μ.restrict D), W t x = h t x) →
    ∃ H, ZeroBoundary (Icc s b) D H ∧ EqOn (H s) φ.val D ∧
      (∀ t ∈ Ioc s b, EqOn (H t) (h t) D) ∧ SmoothOnCylinder (Ioc s b) D H ∧
      ((∀ t ∈ Ioc s b, ∀ x ∈ D, HasDerivWithinAt (fun r => h r x)
        (laplacian (g t) (h t) x) (Ioc s b) t) →
       (∀ t ∈ Ioc s b, ∀ x ∈ D, HasDerivWithinAt (fun r => H r x)
        (laplacian (g t) (H t) x) (Ioc s b) t))

def backwardBoundaryType : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 →
    ∀ B, GoodForm V a b A B →
    ∀ z U, Trajectory A.J a b z (fun t => -(B t).flip (z t)) U →
    ∀ f : core D, U b = A.J (A.lift f) →
    ∀ u, SmoothOnCylinder (Ico a b) D u →
    (∀ t ∈ Ico a b, ∀ᵐ x ∂((V b).measure.μ.restrict D), U t x = weight (g t) (g b) x * u t x) →
    ∃ H, ZeroBoundary (Icc a b) D H ∧ EqOn (H b) f.val D ∧
      (∀ t ∈ Ico a b, EqOn (H t) (u t) D) ∧ SmoothOnCylinder (Ico a b) D H ∧
      ((∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
        (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t) →
       (∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => H r x)
        (-laplacian (g t) (H t) x + scalar (g t) x * H t x) (Ico a b) t))

end IndexGeometry.GEO12.DirichletKernels.SmoothData
