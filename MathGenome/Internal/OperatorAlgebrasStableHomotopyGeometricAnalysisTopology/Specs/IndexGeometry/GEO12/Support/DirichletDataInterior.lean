import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletDataEnergy

open MeasureTheory Set
namespace IndexGeometry.GEO12.DirichletKernels.SmoothData
open RicciFlow Geometry Galerkin
attribute [local instance] energySpecMeasurableSpace

def forwardInteriorType : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 →
    ∀ B, GoodForm V a b A B →
    ∀ s ∈ Ico a b, ∀ w W, Trajectory A.J s b w (fun t => B t (w t)) W →
    ∀ φ : core D, W s = A.J (A.lift φ) →
    ∃ h, SmoothOnCylinder (Ioc s b) D h ∧
      (∀ t ∈ Ioc s b, ∀ x ∈ D, HasDerivWithinAt (fun r => h r x)
        (laplacian (g t) (h t) x) (Ioc s b) t) ∧
      ∀ t ∈ Ioc s b, ⇑(W t) =ᵐ[(V b).measure.μ.restrict D] h t

def backwardInteriorType : Prop :=
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ A : EnergySpace (V b) D, Dirichlet.Expansion A.J 1 →
    ∀ B, GoodForm V a b A B →
    ∀ z U, Trajectory A.J a b z (fun t => -(B t).flip (z t)) U →
    ∀ f : core D, U b = A.J (A.lift f) →
    ∃ u, SmoothOnCylinder (Ico a b) D u ∧
      (∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
        (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t) ∧
      ∀ t ∈ Ico a b, ⇑(U t) =ᵐ[(V b).measure.μ.restrict D]
        fun x => weight (g t) (g b) x * u t x

end IndexGeometry.GEO12.DirichletKernels.SmoothData
