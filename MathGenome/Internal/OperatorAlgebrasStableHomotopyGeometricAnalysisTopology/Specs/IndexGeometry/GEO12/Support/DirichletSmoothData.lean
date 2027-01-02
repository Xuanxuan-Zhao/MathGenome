import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DirichletKernels

open MeasureTheory Set
namespace IndexGeometry.GEO12.DirichletKernels
open RicciFlow Geometry
local instance smoothDataSpecMeasurableSpace (M : Manifold) : MeasurableSpace M := borel M

def smoothDataType : Prop :=
  Galerkin.WeakEvolutionPrinciple →
  ∀ {M : Manifold} (g : ℝ → RiemannianMetric M) (a b : ℝ), a < b →
    IsFlow g (Icc a b) → ∀ (V : ∀ t, Volume (g t)) (D : Set M) (q : M), Domain D q →
    ∀ f, Test D f → (∀ x ∈ D, 0 ≤ f x) → (∫ x in D, f x ∂(V b).measure.μ) = 1 →
    ∃ u, ZeroBoundary (Icc a b) D u ∧ EqOn (u b) f D ∧
      SmoothOnCylinder (Ico a b) D u ∧
      (∀ t ∈ Ico a b, ∀ x ∈ D, HasDerivWithinAt (fun r => u r x)
        (-laplacian (g t) (u t) x + scalar (g t) x * u t x) (Ico a b) t) ∧
      (∀ t ∈ Ico a b, ∀ x ∈ D, 0 ≤ u t x) ∧
      (∀ t ∈ Ico a b, Integrable (u t) ((V t).measure.μ.restrict D)) ∧
      (∀ t ∈ Ico a b, (∫ x in D, u t x ∂(V t).measure.μ) ≤ 1) ∧
      ∀ s ∈ Ico a b, ∀ φ, Test D φ → ∃ h, Adjoint g D s b φ h ∧
        (∫ x in D, φ x * u s x ∂(V s).measure.μ) =
        (∫ x in D, h b x * f x ∂(V b).measure.μ)

end IndexGeometry.GEO12.DirichletKernels
