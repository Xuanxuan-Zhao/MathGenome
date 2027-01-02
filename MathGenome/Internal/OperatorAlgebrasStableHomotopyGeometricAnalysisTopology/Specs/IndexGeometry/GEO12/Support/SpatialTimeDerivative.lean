import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.RicciFlow

open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry
namespace Specs.IndexGeometry.GEO12.SpatialTimeDerivative

def spatialSmooth : Prop := ∀ {M : Manifold} {U : Set M} {I : Set ℝ}
    {F : ℝ → M → ℝ} {X : TangentField M}, IsOpen U → Convex ℝ I →
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (I ×ˢ U) → VectorFieldOn M U X →
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => d (F p.1) p.2 (X p.2)) (I ×ˢ U)

def spatialRate : Prop := ∀ {M : Manifold} {U : Set M} {I : Set ℝ}
    {F : ℝ → M → ℝ} {X : TangentField M} {t : ℝ} {R : M → ℝ},
    IsOpen U → Convex ℝ I → t ∈ I →
    ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × M => F p.1 p.2) (I ×ˢ U) → VectorFieldOn M U X →
    (∀ y ∈ U, HasDerivWithinAt (fun s => F s y) (R y) I t) →
    (I.Nontrivial → ScalarOn M U R) ∧
    ∀ y ∈ U, HasDerivWithinAt (fun s => d (F s) y (X y)) (d R y (X y)) I t
