import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ReducedLength

open scoped Manifold ContDiff
open MeasureTheory Set
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength

namespace Specs.IndexGeometry.GEO12.GrowthIndex

def segment : Prop :=
  ∀ (M : Manifold) (D : ℝ), Closed M → 0 ≤ D →
      ∃ A : ℝ, 0 < A ∧ ∀ (k : RiemannianMetric M) (a : ℝ), 0 < a →
      (∀ y : M, ∀ v : Tangent M y, |ricci k y v v| ≤ D / a^2 * k.g y v v) →
      ∀ p x : M, x ∈ connectedComponent p →
      let d := (distance k p x).toReal
      ∃ c : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c Geometry.unitInterval ∧
        c 0 = p ∧ c 1 = x ∧ (∀ r ∈ Geometry.unitInterval,
          speedSq k c Geometry.unitInterval r = d^2) ∧ (∫ r in Geometry.unitInterval, ricci k (c r) (velocity c Geometry.unitInterval r) (velocity c Geometry.unitInterval r)) ≤ A / a * d

end Specs.IndexGeometry.GEO12.GrowthIndex
