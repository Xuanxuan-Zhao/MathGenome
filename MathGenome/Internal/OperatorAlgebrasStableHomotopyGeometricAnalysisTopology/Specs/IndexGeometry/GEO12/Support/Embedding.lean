import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds

open scoped Manifold ContDiff
open IndexGeometry.GEO12

namespace Specs.IndexGeometry.GEO12

def existsEuclideanEmbedding : Prop :=
  ∀ (M : Manifold) [CompactSpace M],
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      Topology.IsClosedEmbedding e ∧
      ∀ x : M, Function.Injective (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x)

end Specs.IndexGeometry.GEO12
