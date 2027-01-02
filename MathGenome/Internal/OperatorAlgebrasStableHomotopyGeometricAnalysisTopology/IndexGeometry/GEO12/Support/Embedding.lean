import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Manifolds
import Mathlib.Geometry.Manifold.WhitneyEmbedding

open scoped Manifold ContDiff

namespace IndexGeometry.GEO12.Support

/-- A compact smooth target admits a Euclidean embedding independently of any metric. -/
theorem existsEuclideanEmbedding (M : Manifold) [CompactSpace M] :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ e ∧
      Topology.IsClosedEmbedding e ∧
      ∀ x : M, Function.Injective (mfderiv M.model 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) e x) :=
  exists_embedding_euclidean_of_compact (I := M.model) (M := M.carrier)

end IndexGeometry.GEO12.Support
