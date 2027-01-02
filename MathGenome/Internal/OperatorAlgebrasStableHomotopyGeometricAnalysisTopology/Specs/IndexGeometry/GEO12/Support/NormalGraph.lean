import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanFlow

open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow Set

namespace Specs.IndexGeometry.GEO12.NormalGraph

/-- D04.05. The initial parametrization is prescribed and the evolution
has no tangential velocity. -/
def shortTime : Prop :=
  ∀ {M : Manifold} {m : ℕ} (f : M → Ambient m), Closed M → hypersurface f →
    Topology.IsEmbedding f → ∀ a : ℝ, ∃ b : ℝ, a < b ∧ ∃ F : ℝ → M → Ambient m,
      F a = f ∧ closedMCF (Icc a b) F ∧ (∀ t ∈ Icc a b, Topology.IsEmbedding (F t)) ∧
      normalParametrization (Icc a b) F

/-- Geometric uniqueness allows distinct parameter spaces, arbitrary
tangential velocities and different time intervals. -/
def uniqueness : Prop :=
  ∀ {M N : Manifold} {m : ℕ} {I J : Set ℝ} {a : ℝ}
    (F : ℝ → M → Ambient m) (G : ℝ → N → Ambient m),
    IsLeast I a → IsLeast J a → closedMCF I F → closedMCF J G →
    (∀ t ∈ I, Topology.IsEmbedding (F t)) → (∀ t ∈ J, Topology.IsEmbedding (G t)) →
    range (F a) = range (G a) → ∀ t ∈ I ∩ J, range (F t) = range (G t)

end Specs.IndexGeometry.GEO12.NormalGraph
