import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.NormalGraph
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Avoidance
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanVariation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanBounds

open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow Set
namespace Specs.IndexGeometry.GEO12.D0405

/-- Continuation in the normal parametrization with unchanged past. -/
def extension : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m},
    closedMCF (Ico 0 T) F → normalParametrization (Ico 0 T) F →
    (∀ t ∈ Ico 0 T, Topology.IsEmbedding (F t)) →
    MeanBounds.BoundedForm F (Ico 0 T) →
    ∃ b > T, ∃ G : ℝ → M → Ambient m, EqOn G F (Ico 0 T) ∧
      closedMCF (Icc 0 b) G ∧ normalParametrization (Icc 0 b) G ∧
      ∀ t ∈ Icc 0 b, Topology.IsEmbedding (G t)

/-- Geometric continuation allows arbitrary tangential velocities in the given flow.
The extension has the same initial parametrization and the same evolving images. -/
def geometricExtension : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m},
    closedMCF (Ico 0 T) F → (∀ t ∈ Ico 0 T, Topology.IsEmbedding (F t)) →
    MeanBounds.BoundedForm F (Ico 0 T) →
    ∃ b > T, ∃ G : ℝ → M → Ambient m, G 0 = F 0 ∧
      (∀ t ∈ Ico 0 T, range (G t) = range (F t)) ∧
      closedMCF (Icc 0 b) G ∧ normalParametrization (Icc 0 b) G ∧
      ∀ t ∈ Icc 0 b, Topology.IsEmbedding (G t)

def result : Prop :=
  NormalGraph.shortTime ∧ NormalGraph.uniqueness ∧ MeanVariation.densityLaw ∧
    Avoidance.disjoint ∧ extension ∧ geometricExtension

end Specs.IndexGeometry.GEO12.D0405
