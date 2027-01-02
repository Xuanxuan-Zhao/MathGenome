import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace PC2D1.TOP01.Expected

/-- Menger–Nöbeling for compact metrizable spaces, including the empty space. -/
def mengerNobeling : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] (n : ℕ), DimValue.DimLE X n →
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * n + 1)), Topology.IsEmbedding f

end PC2D1.TOP01.Expected
