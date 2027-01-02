import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.DimValue
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace PC2D1.TOP01.Expected

def finiteDim_iff_euclideanEmbedding : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [CompactSpace X],
    DimValue.Dim X < ⊤ ↔ ∃ (N : ℕ) (f : X → EuclideanSpace ℝ (Fin N)), Topology.IsEmbedding f

end PC2D1.TOP01.Expected
