import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_16
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G1_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_1
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_7
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_15

namespace PC2D1.TOP01

/-- Corollary 2.16. Finite covering dimension characterizes compact metrizable
spaces that embed in a finite-dimensional Euclidean space. -/
theorem finiteDim_iff_euclideanEmbedding (X : Type*) [TopologicalSpace X]
    [TopologicalSpace.MetrizableSpace X] [CompactSpace X] :
    DimValue.Dim X < ⊤ ↔ ∃ (N : ℕ) (f : X → EuclideanSpace ℝ (Fin N)), Topology.IsEmbedding f := by
  rw [G2_1.dim_lt_top_iff X]
  constructor
  · rintro ⟨n, hn⟩
    cases isEmpty_or_nonempty X with
    | inl h =>
      refine ⟨0, fun _ => 0, (continuous_const.isClosedEmbedding ?_).isEmbedding⟩
      intro x
      exact isEmptyElim x
    | inr _ => exact ⟨2 * n + 1, mengerNobeling X n hn⟩
  · rintro ⟨N, f, hf⟩
    have hK := compactRange hf.continuous
    letI : CompactSpace (Set.range f) := isCompact_iff_compactSpace.mp hK
    exact ⟨N, (G2_1.dimLE_homeomorph hf.toHomeomorph N).mpr
      (G2_7.euclidean_upper_bound hK)⟩

end PC2D1.TOP01
