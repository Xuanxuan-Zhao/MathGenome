import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.CantorInOpen
import Mathlib.Topology.MetricSpace.Perfect

namespace PC2D1.FND06.CantorInOpen
open PC2D1.FND05.SequenceTrees
universe u

variable {X : Type u} [TopologicalSpace X] [PolishSpace X]

theorem exists_embedding_inter {C U : Set X} (hC : Perfect C) (hU : IsOpen U)
    (hne : (U ∩ C).Nonempty) :
    ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ U ∩ C := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  obtain ⟨x, hxU, hxC⟩ := hne
  obtain ⟨V, hxV, hV, hVU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  obtain ⟨hp, hn⟩ := hC.closure_nhds_inter x hxC
    (mem_interior_iff_mem_nhds.mpr hxV) isOpen_interior
  obtain ⟨f, hf, hc, hi⟩ := hp.exists_nat_bool_injection hn
  refine ⟨f, (hc.isClosedEmbedding hi).isEmbedding, hf.trans ?_⟩
  exact (closure_minimal (Set.inter_subset_inter interior_subset Set.Subset.rfl)
    (hV.inter hC.closed)).trans (Set.inter_subset_inter hVU Set.Subset.rfl)

theorem exists_embedding [PerfectSpace X] {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ f : Cantor → X, Topology.IsEmbedding f ∧ Set.range f ⊆ U := by
  obtain ⟨f, he, hf⟩ := exists_embedding_inter (PerfectSpace.univ_perfect X) hU
    (by simpa using hne)
  exact ⟨f, he, hf.trans Set.inter_subset_left⟩

end PC2D1.FND06.CantorInOpen
