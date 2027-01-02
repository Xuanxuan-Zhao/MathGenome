import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G2_15
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_13
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G2_14
import Mathlib.Topology.Metrizable.Uniformity

namespace PC2D1.TOP01

/-- Menger–Nöbeling for compact metrizable spaces (Theorem 2.15). -/
theorem mengerNobeling (X : Type*) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [CompactSpace X] (n : ℕ) (hd : DimValue.DimLE X n) :
    ∃ f : X → EuclideanSpace ℝ (Fin (2 * n + 1)), Topology.IsEmbedding f := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ => 0, (continuous_const.isClosedEmbedding
      (fun {x _} _ => isEmptyElim x)).isEmbedding⟩
  letI := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨hc, hs⟩ := smallFibers X n hd
  letI : CompleteSpace C(X, EuclideanSpace ℝ (Fin (2 * n + 1))) := hc
  letI : Nonempty C(X, EuclideanSpace ℝ (Fin (2 * n + 1))) := ⟨0⟩
  let e (k : ℕ) : ℝ := 1 / (k + 1 : ℝ)
  have he (k : ℕ) : 0 < e k := one_div_pos.mpr (by positivity)
  have hG := completeMetricBaire (G := fun k => Sep X n (e k) (he k))
    (fun k => (hs _ (he k)).1) (fun k => (hs _ (he k)).2)
  obtain ⟨g, hg⟩ := hG.nonempty
  refine ⟨g, (g.continuous.isClosedEmbedding ?_).isEmbedding⟩
  intro x y hxy
  by_contra hne
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.mpr hne)
  have hsep : g ∈ Sep X n (e k) (he k) := Set.mem_iInter.mp hg k
  exact hsep x y hk.le hxy

end PC2D1.TOP01
