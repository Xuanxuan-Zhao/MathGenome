import MathGenome.Internal.PointSetTopology.D10Topology.Ch09.MetricComparison
import Mathlib.Analysis.Real.Pi.Bounds

/-! R057-D10-090, Chapter 10, embedding-distances. -/
open Filter D10Topology.Ch09 D10Topology.Ch09.MetricComparison
open scoped Topology

namespace NotesR057.D10.U090

abbrev I := Set.Icc (0 : ℝ) 1

noncomputable def graph (t : OpenUnitInterval) : I × I :=
  (⟨t.val, t.property.1.le, t.property.2.le⟩,
   ⟨(1 + Real.sin (1 / t.val)) / 2, by
     constructor
     · linarith [Real.neg_one_le_sin (1 / t.val)]
     · linarith [Real.sin_le_one (1 / t.val)]⟩)

noncomputable def sample (n : ℕ) : OpenUnitInterval :=
  ⟨1 / (Real.pi / 2 + (n : ℝ) * Real.pi), by
    constructor
    · positivity
    · apply (div_lt_one (by positivity)).mpr
      linarith [Real.pi_gt_three, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) Real.pi_pos.le]⟩

def preservationFailure : Prop :=
  CompactSpace (I × I) ∧ Topology.IsEmbedding graph ∧
  (∀ t, (graph t).1.val = t.val ∧
    (graph t).2.val = (1 + Real.sin (1 / t.val)) / 2) ∧
  (∀ n, 0 < (sample n).val ∧ (sample n).val < 1) ∧
  Tendsto (fun n => (sample n).val) atTop (𝓝 0) ∧
  CauchySeq sample ∧
  (∀ n, (Even n → (graph (sample n)).2.val = 1) ∧
    (Odd n → (graph (sample n)).2.val = 0)) ∧
  ¬ CauchySeq (graph ∘ sample)

def reflectionFailure : Prop :=
  CompactSpace I ∧
  (∀ x y, distance tangentMetric.toPseudoMetricSpace x y =
    |tangentMap x - tangentMap y|) ∧
  (∀ t, (cubeContraction t).val = t.val / 2) ∧
  (∀ n, (reciprocalSequence n).val = 1 / ((n : ℝ) + 2)) ∧
  @Topology.IsEmbedding OpenUnitInterval I
    (metricTopology tangentMetric.toPseudoMetricSpace) inferInstance cubeContraction ∧
  (¬ CauchySequence tangentMetric.toPseudoMetricSpace reciprocalSequence) ∧
  CauchySeq (cubeContraction ∘ reciprocalSequence)

end NotesR057.D10.U090
