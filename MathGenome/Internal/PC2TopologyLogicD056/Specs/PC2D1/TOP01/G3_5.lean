import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.CantorGaps
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.CantorOnto

universe u
open Set PC2D1.TOP01.CantorGaps

/-- TOP-01 Lemma 3.5. The source in the unit interval is the restriction
of the same real middle-thirds set used for the deleted intervals. -/
def Specs.PC2D1.TOP01.cantorSurjection : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X],
    (∃ f : {x : Icc (0 : ℝ) 1 // (x : ℝ) ∈ cantorSet} → X,
      UniformContinuous f ∧ Function.Surjective f) ∧
    cantorSet ⊆ Icc 0 1 ∧ IsClosed cantorSet ∧
    Icc 0 1 \ cantorSet = ⋃ i : Index, gap i ∧
    Pairwise (fun i j : Index => Disjoint (gap i) (gap j)) ∧
    (∀ i, lo i ∈ cantorSet ∧ hi i ∈ cantorSet) ∧
    (∀ i, hi i - lo i = width (i.1 + 1) ∧ lo i < hi i) ∧
    (∀ t : ℝ, 0 < t → {i : Index | t ≤ hi i - lo i}.Finite)
