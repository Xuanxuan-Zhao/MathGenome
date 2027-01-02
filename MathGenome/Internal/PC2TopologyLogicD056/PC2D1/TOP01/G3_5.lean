import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_5
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.CantorGaps
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.CantorOnto

universe u
namespace PC2D1.TOP01
open Set CantorGaps

theorem cantorSurjection (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] :
    (∃ f : {x : Icc (0 : ℝ) 1 // (x : ℝ) ∈ cantorSet} → X,
      UniformContinuous f ∧ Function.Surjective f) ∧
    cantorSet ⊆ Icc 0 1 ∧ IsClosed cantorSet ∧
    Icc 0 1 \ cantorSet = ⋃ i : Index, gap i ∧
    Pairwise (fun i j : Index => Disjoint (gap i) (gap j)) ∧
    (∀ i, lo i ∈ cantorSet ∧ hi i ∈ cantorSet) ∧
    (∀ i, hi i - lo i = width (i.1 + 1) ∧ lo i < hi i) ∧
    (∀ t : ℝ, 0 < t → {i : Index | t ≤ hi i - lo i}.Finite) := by
  refine ⟨?_, intersection.2.1, intersection.2.2, CantorGaps.complement,
    disjointGaps, endpoints, lengths, finiteLarge⟩
  obtain ⟨g, hg, honto⟩ := cantorOnto X
  let p : {x : Icc (0 : ℝ) 1 // (x : ℝ) ∈ cantorSet} → cantorSet :=
    fun x => ⟨x.val.val, x.property⟩
  have hp : Isometry p := fun _ _ => rfl
  have hs : Function.Surjective p :=
    fun x => ⟨⟨⟨x.val, intersection.2.1 x.property⟩, x.property⟩, rfl⟩
  exact ⟨g ∘ p, hg.comp hp.uniformContinuous, honto.comp hs⟩

end PC2D1.TOP01
