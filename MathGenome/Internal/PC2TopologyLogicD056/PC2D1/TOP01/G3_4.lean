import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.G3_4
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.PathMesh
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.PathLimit
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.TOP01.G3_3

namespace PC2D1.TOP01

theorem uniformlySmallPaths (X : Type*) [MetricSpace X] [CompactSpace X]
    [LocallyConnectedSpace X] :
    (∀ r : ℝ, 0 < r → ∃ η : ℝ, 0 < η ∧ ∀ a b : X, dist a b < η →
      ∃ p : Path a b, Metric.diam (Set.range p) < r) ∧
    (PreconnectedSpace X → ∀ a b : X, Nonempty (Path a b)) := by
  have small (r : ℝ) (hr : 0 < r) : ∃ η : ℝ, 0 < η ∧ ∀ a b : X, dist a b < η →
      ∃ p : Path a b, Metric.diam (Set.range p) < r := by
    obtain ⟨δ, hd, mesh⟩ := PathMesh.exists_mesh X r hr
    refine ⟨δ 0, (hd 0).1, ?_⟩
    intro a b hab
    obtain ⟨g, hg⟩ := mesh a b hab
    obtain ⟨_, p, _, _, _, _, _, bound⟩ := PathLimit.exists_path hr hg
    exact ⟨p, bound.trans_lt (half_lt_self hr)⟩
  refine ⟨small, ?_⟩
  intro hX a b
  obtain ⟨η, hη, join⟩ := small 1 zero_lt_one
  have hu : IsConnected (Set.univ : Set X) :=
    ⟨⟨a, Set.mem_univ a⟩, isPreconnected_univ⟩
  obtain ⟨l, ha, hb, hc⟩ := finiteChains hu hη ⟨a, Set.mem_univ a⟩ ⟨b, Set.mem_univ b⟩
  refine List.IsChain.induction (fun z : (Set.univ : Set X) => Nonempty (Path a z.val)) l hc
    ?_ ?_ ⟨b, Set.mem_univ b⟩ (List.mem_of_getLast? hb)
  · rintro x y hxy ⟨p⟩
    obtain ⟨q, _⟩ := join x.val y.val hxy
    exact ⟨p.trans q⟩
  · intro hn
    rw [List.head?_eq_head hn] at ha
    rw [Option.some.inj ha]
    exact ⟨Path.refl a⟩

end PC2D1.TOP01
