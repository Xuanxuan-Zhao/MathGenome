import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.TreeWqo
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MinimalBad
import Mathlib.Order.OrderIsoNat

namespace PC2D1.FND04.TreeWqo
open BinaryTrees MinimalBad

/-- Transitivity extends successive choices to all pairs. The alternative
of an infinite bad subsequence contradicts minimality via subtree_pair. -/
theorem subtree_subsequence (f : Nat → Tree) (hf : Minimal f) (g : Nat → Tree)
    (hg : ∀ j, ∃ i, ProperSubtree (g j) (f i)) :
    ∃ p : Nat → Nat, ∀ j k, j < k →
      p j < p k ∧ Embeds (g (p j)) (g (p k)) := by
  letI : IsTrans Tree Embeds := ⟨embeds_trans⟩
  obtain ⟨p, good | bad⟩ := exists_increasing_or_nonincreasing_subseq Embeds g
  · exact ⟨p, fun j k h => ⟨p.strictMono h, good j k h⟩⟩
  · obtain ⟨j, k, h, e⟩ := subtree_pair f hf (fun n => g (p n)) (fun n => hg (p n))
    exact (bad j k h e).elim

theorem subtree_successors (f : Nat → Tree) (hf : Minimal f) (g : Nat → Tree)
    (hg : ∀ j, ∃ i, ProperSubtree (g j) (f i)) :
    ∃ j, ∀ n : Nat, ∃ k, n < k ∧ j < k ∧ Embeds (g j) (g k) := by
  obtain ⟨p, hp⟩ := subtree_subsequence f hf g hg
  have mono : StrictMono p := fun {i j} h => (hp i j h).1
  exact ⟨p 0, fun n => ⟨p (n+1), Nat.lt_of_succ_le (mono.id_le _),
    hp 0 (n+1) (Nat.zero_lt_succ _)⟩⟩

theorem tree_wqo (t : Nat → Tree) : ∃ i j, i < j ∧ Embeds (t i) (t j) := by
  by_contra ht
  obtain ⟨f, hf, _⟩ := exists_minimal ⟨t, ht⟩
  obtain ⟨l, hl⟩ := Classical.axiomOfChoice (all_nodes f hf.1)
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice hl
  have left (n : Nat) : ∃ i, ProperSubtree (l n) (f i) := by
    refine ⟨n, ?_⟩
    rw [hr n, ProperSubtree]
    exact .inl rfl
  have right (n : Nat) : ∃ i, ProperSubtree (r n) (f i) := by
    refine ⟨n, ?_⟩
    rw [hr n, ProperSubtree]
    exact .inr (.inl rfl)
  obtain ⟨p, hp⟩ := subtree_subsequence f hf l left
  obtain ⟨i, j, hij, e⟩ := subtree_pair f hf (fun n => r (p n)) (fun n => right (p n))
  obtain ⟨lt, d⟩ := hp i j hij
  apply hf.1
  refine ⟨p i, p j, lt, ?_⟩
  rw [hr (p i), hr (p j), node_embeds_node]
  exact .inr (.inr ⟨d, e⟩)

end PC2D1.FND04.TreeWqo
