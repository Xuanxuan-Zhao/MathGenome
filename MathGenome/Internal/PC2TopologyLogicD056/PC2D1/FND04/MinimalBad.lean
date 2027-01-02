import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MinimalBad
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.BinaryTrees
import Mathlib.Data.Nat.Find

namespace PC2D1.FND04.MinimalBad
open BinaryTrees

theorem embeds_refl (t : Tree) : Embeds t t := by
  induction t with
  | leaf => exact leaf_embeds _
  | node a b ha hb => exact (node_embeds_node ..).mpr (.inr (.inr ⟨ha, hb⟩))

theorem dive_left {s a b : Tree} (h : Embeds s a) : Embeds s (.node a b) := by
  cases s with
  | leaf => exact leaf_embeds _
  | node _ _ => exact (node_embeds_node ..).mpr (.inl h)

theorem dive_right {s a b : Tree} (h : Embeds s b) : Embeds s (.node a b) := by
  cases s with
  | leaf => exact leaf_embeds _
  | node _ _ => exact (node_embeds_node ..).mpr (.inr (.inl h))

theorem embeds_trans (s t u : Tree) (hst : Embeds s t) (htu : Embeds t u) :
    Embeds s u := by
  induction u generalizing s t with
  | leaf =>
    cases t with
    | leaf => exact hst
    | node _ _ => exact (node_not_embeds_leaf _ _ htu).elim
  | node a b ha hb =>
    cases s with
    | leaf => exact leaf_embeds _
    | node x y =>
      cases t with
      | leaf => exact (node_not_embeds_leaf _ _ hst).elim
      | node c d =>
        rcases (node_embeds_node ..).mp htu with h | h | ⟨hc, hd⟩
        · exact dive_left (ha _ _ hst h)
        · exact dive_right (hb _ _ hst h)
        rcases (node_embeds_node ..).mp hst with h | h | ⟨hx, hy⟩
        · exact dive_left (ha _ _ h hc)
        · exact dive_right (hb _ _ h hd)
        exact (node_embeds_node ..).mpr (.inr (.inr ⟨ha _ _ hx hc, hb _ _ hy hd⟩))

theorem all_nodes (f : Nat → Tree) (h : Bad f) (i : Nat) :
    ∃ a b, f i = Tree.node a b := by
  cases hi : f i with
  | node a b => exact ⟨a,b,rfl⟩
  | leaf => exact (h ⟨i,i+1,Nat.lt_succ_self _, by rw [hi]; exact leaf_embeds _⟩).elim

private theorem minimize {α : Type} (P : α → Prop) (w : α → Nat) (h : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → w x ≤ w y := by
  classical
  have e : ∃ n, ∃ x, P x ∧ w x = n := by
    obtain ⟨x,hx⟩ := h
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,eq⟩ := Nat.find_spec e
  refine ⟨x,hx,fun y hy => ?_⟩
  rw [eq]
  exact Nat.find_min' e ⟨y,hy,rfl⟩

private abbrev Seq := {f : Nat → Tree // Bad f}

private def Agree (n : Nat) (a b : Seq) := ∀ i, i < n → a.val i = b.val i

private theorem improve (n : Nat) (a : Seq) :
    ∃ b : Seq, Agree n b a ∧ ∀ c : Seq, Agree n c a →
      treeSize (b.val n) ≤ treeSize (c.val n) ∧
      (treeSize (c.val n) = treeSize (b.val n) → treeCode (b.val n) ≤ treeCode (c.val n)) := by
  obtain ⟨u,hu,hs⟩ := minimize (fun b => Agree n b a)
    (fun b => treeSize (b.val n)) ⟨a,fun _ _ => rfl⟩
  obtain ⟨b,⟨hb,he⟩,hc⟩ := minimize
    (fun b => Agree n b a ∧ treeSize (b.val n) = treeSize (u.val n))
    (fun b => treeCode (b.val n)) ⟨u,hu,rfl⟩
  refine ⟨b,hb,fun c h => ⟨he.symm ▸ hs c h, fun eq => hc c ⟨h,eq.trans he⟩⟩⟩

private noncomputable def stage (a : Seq) : Nat → Seq
  | 0 => a
  | n+1 => Classical.choose (improve n (stage a n))

private theorem stable (a : Seq) (i n : Nat) (h : i < n) :
    (stage a n).val i = (stage a (i+1)).val i := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hi : i < n
    · exact ((Classical.choose_spec (improve n (stage a n))).1 i hi).trans (ih hi)
    · have : n = i := by omega
      subst n
      rfl

theorem exists_minimal (h : ∃ f, Bad f) : ∃ f, Minimal f ∧
    ∀ (n : Nat) (g : Nat → Tree), Bad g → (∀ i, i < n → g i = f i) →
      treeSize (g n) = treeSize (f n) → treeCode (f n) ≤ treeCode (g n) := by
  obtain ⟨x,hx⟩ := h
  let a : Seq := ⟨x,hx⟩
  let f := fun i => (stage a (i+1)).val i
  have hf : Bad f := by
    rintro ⟨i,j,hij,e⟩
    apply (stage a (j+1)).property
    refine ⟨i,j,hij,?_⟩
    rw [stable a i (j+1) (by omega)]
    exact e
  have best (n : Nat) (g : Nat → Tree) (hg : Bad g) (hp : ∀ i, i < n → g i = f i) :
      treeSize (f n) ≤ treeSize (g n) ∧
      (treeSize (g n) = treeSize (f n) → treeCode (f n) ≤ treeCode (g n)) := by
    exact (Classical.choose_spec (improve n (stage a n))).2 ⟨g,hg⟩
      (fun i hi => (hp i hi).trans (stable a i n hi).symm)
  exact ⟨f,⟨hf,fun n g hg hp => (best n g hg hp).1⟩,
    fun n g hg hp => (best n g hg hp).2⟩

theorem proper_properties {s t : Tree} (h : ProperSubtree s t) :
    Embeds s t ∧ treeSize s < treeSize t := by
  induction t with
  | leaf => exact False.elim h
  | node a b ha hb =>
    rw [treeSize]
    rcases h with rfl | rfl | h | h
    · exact ⟨dive_left (embeds_refl _), by omega⟩
    · exact ⟨dive_right (embeds_refl _), by omega⟩
    · obtain ⟨e,l⟩ := ha h
      exact ⟨dive_left e, by omega⟩
    · obtain ⟨e,l⟩ := hb h
      exact ⟨dive_right e, by omega⟩

/-- A minimum over all occurrences suffices. Drop the terms before its
witness, so every retained term belongs to a tree at or beyond the join. -/
theorem subtree_pair (f : Nat → Tree) (hf : Minimal f) (g : Nat → Tree)
    (hg : ∀ j, ∃ i, ProperSubtree (g j) (f i)) :
    ∃ j k, j < k ∧ Embeds (g j) (g k) := by
  by_contra bad
  obtain ⟨n,⟨r,hr⟩,hn⟩ := minimize (fun i => ∃ j, ProperSubtree (g j) (f i))
    (fun i => i) (by obtain ⟨i,hi⟩ := hg 0; exact ⟨i,0,hi⟩)
  let u := fun i => if i < n then f i else g (r + (i - n))
  have pre (i) (hi : i < n) : u i = f i := if_pos hi
  have post (i) (hi : ¬ i < n) : u i = g (r + (i - n)) := if_neg hi
  have hu : Bad u := by
    rintro ⟨i,j,hij,e⟩
    by_cases hj : j < n
    · rw [pre i (by omega), pre j hj] at e
      exact hf.1 ⟨i,j,hij,e⟩
    rw [post j hj] at e
    by_cases hi : i < n
    · rw [pre i hi] at e
      obtain ⟨k,hk⟩ := hg (r + (j - n))
      have hnk : n ≤ k := hn k ⟨_,hk⟩
      exact hf.1 ⟨i,k,by omega,embeds_trans _ _ _ e (proper_properties hk).1⟩
    rw [post i hi] at e
    exact bad ⟨r + (i - n),r + (j - n),by omega,e⟩
  have le := hf.2 n u hu pre
  rw [post n (by omega), Nat.sub_self, Nat.add_zero] at le
  exact Nat.not_lt_of_le le (proper_properties hr).2

end PC2D1.FND04.MinimalBad
