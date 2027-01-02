import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.RankMaps
import Mathlib.Data.List.Induction
import Mathlib.Order.WellFounded

namespace PC2D1.FND06.RankMaps
open PC2D1.FND05.SequenceTrees
noncomputable section
namespace Realization
abbrev Rooted := PC2D1.FND06.RankMaps.Rooted
abbrev Node := PC2D1.FND06.RankMaps.Node
abbrev Child := PC2D1.FND06.RankMaps.Child
abbrev Preserves := PC2D1.FND06.RankMaps.Preserves
abbrev Weak := PC2D1.FND06.RankMaps.Weak
abbrev Strict := PC2D1.FND06.RankMaps.Strict
abbrev nodeRank := PC2D1.FND06.RankMaps.nodeRank
abbrev rootRank := PC2D1.FND06.RankMaps.rootRank
end Realization

variable {S T : Rooted} {s u : Node}

theorem parent_mem (h : Child T u s) : s ∈ T.val.val := by
  obtain ⟨hu, i, rfl⟩ := h
  exact T.val.property ⟨[i], rfl⟩ hu

private theorem initial_step (x : Baire) (n : ℕ) :
    initial x (n+1) = initial x n ++ [x n] := by
  unfold initial
  rw [List.ofFn_succ_last]
  rfl

theorem wf_iff (T : Rooted) :
    WellFounded (Child T) ↔ ¬ (body T.val).Nonempty := by
  constructor
  · rintro hw ⟨x,hx⟩
    exact not_acc_iff_exists_descending_chain.mpr
      ⟨initial x, rfl, fun n => ⟨hx _, x n, initial_step x n⟩⟩ (hw.apply [])
  intro hn
  have hr : Acc (Child T) [] := by
    by_contra h
    obtain ⟨f,hf,he⟩ := not_acc_iff_exists_descending_chain.mp h
    choose x hx using fun n => (he n).2
    have eq : ∀ n, initial x n = f n := by
      intro n
      induction n with
      | zero => exact hf.symm
      | succ n ih => rw [initial_step, ih, hx n]
    apply hn
    refine ⟨x, fun n => ?_⟩
    rw [eq]
    exact parent_mem (he n)
  constructor
  intro a
  by_cases ha : a ∈ T.val.val
  · induction a using List.reverseRec with
    | nil => exact hr
    | append_singleton l i ih =>
      have e : Child T (l ++ [i]) l := ⟨ha,i,rfl⟩
      exact (ih (parent_mem e)).inv e
  exact .intro a fun _ e => (ha (parent_mem e)).elim

theorem nodeRank_acc (h : Acc (Child T) s) : nodeRank T s = h.rank := by
  simp [nodeRank, h]

theorem rank_eq (T : Rooted) (s : Node) (h : Acc (Child T) s) :
    nodeRank T s = ⨆ u : {u // Child T u s}, Order.succ (nodeRank T u.val) := by
  rw [nodeRank_acc h, h.rank_eq]
  exact iSup_congr fun u => congrArg Order.succ (nodeRank_acc (h.inv u.property)).symm

theorem rank_leaf (T : Rooted) (s : Node) (h : ∀ u, ¬ Child T u s) :
    nodeRank T s = 0 := by
  rw [rank_eq T s (.intro s fun u e => (h u e).elim)]
  exact le_antisymm (Ordinal.iSup_le fun u => (h _ u.property).elim) bot_le

theorem rank_lt (h : Acc (Child T) s) (e : Child T u s) :
    nodeRank T u < nodeRank T s := by
  rw [nodeRank_acc h, nodeRank_acc (h.inv e)]
  exact h.rank_lt_of_rel e

theorem exists_child (h : Acc (Child T) s) {o : Ordinal.{0}} (ho : o < nodeRank T s) :
    ∃ u, Child T u s ∧ o ≤ nodeRank T u := by
  rw [rank_eq T s h, Ordinal.lt_iSup_iff] at ho
  obtain ⟨u,hu⟩ := ho
  exact ⟨_,u.property,Order.lt_succ_iff.mp hu⟩

theorem into_branch (S T : Rooted) (hb : (body T.val).Nonempty) :
    Weak S T ∧ Strict S T := by
  obtain ⟨x,hx⟩ := hb
  have hp (k : ℕ) : Preserves S T (fun a => initial x (k + a.length)) := by
    refine ⟨fun _ _ => hx _, ?_⟩
    rintro _ a ⟨_,i,rfl⟩
    refine ⟨hx _, x (k + a.length), ?_⟩
    simp only [List.length_append, List.length_singleton, ← Nat.add_assoc, initial_step]
  exact ⟨⟨_,hp 0,rfl⟩, ⟨_,hp 1,hx _, x 0,initial_step x 0⟩⟩

theorem Preserves.bounds {f : Node → Node} (hf : Preserves S T f)
    (ht : WellFounded (Child T)) :
    WellFounded (Child S) ∧ rootRank S ≤ nodeRank T (f []) := by
  have hs : WellFounded (Child S) := by
    constructor
    intro a
    by_contra h
    obtain ⟨g,hg,he⟩ := not_acc_iff_exists_descending_chain.mp h
    exact not_acc_iff_exists_descending_chain.mpr
      ⟨fun n => f (g n), congrArg f hg, fun n => hf.2 _ _ (he n)⟩ (ht.apply (f a))
  refine ⟨hs, ?_⟩
  suffices ∀ a, nodeRank S a ≤ nodeRank T (f a) from this []
  intro a
  induction a using hs.induction with
  | h a ih =>
    rw [rank_eq S a (hs.apply a)]
    apply Ordinal.iSup_le
    intro b
    exact Order.succ_le_iff.mpr ((ih _ b.property).trans_lt
      (rank_lt (ht.apply _) (hf.2 _ _ b.property)))

/-- Select images recursively from the parent, with arbitrary values off S. -/
theorem map_of_le (hs : WellFounded (Child S)) (ht : WellFounded (Child T))
    (t : Node) (hm : t ∈ T.val.val) (hle : rootRank S ≤ nodeRank T t) :
    ∃ f, Preserves S T f ∧ f [] = t := by
  classical
  let good (a b : Node) := b ∈ T.val.val ∧ nodeRank S a ≤ nodeRank T b
  have step (a : Node) (i : ℕ) (b : Node) :
      ∃ c, a ++ [i] ∈ S.val.val → good a b →
        Child T c b ∧ good (a ++ [i]) c := by
    by_cases h : a ++ [i] ∈ S.val.val ∧ good a b
    · have e : Child S (a ++ [i]) a := ⟨h.1,i,rfl⟩
      obtain ⟨c,hc,hl⟩ := exists_child (ht.apply b)
        ((rank_lt (hs.apply a) e).trans_le h.2.2)
      exact ⟨c, fun _ _ => ⟨hc,hc.1,hl⟩⟩
    exact ⟨[], fun ha hb => (h ⟨ha,hb⟩).elim⟩
  choose nextNode hnext using step
  let f : Node → Node := fun a => List.reverseRec (motive := fun _ => Node) t nextNode a
  have base : f [] = t := List.reverseRec_nil _ _
  have recEq (a : Node) (i : ℕ) : f (a ++ [i]) = nextNode a i (f a) :=
    List.reverseRec_concat _ _ _ _
  have inv : ∀ a ∈ S.val.val, good a (f a) := by
    intro a
    induction a using List.reverseRec with
    | nil => rw [base]; exact fun _ => ⟨hm,hle⟩
    | append_singleton a i ih =>
      intro ha
      rw [recEq]
      exact (hnext a i _ ha (ih (parent_mem (T := S) ⟨ha,i,rfl⟩))).2
  refine ⟨f, ⟨fun a ha => (inv a ha).1, ?_⟩, base⟩
  rintro _ a ⟨ha,i,rfl⟩
  rw [recEq]
  exact (hnext a i _ ha (inv a (parent_mem (T := S) ⟨ha,i,rfl⟩))).1

theorem weak_iff (S T : Rooted) (hn : ¬ (body T.val).Nonempty) :
    Weak S T ↔ ¬ (body S.val).Nonempty ∧ rootRank S ≤ rootRank T := by
  have ht := (wf_iff T).mpr hn
  rw [← wf_iff S]
  constructor
  · rintro ⟨f,hf,h⟩
    have hb := hf.bounds ht
    rw [h] at hb
    exact hb
  · rintro ⟨hs,h⟩
    exact map_of_le hs ht [] T.property h

theorem strict_iff (S T : Rooted) (hn : ¬ (body T.val).Nonempty) :
    Strict S T ↔ ¬ (body S.val).Nonempty ∧ rootRank S < rootRank T := by
  have ht := (wf_iff T).mpr hn
  rw [← wf_iff S]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨hs,hl⟩ := hf.bounds ht
    exact ⟨hs,hl.trans_lt (rank_lt (ht.apply []) h)⟩
  · rintro ⟨hs,h⟩
    obtain ⟨t,e,hl⟩ := exists_child (ht.apply []) h
    obtain ⟨f,hf,hft⟩ := map_of_le hs ht t e.1 hl
    exact ⟨f,hf,hft.symm ▸ e⟩

end
end PC2D1.FND06.RankMaps
