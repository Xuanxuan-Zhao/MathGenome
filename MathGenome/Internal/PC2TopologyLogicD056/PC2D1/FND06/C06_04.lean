import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C06_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Restriction
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.GDelta.MetrizableSpace

namespace PC2D1.FND06.C06_04
open GameRules C06_01 Restriction
open PC2D1.FND05.SequenceTrees (Word body initial cylinder length_initial)
open PC2D1.FND05.SequenceTrees renaming Tree → Tr, Stream → Run
open scoped List
universe u
variable {M : Type u}
open private Win win_iff Good Q badWins local_loss build edge base reach later cone
  from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Restriction

private def Safe (G : Game M) (s : Word M) (T : Tr M) : Prop :=
  s ∈ T.val ∧ Pruned T ∧ T.val ⊆ G.tree.val ∧ ¬ Win T G.payoff s ∧
  ∀ t ∈ T.val, s <+: t → turn t ≠ .II → ∀ a : M, t ++ [a] ∈ G.tree.val → t ++ [a] ∈ T.val

private theorem refineSafe (G : Game M) (B : Set (Run M)) (ba : B ⊆ G.payoff)
    (gd : RelativeGDelta G.tree B) (s : Word M) (T : Tr M) (h : Safe G s T) :
    ∃ W : Tr M, Safe G s W ∧ W.val ⊆ T.val ∧ Disjoint (body W) B := by
  have sub : body T ⊆ body G.tree := fun _ hx i => h.2.2.1 (hx i)
  have rel : RelativeGDelta T (body T ∩ B) := by
    obtain ⟨U,eq,op⟩ := gd
    refine ⟨U,?_,?_⟩
    · rw [eq,← Set.inter_assoc,Set.inter_eq_self_of_subset_left sub]
    intro n x hx hu
    obtain ⟨k,hk⟩ := op n x (sub hx) hu
    exact ⟨k,fun _ a => hk ⟨sub a.1,a.2⟩⟩
  have good : Good T G.payoff (body T ∩ B) s := by
    by_contra bad
    exact h.2.2.2.1 (badWins h.2.1 h.1 bad (fun _ a => ba a.2) rel)
  obtain ⟨W,q,d,loss⟩ := good
  have wt : W.val ⊆ T.val := fun _ a => (q.2.1 a).1
  refine ⟨W,⟨q.1,q.2.2.1,wt.trans h.2.2.1,loss,?_⟩,wt,?_⟩
  · intro t ht st e a ha
    exact q.2.2.2 t ht st e a (h.2.2.2.2 t (wt ht) st e a ha)
  exact Set.disjoint_left.mpr fun _ hx hb =>
    Set.disjoint_left.mp d hx ⟨fun i => wt (hx i),hb⟩

private theorem safeMove (G : Game M) (s : Word M) (T : Tr M) (h : Safe G s T) :
    ∃ a : M, Safe G (s ++ [a]) T := by
  obtain ⟨a,ha,loss⟩ := (local_loss h.2.1 h.1 h.2.2.2.1).1
  exact ⟨a,ha,h.2.1,h.2.2.1,loss,fun t ht st =>
    h.2.2.2.2 t ht ((List.prefix_append _ _).trans st)⟩

theorem unionGDelta (G : Game M) (B : ℕ → Set (Run M))
    (eq : G.payoff = ⋃ n, B n) (gd : ∀ n, RelativeGDelta G.tree (B n)) :
    Determined G := by
  classical
  by_cases w : CanWin G []
  · obtain ⟨_,S,hS⟩ := w
    exact ⟨.I,S,hS⟩
  have init : Safe G [] G.tree :=
    ⟨G.root,G.pruned,Set.Subset.rfl,mt (win_iff G).mpr w,fun _ _ _ _ _ ha => ha⟩
  have ba (n) : B n ⊆ G.payoff := eq.symm ▸ Set.subset_iUnion B n
  let cut (s : Word M) (T : Tr M) :=
    if h : Safe G s T then (refineSafe G _ (ba s.length) (gd _) s T h).choose else T
  let step (z : Word M × Tr M) (a : M) := (z.1 ++ [a],cut z.1 z.2)
  let F (s : Word M) := s.foldl step ([],G.tree)
  have fst (s : Word M) : (F s).1 = s := by
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s a ih =>
      unfold F at *
      rw [List.foldl_append]
      exact congrArg (· ++ [a]) ih
  let V (s : Word M) := (F s).2
  let W (s : Word M) := cut s (V s)
  have recV (s : Word M) (a : M) : V (s ++ [a]) = W s := by
    have e : F (s ++ [a]) = step (F s) a := by simp [F]
    change (F _).2 = cut s (F s).2
    rw [e]
    simp only [step,fst]
  have spec (s : Word M) (h : Safe G s (V s)) :
      Safe G s (W s) ∧ (W s).val ⊆ (V s).val ∧ Disjoint (body (W s)) (B s.length) := by
    simp only [W,cut,dite_eq_left h]
    exact (refineSafe G _ (ba s.length) (gd _) s _ h).choose_spec
  obtain ⟨a₀,_⟩ := G.pruned [] G.root
  let pick (s : Word M) := if h : Safe G s (W s) then (safeMove G s _ h).choose else a₀
  have picked (s : Word M) (h : Safe G s (W s)) : Safe G (s ++ [pick s]) (W s) := by
    simp only [pick,dite_eq_left h]
    exact (safeMove G s _ h).choose_spec
  let E (s : Word M) (a : M) :=
    Safe G (s ++ [a]) (W s) ∧ (turn s = .II → a = pick s)
  let R := build G.tree [] E
  have inv (s) (hs : s ∈ R.val) : Safe G s (V s) := by
    refine reach (T := G.tree) (p := []) (E := E) (I := fun t => Safe G t (V t))
      init ?_ hs List.nil_prefix
    intro t _ _ a _ ha
    rw [recV]
    exact ha.1
  have chosen (s) (hs : s ∈ R.val) : s ++ [pick s] ∈ R.val := by
    have v := picked s (spec s (inv s hs)).1
    exact (edge (E := E) hs List.nil_prefix _).mpr ⟨v.2.2.1 v.1,v,fun _ => rfl⟩
  refine ⟨.II,R,(strategy_iff G .II R).mpr ⟨base G.root,fun _ h => h.1.1,
    fun s h => ⟨_,chosen s h⟩,?_,?_⟩,?_⟩
  · intro s hs ne a ha
    have v := (spec s (inv s hs)).1
    have mem := v.2.2.2.2 s v.1 (List.prefix_refl _) ne a ha
    have loss := (local_loss v.2.1 v.1 v.2.2.2.1).2 ne a mem
    refine (edge (E := E) hs List.nil_prefix a).mpr ⟨ha,⟨mem,v.2.1,v.2.2.1,loss,?_⟩,
      fun e => (ne e).elim⟩
    exact fun t ht st => v.2.2.2.2 t ht ((List.prefix_append _ _).trans st)
  · intro s hs e
    exact ⟨_,chosen s hs,fun b hb => ((edge (E := E) hs List.nil_prefix b).mp hb).2.2 e⟩
  intro x hx
  change x ∉ G.payoff
  rw [eq]
  intro h
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp h
  have dec (i : ℕ) : (V (initial x (i+1))).val ⊆ (V (initial x i)).val := by
    rw [snoc,recV]
    exact (spec _ (inv _ (hx i))).2.1
  have down (j : ℕ) (hj : n+1 ≤ j) :
      (V (initial x j)).val ⊆ (W (initial x n)).val := by
    induction j, hj using Nat.le_induction with
    | base => rw [snoc,recV]
    | succ j _ ih => exact (dec j).trans ih
  have mem : x ∈ body (W (initial x n)) :=
    later (k := n+1) fun j hj => down j hj (inv _ (hx j)).1
  have d := (spec _ (inv _ (hx n))).2.2
  rw [length_initial] at d
  exact Set.disjoint_left.mp d mem hn

variable [TopologicalSpace M] [DiscreteTopology M]

theorem unionIsGδ (G : Game M) (B : ℕ → Set (Run M)) (eq : G.payoff = ⋃ n, B n)
    (gd : ∀ n, IsGδ ((Subtype.val : body G.tree → Run M) ⁻¹' B n)) : Determined G := by
  refine unionGDelta G B eq fun n => relativeGDelta_of_isGδ ?_ (gd n)
  exact (show B n ⊆ G.payoff from eq.symm ▸ Set.subset_iUnion B n).trans G.legal

theorem unionClosed (G : Game M) (B : ℕ → Set (Run M)) (eq : G.payoff = ⋃ n, B n)
    (cl : ∀ n, IsClosed ((Subtype.val : body G.tree → Run M) ⁻¹' B n)) : Determined G := by
  let : MetricSpace (Run M) := PiNat.metricSpace (E := fun _ => M)
  exact unionIsGδ G B eq fun n => (cl n).isGδ

end PC2D1.FND06.C06_04
