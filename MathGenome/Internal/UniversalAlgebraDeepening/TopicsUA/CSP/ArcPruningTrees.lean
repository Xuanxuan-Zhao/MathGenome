import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.ArcPruningTrees
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Set.Finite.List

/-! Finite incidence-tree witnesses for arc-consistent cap reduction. -/

namespace TopicsUA.CSP

universe u v w f

variable {V : Type v} {D : V → Type u}

abbrev arcClosure : ArcPruningTreesSpec.arcClosureType.{u, v} :=
  @ArcPruningTreesSpec.arcClosure

abbrev treeRootValues : ArcPruningTreesSpec.rootValuesType.{u, v, w} :=
  @ArcPruningTreesSpec.rootValues

private def Support (T : Table D) (U : ∀ x, Set (D x)) (i : T.scope) (a : D i.val) : Prop :=
  ∃ r ∈ T.rows, (∀ j, r j ∈ U j.val) ∧ r i = a

private theorem table_cap_support (T : Table D) (U : ∀ x, Set (D x))
    (i : T.scope) (a : U i.val) :
    (∃ r ∈ (T.capSpec U).rows, r i = a) ↔ Support T U i a.val := by
  constructor
  · rintro ⟨r, hr, he⟩
    exact ⟨fun j => (r j).val, hr, fun j => (r j).property, congrArg Subtype.val he⟩
  · rintro ⟨r, hr, hc, he⟩
    exact ⟨fun j => ⟨r j, hc j⟩, hr, Subtype.ext he⟩

private def cappedIndex {W : Type w} {E : W → Type u} (J : TableInstance E)
    (U : ∀ x, Set (E x)) : (J.capSpec U).Index ≃ J.Index :=
  finCongr (by simp [TableInstance.capSpec])

private theorem capped_table {W : Type w} {E : W → Type u} (J : TableInstance E)
    (U : ∀ x, Set (E x)) (k : (J.capSpec U).Index) :
    (J.capSpec U).table k = (J.table (cappedIndex J U k)).capSpec U := by
  exact List.getElem_map (Table.capSpec · U) (l := J.constraints) (i := k.val) (h := k.isLt)

private theorem arcConsistent_iff_support (I : TableInstance D) (U : ∀ x, Set (D x)) :
    I.ArcConsistentCapSpec U ↔
      ∀ (k : I.Index) (i : (I.table k).scope) (a : D i.val), a ∈ U i.val →
        Support (I.table k) U i a := by
  classical
  have htable (T : Table D) : (T.capSpec U).SubdirectSpec ↔
      ∀ (i : T.scope) (a : D i.val), a ∈ U i.val → Support T U i a := by
    change (T.capSpec U).Subdirect ↔ _
    rw [Table.subdirect_iff]
    change (∀ (i : T.scope) (a : U i.val), ∃ r ∈ (T.capSpec U).rows, r i = a) ↔ _
    simp only [table_cap_support, Subtype.forall]
  simp only [TableInstance.ArcConsistentCapSpec, TableInstance.ArcConsistentSpec, capped_table, htable]
  exact (cappedIndex I U).forall_congr_left

theorem arcClosure_greatest : ArcPruningTreesSpec.closureGreatest.{u, v} := by
  intro V D I U
  refine ⟨⟨?_, (arcConsistent_iff_support I _).mpr ?_⟩, ?_⟩
  · rintro x a ⟨L, hL, _, ha⟩
    exact hL x ha
  · rintro k i a ⟨L, hL, hc, ha⟩
    obtain ⟨r, hr, hcap, he⟩ := (arcConsistent_iff_support I L).mp hc k i a ha
    exact ⟨r, hr, fun j => ⟨L, hL, hc, hcap j⟩, he⟩
  · intro L hL x a ha
    exact ⟨L, hL.1, hL.2, ha⟩

/-- Test the queried coordinate against the initial cap and the remaining
coordinates against the previous level. The levels descend from the initial caps. -/
private def pruneStep (I : TableInstance D) (U L : ∀ x, Set (D x)) : ∀ x, Set (D x) :=
  fun x => {a | a ∈ U x ∧ ∀ (k : I.Index) (h : x ∈ (I.table k).scope),
    ∃ r ∈ (I.table k).rows, r ⟨x, h⟩ = a ∧
      ∀ j : (I.table k).scope, j.val ≠ x → r j ∈ L j.val}

private theorem pruneStep_mono (I : TableInstance D) (U : ∀ x, Set (D x)) :
    Monotone (pruneStep I U) := by
  rintro L M h x a ⟨ha, hs⟩
  refine ⟨ha, fun k hk => ?_⟩
  obtain ⟨r, hr, he, hc⟩ := hs k hk
  exact ⟨r, hr, he, fun j hj => h j.val (hc j hj)⟩

private def pruneLevel (I : TableInstance D) (U : ∀ x, Set (D x)) : ℕ → ∀ x, Set (D x)
  | 0 => U
  | n + 1 => pruneStep I U (pruneLevel I U n)

private theorem pruneLevel_antitone (I : TableInstance D) (U : ∀ x, Set (D x)) :
    Antitone (pruneLevel I U) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact fun _ _ h => h.1
  | succ n ih => exact pruneStep_mono I U ih

private theorem closure_le_pruneLevel (I : TableInstance D) (U : ∀ x, Set (D x)) (n : ℕ) :
    arcClosure I U ≤ pruneLevel I U n := by
  have h := arcClosure_greatest I U
  induction n with
  | zero => exact h.1.1
  | succ n ih =>
    intro x a ha
    refine ⟨h.1.1 x ha, fun k hk => ?_⟩
    obtain ⟨r, hr, hc, he⟩ := (arcConsistent_iff_support I _).mp h.1.2 k ⟨x, hk⟩ a ha
    exact ⟨r, hr, he, fun j _ => ih j.val (hc j)⟩

private theorem pruneLevel_eq_closure (I : TableInstance D) (U : ∀ x, Set (D x)) {n : ℕ}
    (h : pruneLevel I U (n + 1) = pruneLevel I U n) :
    pruneLevel I U n = arcClosure I U := by
  apply le_antisymm _ (closure_le_pruneLevel I U n)
  apply (arcClosure_greatest I U).2
  refine ⟨pruneLevel_antitone I U (Nat.zero_le n), (arcConsistent_iff_support I _).mpr ?_⟩
  intro k i a ha
  obtain ⟨_, hs⟩ : a ∈ pruneStep I U (pruneLevel I U n) i.val := by
    change a ∈ pruneLevel I U (n + 1) i.val
    rwa [h]
  obtain ⟨r, hr, he, hc⟩ := hs k i.property
  refine ⟨r, hr, fun j => ?_, he⟩
  by_cases hj : j.val = i.val
  · have e : j = i := Subtype.ext hj
    subst j
    rwa [he]
  · exact hc j hj

private theorem exists_stable_level [Finite V] [∀ x, Finite (D x)]
    (I : TableInstance D) (U : ∀ x, Set (D x)) :
    ∃ n, ∀ m ≥ n, pruneLevel I U m = arcClosure I U := by
  classical
  have hs : ∃ n, pruneLevel I U (n + 1) = pruneLevel I U n := by
    by_contra! hn
    exact not_injective_infinite_finite (pruneLevel I U)
      (strictAnti_nat_of_succ_lt (fun n => lt_of_le_of_ne (pruneLevel_antitone I U n.le_succ) (hn n))).injective
  obtain ⟨n, hn⟩ := hs
  refine ⟨n, fun m hm => le_antisymm ?_ (closure_le_pruneLevel I U m)⟩
  rw [← pruneLevel_eq_closure I U hn]
  exact pruneLevel_antitone I U hm


private structure RootRanks {Z : Type*} (G : SimpleGraph Z) (root : Z) where
  rank : Z → ℕ
  root_zero : rank root = 0
  adj_ne : ∀ {x y}, G.Adj x y → rank x ≠ rank y
  lower : ∀ x, x ≠ root → ∃! y, G.Adj x y ∧ rank y < rank x

private noncomputable def rootedRanks {Z : Type*} {G : SimpleGraph Z} (ht : G.IsTree)
    (root : Z) : RootRanks G root where
  rank x := G.dist root x
  root_zero := SimpleGraph.dist_self
  adj_ne := ht.dist_ne_of_adj root
  lower := by
    intro x hx
    have hex : ∃ y, G.Adj x y ∧ G.dist root y < G.dist root x := by
      obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist x root
      cases p with
      | nil => exact (hx rfl).elim
      | cons h q =>
        rename_i y
        refine ⟨y, h, ?_⟩
        have hle := SimpleGraph.dist_le q
        rw [(SimpleGraph.dist_comm (G := G) (u := y) (v := root))] at hle
        rw [SimpleGraph.Walk.length_cons, (SimpleGraph.dist_comm (G := G) (u := x) (v := root))] at hp
        omega
    obtain ⟨y, hy, hylt⟩ := hex
    refine ⟨y, ⟨hy, hylt⟩, fun z ⟨hz, hzlt⟩ => ?_⟩
    have shortest (w : Z) (hw : G.Adj x w) (hlt : G.dist root w < G.dist root x)
        (q : G.Walk w root) (hq : q.length = G.dist w root) :
        (SimpleGraph.Walk.cons hw q).IsPath := by
      apply SimpleGraph.Walk.isPath_of_length_eq_dist
      rw [SimpleGraph.Walk.length_cons, hq, (SimpleGraph.dist_comm (G := G) (u := w) (v := root)),
        (SimpleGraph.dist_comm (G := G) (u := x) (v := root))]
      rcases ht.dist_eq_dist_add_one_of_adj root hw with h | h <;> omega
    obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist y root
    obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist z root
    have he := (ht.existsUnique_path x root).unique (shortest z hz hzlt q hq) (shortest y hy hylt p hp)
    simpa using congrArg (fun (r : G.Walk x root) => r.getVert 1) he

open ExpandedCoverSpec (incidenceGraph)

section Solver

variable {W : Type w} {E : W → Type u} {J : TableInstance E} {root : W}

private structure TableOrientation (J : TableInstance E) (root : W) where
  attachment : ∀ k : J.Index, (J.table k).scope
  preceding : ∀ x : W, x ≠ root → J.Index
  incident : ∀ x h, x ∈ (J.table (preceding x h)).scope
  rank : W → ℕ
  drops : ∀ x h, rank (attachment (preceding x h)).val < rank x
  rest : ∀ (k : J.Index) (i : (J.table k).scope), i ≠ attachment k →
    ∃ h : i.val ≠ root, preceding i.val h = k

private noncomputable def orientTables (R : RootRanks (incidenceGraph J) (.inl root)) :
    TableOrientation J root := by
  classical
  let before (z : W ⊕ J.Index) (h : z ≠ .inl root) :=
    (R.lower z h).exists.choose
  have hb (z : W ⊕ J.Index) (h : z ≠ .inl root) :
      (incidenceGraph J).Adj z (before z h) ∧ R.rank (before z h) < R.rank z :=
    (R.lower z h).exists.choose_spec
  have huniq (z : W ⊕ J.Index) (h : z ≠ .inl root) (b : W ⊕ J.Index)
      (hadj : (incidenceGraph J).Adj z b) (hlt : R.rank b < R.rank z) :
      before z h = b :=
    (R.lower z h).unique (hb z h) ⟨hadj, hlt⟩
  have top (k : J.Index) : ∃ i : (J.table k).scope,
      before (.inr k) (by simp) = .inl i.val := by
    cases e : before (.inr k) (by simp) with
    | inl x =>
      have hx := (hb (.inr k) (by simp)).1
      rw [e] at hx
      exact ⟨⟨x, hx⟩, rfl⟩
    | inr l =>
      have hx := (hb (.inr k) (by simp)).1
      rw [e] at hx
      exact False.elim hx
  have pred (x : W) (h : x ≠ root) : ∃ k : J.Index, before (.inl x) (by simpa) = .inr k := by
    have hx := (hb (.inl x) (by simpa)).1
    cases e : before (.inl x) (by simpa) with
    | inl y => rw [e] at hx; exact False.elim hx
    | inr k => exact ⟨k, rfl⟩
  let t (k : J.Index) := (top k).choose
  have ht (k : J.Index) := (top k).choose_spec
  let p (x : W) (h : x ≠ root) := (pred x h).choose
  have hp (x : W) (h : x ≠ root) := (pred x h).choose_spec
  refine ⟨t, p, ?_, fun x => R.rank (.inl x), ?_, ?_⟩
  · intro x h
    have ha := (hb (.inl x) (by simpa)).1
    rw [hp x h] at ha
    exact ha
  · intro x h
    have h₁ := (hb (.inr (p x h)) (by simp)).2
    have h₂ := (hb (.inl x) (by simpa)).2
    rw [ht (p x h)] at h₁
    rw [hp x h] at h₂
    exact h₁.trans h₂
  · intro k i hi
    have hij : (incidenceGraph J).Adj (.inr k) (.inl i.val) := i.property
    have hlt : R.rank (.inr k) < R.rank (.inl i.val) := by
      rcases lt_or_gt_of_ne (R.adj_ne hij) with h | h
      · exact h
      · exact (hi (Subtype.ext (Sum.inl.inj ((huniq (.inr k) (by simp) _ hij h).symm.trans (ht k))))).elim
    have hn : i.val ≠ root := by
      intro he
      rw [he, R.root_zero] at hlt
      exact Nat.not_lt_zero _ hlt
    exact ⟨hn, Sum.inr.inj ((hp i.val hn).symm.trans (huniq (.inl i.val) (by simpa) _ hij.symm hlt))⟩

/-- Choose a row at each table from the value of its attachment variable.
Every other variable of that table receives the corresponding entry of the row. -/
private theorem solveOriented (O : TableOrientation J root)
    (hs : ∀ (k : J.Index) (a : E (O.attachment k).val),
      ∃ r ∈ (J.table k).rows, r (O.attachment k) = a) (a₀ : E root) :
    ∃ a ∈ J.solutionsSpec, a root = a₀ := by
  classical
  let row (k : J.Index) (c : E (O.attachment k).val) := (hs k c).choose
  have hrow (k : J.Index) (c : E (O.attachment k).val) := (hs k c).choose_spec
  let wf := (measure O.rank).wf
  let step (x : W) (below : ∀ y, O.rank y < O.rank x → E y) : E x :=
    if hx : x = root then hx.symm ▸ a₀ else
      let k := O.preceding x hx
      row k (below _ (O.drops x hx)) ⟨x, O.incident x hx⟩
  let a : ∀ x, E x := wf.fix step
  have aeq (x : W) : a x = step x (fun y _ => a y) := WellFounded.fix_eq wf step x
  refine ⟨a, ?_, by rw [aeq]; simp [step]⟩
  intro k
  let r := row k (a (O.attachment k).val)
  change (fun i : (J.table k).scope => a i.val) ∈ (J.table k).rows
  suffices (fun i : (J.table k).scope => a i.val) = r by rw [this]; exact (hrow k _).1
  funext i
  by_cases hi : i = O.attachment k
  · exact hi.symm ▸ (hrow k _).2.symm
  · obtain ⟨hx, hk⟩ := O.rest k i hi
    rw [aeq i.val]
    dsimp only [step]
    simp only [dite_eq_right hx]
    have eqRow (j : J.Index) (hj : i.val ∈ (J.table j).scope) (hjk : j = k) :
        row j (a (O.attachment j).val) ⟨i.val, hj⟩ = r i := by
      subst j
      rfl
    exact eqRow _ _ hk

theorem tree_capSubdirectSolutions : ArcPruningTreesSpec.treeExtension.{u, w} := by
  intro W E _ J U ht ha root a
  let e := cappedIndex J U
  let iso : incidenceGraph (J.capSpec U) ≃g incidenceGraph J :=
    { toEquiv := Equiv.sumCongr (Equiv.refl W) e
      map_rel_iff' := by
        rintro (x | k) (y | l)
        · rfl
        · change x ∈ (J.table (e l)).scope ↔ x ∈ ((J.capSpec U).table l).scope
          rw [capped_table]; rfl
        · change y ∈ (J.table (e k)).scope ↔ y ∈ ((J.capSpec U).table k).scope
          rw [capped_table]; rfl
        · rfl }
  let O := orientTables (rootedRanks (iso.isTree_iff.mpr ht) (.inl root))
  exact solveOriented O (fun k c => ((Table.subdirect_iff _).mp (ha k)) (O.attachment k) c) a

theorem treeCover_capSubdirectSolutions : ArcPruningTreesSpec.inheritedTreeExtension.{u, v, w} := by
  intro V W D _ I parent J U hc ha
  apply tree_capSubdirectSolutions J _ hc.2
  apply (arcConsistent_iff_support J _).mpr
  intro k i a ha'
  obtain ⟨l, h, _, hrows⟩ := hc.1 k
  obtain ⟨r, hr, hcap, he⟩ :=
    (arcConsistent_iff_support I U).mp ha l ⟨parent i.val, h i⟩ a ha'
  exact ⟨ExpandedCoverSpec.copyRow parent h r, (hrows r).mp hr,
    fun j => hcap ⟨parent j.val, h j⟩, he⟩

end Solver


/-- Every edge is counted once, at its higher-ranked endpoint. -/
private theorem RootRanks.isTree {Z : Type*} [Finite Z] {G : SimpleGraph Z} {root : Z}
    (R : RootRanks G root) : G.IsTree := by
  classical
  let instZ := Fintype.ofFinite Z
  let instEdges := Fintype.ofFinite G.edgeSet
  let lower (x : Z) (hx : x ≠ root) := (R.lower x hx).exists.choose
  have hlow (x : Z) (hx : x ≠ root) :
      G.Adj x (lower x hx) ∧ R.rank (lower x hx) < R.rank x :=
    (R.lower x hx).exists.choose_spec
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  constructor
  · have reachable (x : Z) : G.Reachable x root := by
      induction x using (measure R.rank).wf.induction with
      | h x ih =>
        by_cases hx : x = root
        · subst x; exact SimpleGraph.Reachable.rfl
        · exact (hlow x hx).1.reachable.trans (ih _ (hlow x hx).2)
    have : Nonempty Z := ⟨root⟩
    exact ⟨fun x y => (reachable x).trans (reachable y).symm⟩
  · let S : Finset Z := Finset.univ.erase root
    have hsize : S.card + 1 = Fintype.card Z := by
      simpa [S] using Finset.card_erase_add_one (Finset.mem_univ root)
    have hne (x : Z) (hx : x ∈ S) : x ≠ root := (Finset.mem_erase.mp hx).1
    have hcard : S.card = G.edgeFinset.card := by
      apply Finset.card_bij (fun x hx => s(x, lower x (hne x hx)))
      · intro x hx
        exact SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeSet.mpr (hlow x (hne x hx)).1)
      · intro x hx y hy he
        rcases Sym2.eq_iff.mp he with h | ⟨h₁, h₂⟩
        · exact h.1
        · have h₃ := (hlow x (hne x hx)).2
          have h₄ := (hlow y (hne y hy)).2
          rw [h₂] at h₃
          rw [← h₁] at h₄
          exact (lt_asymm h₃ h₄).elim
      · rw [Sym2.forall]
        intro x y hadj
        have ha : G.Adj x y := G.mem_edgeSet.mp (SimpleGraph.mem_edgeFinset.mp hadj)
        have edge (a b : Z) (hab : G.Adj a b) (hlt : R.rank b < R.rank a) :
            ∃ (c : Z) (hc : c ∈ S), s(c, lower c (hne c hc)) = s(a, b) := by
          have hn : a ≠ root := by
            rintro rfl
            rw [R.root_zero] at hlt
            exact Nat.not_lt_zero _ hlt
          have heq := (R.lower a hn).unique (hlow a hn) ⟨hab, hlt⟩
          exact ⟨a, Finset.mem_erase.mpr ⟨hn, Finset.mem_univ _⟩,
            congrArg (fun d => s(a, d)) heq⟩
        rcases lt_or_gt_of_ne (R.adj_ne ha) with h | h
        · simpa only [Sym2.eq_swap] using edge y x ha.symm h
        · exact edge x y ha h
    rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
      Nat.card_eq_fintype_card, ← hcard]
    exact hsize

private noncomputable def indexedInstance {W : Type w} {E : W → Type u} {K : Type*}
    [Fintype K] (T : K → Table E) : TableInstance E :=
  ⟨List.ofFn (T ∘ (Fintype.equivFin K).symm)⟩

private noncomputable def occurrenceEquiv {W : Type w} {E : W → Type u} {K : Type*} [Fintype K]
    (T : K → Table E) : (indexedInstance T).Index ≃ K :=
  (finCongr (List.length_ofFn)).trans (Fintype.equivFin K).symm

private theorem indexed_table {W : Type w} {E : W → Type u} {K : Type*} [Fintype K]
    (T : K → Table E) (k : (indexedInstance T).Index) :
    (indexedInstance T).table k = T (occurrenceEquiv T k) :=
  List.get_ofFn _ _

section WalkCopies

variable (I : TableInstance D) (y : V) (n : ℕ)

/-- Paths record the chosen occurrence and next variable at each step,
with the most recent step first. A new table shares the current path and
uses distinct extensions of that path at the other coordinates. -/
private abbrev CopyStep := I.Index × V

private def copyName : List (CopyStep I) → V
  | [] => y
  | (_, x) :: _ => x

private def ValidCopyPath : List (CopyStep I) → Prop
  | [] => True
  | (k, x) :: p => ValidCopyPath p ∧
    copyName I y p ∈ (I.table k).scope ∧ x ∈ (I.table k).scope ∧ x ≠ copyName I y p

private abbrev CopyVariable :=
  {p : List (CopyStep I) // ValidCopyPath I y p ∧ p.length ≤ n}

private instance [Finite V] : Finite (CopyVariable I y n) :=
  ((List.finite_length_le (CopyStep I) n).subset (fun _ (h : _ ∧ _) => h.2)).to_subtype

private def copyRoot : CopyVariable I y n := ⟨[], trivial, Nat.zero_le _⟩

private def copyParent (x : CopyVariable I y n) : V := copyName I y x.val

private abbrev CopyOccurrence :=
  {z : CopyVariable I y n × I.Index //
    z.1.val.length < n ∧ copyParent I y n z.1 ∈ (I.table z.2).scope}

variable {I y n}

private def attach (x : CopyVariable I y n) (k : I.Index) (hn : x.val.length < n)
    (hx : copyParent I y n x ∈ (I.table k).scope) (i : (I.table k).scope)
    (hi : i.val ≠ copyParent I y n x) : CopyVariable I y n :=
  ⟨(k, i.val) :: x.val, ⟨x.property.1, hx, i.property, hi⟩, Nat.succ_le_of_lt hn⟩

private noncomputable def attachedVariable (c : CopyOccurrence I y n)
    (i : (I.table c.val.2).scope) : CopyVariable I y n := by
  classical
  exact if h : i.val = copyParent I y n c.val.1 then c.val.1 else
    attach c.val.1 c.val.2 c.property.1 c.property.2 i h

private theorem attachedVariable_parent (c : CopyOccurrence I y n) (i : (I.table c.val.2).scope) :
    copyParent I y n (attachedVariable c i) = i.val := by
  classical
  by_cases h : i.val = copyParent I y n c.val.1
  · simp [attachedVariable, h]
  · rw [attachedVariable, dite_eq_right h]
    rfl

private noncomputable def copiedScope (c : CopyOccurrence I y n) : Finset (CopyVariable I y n) :=
  Finset.univ.map ⟨attachedVariable c, fun i j h =>
    Subtype.ext ((attachedVariable_parent c i).symm.trans
      ((congrArg (copyParent I y n) h).trans (attachedVariable_parent c j)))⟩

private theorem mem_copiedScope (c : CopyOccurrence I y n) (x : CopyVariable I y n) :
    x ∈ copiedScope c ↔ ∃ i, attachedVariable c i = x := by
  change x ∈ Finset.univ.map _ ↔ _
  rw [Finset.mem_map]
  exact ⟨fun ⟨i, _, h⟩ => ⟨i, h⟩, fun ⟨i, h⟩ => ⟨i, Finset.mem_univ _, h⟩⟩

private theorem copied_scope_parent_mem (c : CopyOccurrence I y n) (i : copiedScope c) :
    copyParent I y n i.val ∈ (I.table c.val.2).scope := by
  obtain ⟨j, hj⟩ := (mem_copiedScope c i.val).mp i.property
  rw [← hj, attachedVariable_parent]
  exact j.property

private theorem copied_scope_bijective (c : CopyOccurrence I y n) :
    Function.Bijective (fun i : copiedScope c =>
      (⟨copyParent I y n i.val, copied_scope_parent_mem c i⟩ : (I.table c.val.2).scope)) := by
  constructor
  · intro i j h
    obtain ⟨p, hp⟩ := (mem_copiedScope c i.val).mp i.property
    obtain ⟨q, hq⟩ := (mem_copiedScope c j.val).mp j.property
    have he : copyParent I y n i.val = copyParent I y n j.val := congrArg Subtype.val h
    rw [← hp, ← hq, attachedVariable_parent, attachedVariable_parent] at he
    exact Subtype.ext (hp.symm.trans ((congrArg (attachedVariable c) (Subtype.ext he)).trans hq))
  · intro j
    refine ⟨⟨attachedVariable c j, (mem_copiedScope c _).mpr ⟨j, rfl⟩⟩, ?_⟩
    exact Subtype.ext (attachedVariable_parent c j)

private noncomputable def copiedTable (c : CopyOccurrence I y n) :
    Table (fun x => D (copyParent I y n x)) :=
  ⟨copiedScope c, (fun r i => r ⟨copyParent I y n i.val, copied_scope_parent_mem c i⟩) ''
    (I.table c.val.2).rows⟩

private theorem copied_table_rows (c : CopyOccurrence I y n)
    (r : ScopeTuple D (I.table c.val.2).scope) :
    r ∈ (I.table c.val.2).rows ↔
    ExpandedCoverSpec.copyRow (copyParent I y n) (copied_scope_parent_mem c) r ∈
      (copiedTable c).rows := by
  constructor
  · intro hr
    exact ⟨r, hr, rfl⟩
  · rintro ⟨q, hq, he⟩
    suffices q = r by rwa [← this]
    funext i
    obtain ⟨j, rfl⟩ := (copied_scope_bijective c).2 i
    exact congrFun he j


private theorem anchor_mem_copiedScope (c : CopyOccurrence I y n) :
    c.val.1 ∈ copiedScope c := by
  classical
  apply (mem_copiedScope c _).mpr
  exact ⟨⟨_, c.property.2⟩, by simp [attachedVariable]⟩

private theorem child_mem_copiedScope (c : CopyOccurrence I y n) (i : (I.table c.val.2).scope)
    (hi : i.val ≠ copyParent I y n c.val.1) :
    attach c.val.1 c.val.2 c.property.1 c.property.2 i hi ∈ copiedScope c := by
  classical
  exact (mem_copiedScope c _).mpr ⟨i, by simp [attachedVariable, hi]⟩

private theorem copiedScope_cases (c : CopyOccurrence I y n) (x : CopyVariable I y n)
    (hx : x ∈ copiedScope c) :
    x = c.val.1 ∨ ∃ z : V, x.val = (c.val.2, z) :: c.val.1.val := by
  classical
  obtain ⟨i, rfl⟩ := (mem_copiedScope c x).mp hx
  by_cases hi : i.val = copyParent I y n c.val.1
  · left
    simp [attachedVariable, hi]
  · right
    exact ⟨i.val, by simp [attachedVariable, hi, attach]⟩

private noncomputable def copyGraph (I : TableInstance D) (y : V) (n : ℕ) :
    SimpleGraph (CopyVariable I y n ⊕ CopyOccurrence I y n) where
  Adj
    | .inl x, .inr c => x ∈ copiedScope c
    | .inr c, .inl x => x ∈ copiedScope c
    | _, _ => False
  symm := ⟨by rintro (x | c) (z | k) h <;> exact h⟩
  loopless := ⟨by rintro (x | c) h <;> exact h⟩

private def copyRank : CopyVariable I y n ⊕ CopyOccurrence I y n → ℕ
  | .inl x => 2 * x.val.length
  | .inr c => 2 * c.val.1.val.length + 1

private theorem copies_rank_ne (x : CopyVariable I y n) (c : CopyOccurrence I y n) :
    copyRank (.inl x) ≠ copyRank (.inr c) := by
  simp only [copyRank]
  omega

private theorem copyGraph_tree [Finite V] :
    (copyGraph I y n).IsTree := by
  classical
  apply RootRanks.isTree (G := copyGraph I y n) (root := Sum.inl (copyRoot I y n))
  refine ⟨copyRank, rfl, ?_, ?_⟩
  · rintro (x | c) (z | k) h
    · exact False.elim h
    · exact copies_rank_ne x k
    · exact (copies_rank_ne z c).symm
    · exact False.elim h
  · rintro (x | c) hroot
    · have hnonempty : x.val ≠ [] := fun h => hroot (congrArg Sum.inl (Subtype.ext h))
      obtain ⟨⟨k, z⟩, p, hp⟩ := List.exists_cons_of_ne_nil hnonempty
      have hv : ValidCopyPath I y ((k, z) :: p) := hp ▸ x.property.1
      obtain ⟨hv, hscope, hzscope, hz⟩ := hv
      have hl : p.length + 1 ≤ n := by
        simpa only [hp, List.length_cons] using x.property.2
      let tail : CopyVariable I y n := ⟨p, hv, by omega⟩
      let c : CopyOccurrence I y n := ⟨(tail, k), Nat.lt_of_succ_le hl, hscope⟩
      have he : x = attach tail k c.property.1 c.property.2 ⟨z, hzscope⟩ hz :=
        Subtype.ext hp
      refine ⟨.inr c, ⟨?_, ?_⟩, ?_⟩
      · change x ∈ copiedScope c
        rw [he]
        exact child_mem_copiedScope c ⟨z, hzscope⟩ hz
      · change 2 * p.length + 1 < 2 * x.val.length
        rw [hp, List.length_cons]
        omega
      · rintro (a | d) ⟨hadj, hlt⟩
        · exact False.elim hadj
        · change x ∈ copiedScope d at hadj
          change 2 * d.val.1.val.length + 1 < 2 * x.val.length at hlt
          rcases copiedScope_cases d x hadj with heq | ⟨z', heq⟩
          · rw [heq] at hlt
            omega
          · rw [hp] at heq
            obtain ⟨hh, ht⟩ := List.cons.inj heq
            have hlabel : d.val.2 = k := (congrArg Prod.fst hh).symm
            have htail : d.val.1 = tail := Subtype.ext ht.symm
            exact congrArg Sum.inr (Subtype.ext (Prod.ext htail hlabel))
    · refine ⟨.inl c.val.1, ⟨anchor_mem_copiedScope c, Nat.lt_succ_self _⟩, ?_⟩
      rintro (x | d) ⟨hadj, hlt⟩
      · change x ∈ copiedScope c at hadj
        change 2 * x.val.length < 2 * c.val.1.val.length + 1 at hlt
        rcases copiedScope_cases c x hadj with he | ⟨a, he⟩
        · exact congrArg Sum.inl he
        · rw [he, List.length_cons] at hlt
          omega
      · exact False.elim hadj

private noncomputable def copyInstance (I : TableInstance D) (y : V) (n : ℕ)
    [Fintype (CopyOccurrence I y n)] : TableInstance (fun x => D (copyParent I y n x)) :=
  indexedInstance (copiedTable (I := I) (y := y) (n := n))

private theorem copyInstance_treeCover [Finite V] [Fintype (CopyOccurrence I y n)] :
    ExpandedCoverSpec.treeCover I (copyParent I y n) (copyInstance I y n) := by
  classical
  let e := occurrenceEquiv (copiedTable (I := I) (y := y) (n := n))
  have h (k : (copyInstance I y n).Index) :
      (copyInstance I y n).table k = copiedTable (e k) := indexed_table _ k
  constructor
  · intro k
    rw [h k]
    exact ⟨(e k).val.2, copied_scope_parent_mem (e k),
      copied_scope_bijective (e k), copied_table_rows (e k)⟩
  · let iso : incidenceGraph (copyInstance I y n) ≃g copyGraph I y n :=
      { toEquiv := Equiv.sumCongr (Equiv.refl _) e
        map_rel_iff' := by
          rintro (x | k) (z | l)
          · rfl
          · change x ∈ copiedScope (e l) ↔ x ∈ ((copyInstance I y n).table l).scope
            rw [h l]; rfl
          · change z ∈ copiedScope (e k) ↔ z ∈ ((copyInstance I y n).table k).scope
            rw [h k]; rfl
          · rfl }
    exact iso.isTree_iff.mpr copyGraph_tree


/-- A variable with at least `t` levels of copies below it must pass `t`
rounds of the support test. -/
private theorem copied_solution_mem_pruneLevel [Fintype (CopyOccurrence I y n)]
    (U : ∀ x, Set (D x)) (a : ∀ x : CopyVariable I y n, D (copyParent I y n x))
    (ha : a ∈ (copyInstance I y n).solutionsSpec)
    (hcap : ∀ x, a x ∈ U (copyParent I y n x)) (t : ℕ)
    (x : CopyVariable I y n) (hx : x.val.length + t ≤ n) :
    a x ∈ pruneLevel I U t (copyParent I y n x) := by
  induction t generalizing x with
  | zero => exact hcap x
  | succ t ih =>
    have hlen : x.val.length < n := by omega
    refine ⟨hcap x, fun k hk => ?_⟩
    let c : CopyOccurrence I y n := ⟨(x, k), hlen, hk⟩
    let e := occurrenceEquiv (copiedTable (I := I) (y := y) (n := n))
    have hs : (fun i : copiedScope c => a i.val) ∈ (copiedTable c).rows := by
      have hh := ha (e.symm c)
      have eq : (copyInstance I y n).table (e.symm c) = copiedTable c := by
        exact (indexed_table _ (e.symm c)).trans (congrArg copiedTable (e.apply_symm_apply c))
      change ((copyInstance I y n).table (e.symm c)).holdsSpec a at hh
      rwa [eq] at hh
    obtain ⟨r, hr, he⟩ := hs
    have coord (z : CopyVariable I y n) (hz : z ∈ copiedScope c) :
        r ⟨copyParent I y n z, copied_scope_parent_mem c ⟨z, hz⟩⟩ = a z :=
      congrFun he ⟨z, hz⟩
    refine ⟨r, hr, coord x (anchor_mem_copiedScope c), fun i hi => ?_⟩
    let z := attach x k hlen hk i hi
    have hz : z.val.length + t ≤ n := by
      change x.val.length + 1 + t ≤ n
      omega
    have heq : r i = a z := coord z (child_mem_copiedScope c i hi)
    rw [heq]
    exact ih z hz

end WalkCopies

section RootProjection

variable {W : Type w} {parent : W → V} {J : TableInstance (fun x => D (parent x))}
variable {root : W} {U : ∀ x, Set (D x)}

private theorem rootValues_iff {a : D (parent root)} :
    a ∈ treeRootValues J root U ↔
      ∃ b ∈ J.solutionsSpec, (∀ x, b x ∈ U (parent x)) ∧ b root = a := by
  constructor
  · rintro ⟨c, ⟨s, hs, hsc⟩, hca⟩
    have h := (J.cap_solutions_iff (fun x => U (parent x)) s).mp hs
    exact ⟨_, h, fun x => (s x).property, (congrArg Subtype.val hsc).trans hca⟩
  · rintro ⟨b, hb, hcap, hr⟩
    let s (x : W) : U (parent x) := ⟨b x, hcap x⟩
    exact ⟨s root, ⟨s, (J.cap_solutions_iff (fun x => U (parent x)) s).mpr hb, rfl⟩, hr⟩

private theorem closure_le_rootValues [Finite W] {I : TableInstance D}
    (hc : ExpandedCoverSpec.treeCover I parent J) :
    arcClosure I U (parent root) ≤ treeRootValues J root U := by
  intro a ha
  have h := arcClosure_greatest I U
  obtain ⟨b, hb, hr⟩ := treeCover_capSubdirectSolutions hc h.1.2 root ⟨a, ha⟩
  refine rootValues_iff.mpr ⟨fun x => (b x).val, ?_, ?_, congrArg Subtype.val hr⟩
  · exact (J.cap_solutions_iff (fun x => arcClosure I U (parent x)) b).mp hb
  · exact fun x => h.1.1 (parent x) (b x).property

end RootProjection

private theorem universal_treeWitness [Finite V] [∀ x, Finite (D x)]
    (I : TableInstance D) (y : V) :
    ∃ (W : Type v) (_ : Finite W) (parent : W → V)
      (J : TableInstance (fun x => D (parent x))) (root : W),
      parent root = y ∧ ExpandedCoverSpec.treeCover I parent J ∧
        ∀ U, treeRootValues J root U = arcClosure I U (parent root) := by
  classical
  let inst : Fintype (∀ x, Set (D x)) := Fintype.ofFinite _
  let depth (U : ∀ x, Set (D x)) := (exists_stable_level I U).choose
  have stable (U : ∀ x, Set (D x)) := (exists_stable_level I U).choose_spec
  let n := Finset.univ.sup depth
  have hdepth (U : ∀ x, Set (D x)) : depth U ≤ n := Finset.le_sup (f := depth) (Finset.mem_univ U)
  let instOcc : Fintype (CopyOccurrence I y n) := Fintype.ofFinite _
  have hc := copyInstance_treeCover (I := I) (y := y) (n := n)
  refine ⟨CopyVariable I y n, inferInstance, copyParent I y n, copyInstance I y n,
    copyRoot I y n, rfl, hc, fun U => le_antisymm ?_ (closure_le_rootValues hc)⟩
  intro a ha
  obtain ⟨b, hb, hcap, hr⟩ := rootValues_iff.mp ha
  have hlevel := copied_solution_mem_pruneLevel U b hb hcap n (copyRoot I y n) (by simp [copyRoot])
  rw [stable U n (hdepth U), hr] at hlevel
  exact hlevel

theorem arcPruning_treeWitness : ArcPruningTreesSpec.finiteTreeWitness.{u, v} := by
  intro V D _ _ I U y
  obtain ⟨W, hW, parent, J, root, hy, hc, hr⟩ := universal_treeWitness I y
  exact ⟨W, hW, parent, J, root, hy, hc, hr U⟩

theorem arcPruning_simultaneousTreeWitness : ArcPruningTreesSpec.simultaneousTreeWitness.{u, v, f} := by
  intro V D _ _ I F _ U y
  obtain ⟨W, hW, parent, J, root, hy, hc, hr⟩ := universal_treeWitness I y
  exact ⟨W, hW, parent, J, root, hy, hc, fun i => hr (U i)⟩

end TopicsUA.CSP
