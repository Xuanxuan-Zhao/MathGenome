import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Consistency.LinkedComponents
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace TopicsUA.CSP.LinkedComponents

open UniversalAlgebra
open LinkedComponentsSpec
open TableInstance
open scoped BigOperators

universe s u v

variable {V : Type v} {D : V → Type u}

theorem diagonalSolutions : LinkedComponentsSpec.diagonalSolutions := by
  intro V D _ tables a
  rw [(diagonalize tables).mem_solutions_iff]
  change (∀ T ∈ tables.map RawTable.diagonal, T.holds a) ↔ _
  simp only [List.mem_map]
  exact ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, fun h _ ⟨T, hT, e⟩ => e ▸ h T hT⟩

theorem rejectionSound : LinkedComponentsSpec.rejectionSound := by
  intro V D I h ⟨a, ha⟩
  rcases h with ⟨x, hx⟩ | ⟨k, hk⟩
  · exact hx.false (a x)
  · have hrow := ha k
    change (fun i : (I.table k).scope => a i.val) ∈ (I.table k).rows at hrow
    rw [hk] at hrow
    exact hrow

section Normalization

variable [DecidableEq V] (I : TableInstance D)

private theorem mem_retained (x : V) :
    x ∈ retained I ↔ ∃ k : I.Index, x ∈ (I.table k).scope := by
  simp [retained]

private theorem mem_normalized_constraints (T : Table (fun x : retained I => D x.val)) :
    T ∈ (normalized I).constraints ↔
      ∃ k : I.Index, (I.table k).scope.Nonempty ∧ retainedTable I k = T := by
  simp [normalized]

private theorem retainedTable_holds (k : I.Index) (a : I.Assignment)
    (b : (normalized I).Assignment) (h : ∀ x : retained I, a x.val = b x) :
    (retainedTable I k).holds b ↔ (I.table k).holds a := by
  change (fun i : (I.table k).scope =>
    b ⟨i.val, (mem_retained I i.val).mpr ⟨k, i.property⟩⟩) ∈ (I.table k).rows ↔ _
  simp only [← h]
  rfl

omit [DecidableEq V] in
private theorem nullary_holds (I : TableInstance D) (h : ¬ Rejected I)
    (k : I.Index) (hk : ¬ (I.table k).scope.Nonempty) (a : I.Assignment) :
    (I.table k).holds a := by
  have hr : (I.table k).rows.Nonempty := Set.nonempty_iff_ne_empty.mpr
    (fun e => h (Or.inr ⟨k, e⟩))
  obtain ⟨r, hr⟩ := hr
  have e : (fun i : (I.table k).scope => a i.val) = r :=
    funext fun i => (hk ⟨i.val, i.property⟩).elim
  show (fun i : (I.table k).scope => a i.val) ∈ (I.table k).rows
  rwa [e]

private theorem restrict_solution_iff (h : ¬ Rejected I) (a : I.Assignment) :
    (fun x : retained I => a x.val) ∈ (normalized I).solutions ↔ a ∈ I.solutions := by
  rw [(normalized I).mem_solutions_iff]
  constructor
  · intro hb k
    by_cases hk : (I.table k).scope.Nonempty
    · have ht := hb _ ((mem_normalized_constraints I _).mpr ⟨k, hk, rfl⟩)
      exact (retainedTable_holds I k a _ (fun _ => rfl)).mp ht
    · exact nullary_holds I h k hk a
  · intro ha T hT
    obtain ⟨k, _, rfl⟩ := (mem_normalized_constraints I _).mp hT
    exact (retainedTable_holds I k a _ (fun _ => rfl)).mpr (ha k)

private theorem extend_solution (h : ¬ Rejected I)
    (b : (normalized I).Assignment) (hb : b ∈ (normalized I).solutions)
    (erased : ∀ x, x ∉ retained I → D x) :
    ∃ a ∈ I.solutions,
      (∀ x : retained I, a x.val = b x) ∧ ∀ x (hx : x ∉ retained I), a x = erased x hx := by
  let a : I.Assignment := fun x => if hx : x ∈ retained I then b ⟨x, hx⟩ else erased x hx
  have hret (x : retained I) : a x.val = b x := dite_eq_left x.property
  refine ⟨a, (restrict_solution_iff I h a).mp ?_, hret, fun x hx => dite_eq_right hx⟩
  rwa [show (fun x : retained I => a x.val) = b from funext hret]

theorem normalizationSolutions : LinkedComponentsSpec.normalizationSolutions := by
  intro V D _ I h
  refine ⟨restrict_solution_iff I h, extend_solution I h, ?_⟩
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨_, (restrict_solution_iff I h a).mpr ha⟩
  · rintro ⟨b, hb⟩
    classical
    have hn (x : V) : Nonempty (D x) := not_isEmpty_iff.mp (fun hx => h (Or.inl ⟨x, hx⟩))
    obtain ⟨a, ha, _⟩ := extend_solution I h b hb (fun x _ => (hn x).some)
    exact ⟨a, ha⟩

theorem normalizedShape : LinkedComponentsSpec.normalizedShape := by
  intro V D _ I h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := (mem_retained I x.val).mp x.property
    have hm : retainedTable I k ∈ (normalized I).constraints :=
      (mem_normalized_constraints I _).mpr ⟨k, ⟨x.val, hk⟩, rfl⟩
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
    refine ⟨j, ?_⟩
    change x ∈ ((normalized I).constraints.get j).scope
    rw [hj]
    exact Finset.mem_subtype.mpr hk
  · intro j
    have hm : (normalized I).table j ∈ (normalized I).constraints :=
      List.mem_iff_get.mpr ⟨j, rfl⟩
    obtain ⟨k, ⟨x, hx⟩, he⟩ := (mem_normalized_constraints I _).mp hm
    rw [← he]
    refine ⟨⟨⟨x, (mem_retained I x).mpr ⟨k, hx⟩⟩, Finset.mem_subtype.mpr hx⟩, ?_⟩
    have hn : (I.table k).rows.Nonempty :=
      Set.nonempty_iff_ne_empty.mpr (fun e => h (Or.inr ⟨k, e⟩))
    obtain ⟨r, hr⟩ := hn
    refine ⟨fun i => r ⟨i.val.val, Finset.mem_subtype.mp i.property⟩, ?_⟩
    exact hr
  · intro he a k
    apply nullary_holds I h k _ a
    rintro ⟨x, hx⟩
    have hm := (mem_retained I x).mpr ⟨k, hx⟩
    simp [he] at hm

/-- When there are no retained variables, the retained assignment type is a singleton. -/
theorem unique_empty_assignment (h : retained I = ∅) : Nonempty (Unique (normalized I).Assignment) := by
  have no (x : retained I) : False := by simpa [h] using x.property
  exact ⟨⟨⟨fun x => (no x).elim⟩, fun _ => funext fun x => (no x).elim⟩⟩

/-- The empty assignment satisfies the normalized instance, and it is its unique solution. -/
theorem empty_normalization_solution (hr : ¬ Rejected I) (he : retained I = ∅) :
    ∃! b : (normalized I).Assignment, b ∈ (normalized I).solutions := by
  obtain ⟨unique⟩ := unique_empty_assignment I he
  have hn (x : V) : Nonempty (D x) := not_isEmpty_iff.mp (fun hx => hr (Or.inl ⟨x, hx⟩))
  classical
  let a : I.Assignment := fun x => (hn x).some
  have ha := (normalizedShape I hr).2.2 he a
  exact ⟨_, (restrict_solution_iff I hr a).mpr ha,
    fun b _ => (unique.uniq b).trans (unique.uniq _).symm⟩

end Normalization

theorem closedWalkEquivalence : LinkedComponentsSpec.closedWalkEquivalence := by
  intro V D I x
  refine ⟨fun a => ⟨Walk.nil, rfl⟩, ?_, ?_⟩
  · rintro a b ⟨p, hp⟩
    exact ⟨p.reverse, (p.rel_reverse a b).mpr hp⟩
  · rintro a b c ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨p.append q, (p.rel_append q a c).mpr ⟨b, hp, hq⟩⟩

theorem walkCompatibility : LinkedComponentsSpec.walkCompatibility := by
  intro V D S I A hT x y p
  induction p with
  | nil =>
    intro σ a b h
    exact congrArg ((A _).op σ) (funext h)
  | @cons x y z e p ih =>
    intro σ a c h
    classical
    change ∀ j, ∃ b, e.rel (a j) b ∧ p.rel b (c j) at h
    choose b hab hbc using h
    refine ⟨(A y).op σ b, ?_, ih σ b c hbc⟩
    exact (I.table e.index).binary_compatible A (hT e.index) ⟨x, e.left⟩ ⟨y, e.right⟩
      σ (fun j => (a j, b j)) hab

theorem closedWalkRealization : LinkedComponentsSpec.closedWalkRealization := by
  intro V D I x _ h
  classical
  let := Fintype.ofFinite (D x)
  have cover (pairs : Finset (D x × D x)) :
      ∃ p : I.Walk x x, ∀ ab ∈ pairs, closedWalkRel I x ab.1 ab.2 → p.rel ab.1 ab.2 := by
    induction pairs using Finset.induction_on with
    | empty => exact ⟨Walk.nil, by simp⟩
    | @insert ab pairs hab ih =>
      obtain ⟨p, hp⟩ := ih
      by_cases he : closedWalkRel I x ab.1 ab.2
      · obtain ⟨q, hq⟩ := he
        refine ⟨p.append q, ?_⟩
        intro cd hcd hrel
        rcases Finset.mem_insert.mp hcd with rfl | hm
        · exact (p.rel_append q _ _).mpr ⟨_, h.2 x p _, hq⟩
        · exact (p.rel_append q _ _).mpr ⟨_, hp cd hm hrel, h.2 x q _⟩
      · exact ⟨p, fun cd hcd hrel => (Finset.mem_insert.mp hcd).elim
          (fun e => (he (e ▸ hrel)).elim) (fun hm => hp cd hm hrel)⟩
  obtain ⟨p, hp⟩ := cover Finset.univ
  exact ⟨p, fun a b => ⟨fun h => ⟨p, h⟩, hp (a, b) (Finset.mem_univ _)⟩⟩

theorem closedWalkCongruence : LinkedComponentsSpec.closedWalkCongruence := by
  intro V D S I A x _ h hT
  obtain ⟨p, hp⟩ := closedWalkRealization I x h
  refine ⟨⟨⟨closedWalkRel I x, closedWalkEquivalence I x⟩, ?_⟩, fun _ _ => Iff.rfl⟩
  intro σ a b hab
  exact (hp _ _).mp (walkCompatibility I A hT p σ a b (fun j => (hp _ _).mpr (hab j)))

section Components

variable (I : TableInstance D)

private theorem componentDomain_nonempty (hc : I.ArcConsistent) (hs : I.ScopeConnected)
    (C : I.valueGraph.ConnectedComponent) (x : V) : (componentDomain I C x).Nonempty := by
  change I.scopeGraph.Connected at hs
  obtain ⟨⟨y, b⟩, hb⟩ := C.nonempty_supp
  obtain ⟨a, ha⟩ := I.value_propagates (hs y x) hc b
  exact ⟨a, (SimpleGraph.ConnectedComponent.sound ha).symm.trans hb⟩

private theorem componentDomain_class {C : I.valueGraph.ConnectedComponent} {x : V}
    {a : D x} (ha : a ∈ componentDomain I C x) (b : D x) :
    b ∈ componentDomain I C x ↔ closedWalkRel I x a b := by
  change I.valueGraph.connectedComponentMk ⟨x, a⟩ = C at ha
  change I.valueGraph.connectedComponentMk ⟨x, b⟩ = C ↔ _
  rw [← ha, eq_comm, SimpleGraph.ConnectedComponent.eq, I.value_reachable_iff]
  rfl

theorem componentClasses : LinkedComponentsSpec.componentClasses := by
  intro V D S _ I A hc hT hs x
  obtain ⟨θ, hθ⟩ := closedWalkCongruence I A x hc hT
  refine ⟨θ, hθ, fun C => ?_⟩
  obtain ⟨a, ha⟩ := componentDomain_nonempty I hc.1 hs C x
  exact ⟨a, Set.ext fun b => (componentDomain_class I ha b).trans (hθ a b).symm⟩

theorem properComponentDomains : LinkedComponentsSpec.properComponentDomains := by
  intro V D I hc hs hn C x
  change I.scopeGraph.Connected at hs
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ _, ?_⟩
  intro hfull
  have all (y : V) (b : D y) : b ∈ componentDomain I C y := by
    obtain ⟨a, ha⟩ := I.value_propagates (hs y x) hc b
    have hm : a ∈ componentDomain I C x := hfull.symm ▸ Set.mem_univ _
    exact (SimpleGraph.ConnectedComponent.sound ha).trans hm
  exact hn (fun y a b => (componentDomain_class I (all y a) b).mp (all y b))

private theorem solution_reaches {x y : V} (p : I.scopeGraph.Walk x y)
    (a : I.Assignment) (ha : a ∈ I.solutions) :
    I.valueGraph.Reachable ⟨x, a x⟩ ⟨y, a y⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y z hxy _ ih =>
    obtain ⟨hne, ⟨e⟩⟩ := hxy
    exact (SimpleGraph.Adj.reachable (G := I.valueGraph) (u := ⟨x, a x⟩) (v := ⟨y, a y⟩)
      ⟨hne, e, (fun i => a i.val), ha e.index, rfl, rfl⟩).trans ih

theorem solutionInComponent : LinkedComponentsSpec.solutionInComponent := by
  intro V D I hs a ha
  change I.scopeGraph.Connected at hs
  obtain ⟨x⟩ := hs.nonempty
  refine ⟨I.valueGraph.connectedComponentMk ⟨x, a x⟩, fun y => ?_⟩
  obtain ⟨p⟩ := hs x y
  exact SimpleGraph.ConnectedComponent.sound (solution_reaches I p a ha).symm

theorem componentSplit : LinkedComponentsSpec.componentSplit := by
  intro V D I hs
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨C, hC⟩ := solutionInComponent I hs a ha
    exact ⟨C, (I.cap_solvable_iff _).mpr ⟨a, ha, hC⟩⟩
  · rintro ⟨C, hC⟩
    obtain ⟨a, ha, _⟩ := (I.cap_solvable_iff (componentDomain I C)).mp hC
    exact ⟨a, ha⟩

theorem normalizedComponentSplit : LinkedComponentsSpec.normalizedComponentSplit := by
  intro V D _ I h hs
  exact (normalizationSolutions I h).2.2.trans (componentSplit (normalized I) hs)

/-- The normalization and splitting results apply to the original fixed-template encoding. -/
theorem fixed_template_component_split {L : TopicsUA.CSP.Signature.{s}}
    (J : Instance L) (T : Template.{s, u} L)
    (h : ¬ Rejected (J.toTableInstance T)) (hs : (normalized (J.toTableInstance T)).ScopeConnected) :
    J.Satisfiable T ↔ ∃ C : (normalized (J.toTableInstance T)).valueGraph.ConnectedComponent,
      (componentInstance (normalized (J.toTableInstance T)) C).Solvable := by
  have hsat : J.Satisfiable T ↔ (J.toTableInstance T).Solvable :=
    exists_congr fun a => (J.toTableInstance_solutions_iff T a).symm
  exact hsat.trans (normalizedComponentSplit (J.toTableInstance T) h hs)

theorem singletonScope : LinkedComponentsSpec.singletonScope := by
  intro V D _ I x a b
  have hbot : I.valueGraph = ⊥ := by
    ext p q
    exact ⟨fun h => (h.1 (Subsingleton.elim p.1 q.1)).elim, False.elim⟩
  change (∃ p : I.Walk x x, p.rel a b) ↔ _
  rw [← I.value_reachable_iff, hbot, SimpleGraph.reachable_bot]
  simp

end Components

section Scans

variable {X : Type*}

private theorem scanFinset_hit (s : Finset X) (test : X → Scan) :
    (scanFinset s test).1 = true ↔ ∃ x ∈ s, (test x).1 = true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scanFinset]
  | @insert x s hx ih =>
    simp only [scanFinset, Finset.fold_insert hx, mergeScans, Bool.or_eq_true] at ih ⊢
    rw [ih]
    simp [Finset.mem_insert, or_and_right, exists_or]

private theorem scanFinset_count (s : Finset X) (test : X → Scan) :
    (scanFinset s test).2 = ∑ x ∈ s, (test x).2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scanFinset]
  | @insert x s hx ih =>
    simp only [scanFinset, Finset.fold_insert hx, Finset.sum_insert hx, mergeScans] at ih ⊢
    exact congrArg ((test x).2 + ·) ih

private theorem scanList_hit (xs : List X) (test : X → Scan) :
    (scanList xs test).1 = true ↔ ∃ x ∈ xs, (test x).1 = true := by
  induction xs with
  | nil => simp [scanList]
  | cons x xs ih =>
    simp only [scanList, List.foldr_cons, mergeScans, Bool.or_eq_true] at ih ⊢
    rw [ih]
    simp [List.mem_cons, or_and_right, exists_or]

private theorem scanList_count (xs : List X) (test : X → Scan) :
    (scanList xs test).2 = (xs.map fun x => (test x).2).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg ((test x).2 + ·) ih

private theorem scanMember_hit [DecidableEq X] (s : Finset X) (a : X) :
    (scanMember s a).1 = true ↔ a ∈ s := by
  simp [scanMember, scanFinset_hit]

private theorem scanMember_count [DecidableEq X] (s : Finset X) (a : X) :
    (scanMember s a).2 = s.card := by
  simp [scanMember, scanFinset_count]

private theorem reachVertexScan_hit [DecidableEq X] (vertices seen : Finset X)
    (edge : X → X → Scan) (a : X) :
    (reachVertexScan vertices seen edge a).1 = true ↔
      a ∈ seen ∨ ∃ b ∈ vertices, (edge a b).1 = true ∧ b ∈ seen := by
  simp [reachVertexScan, scanFinset_hit, scanMember_hit]

private theorem reachRoundScan_set [DecidableEq X] (vertices seen : Finset X)
    (edge : X → X → Scan) :
    (reachRoundScan vertices seen edge).1 = reachRound vertices (fun a b => (edge a b).1) seen := by
  ext a
  constructor
  · intro ha
    simp only [reachRoundScan, Finset.mem_image, Finset.mem_filter, Finset.mem_map] at ha
    obtain ⟨pair, ⟨⟨b, hb, hpair⟩, hit⟩, eq⟩ := ha
    subst pair
    change b = a at eq
    subst b
    exact Finset.mem_filter.mpr ⟨hb, (reachVertexScan_hit _ _ _ _).mp hit⟩
  · intro ha
    obtain ⟨hb, he⟩ := Finset.mem_filter.mp ha
    simp only [reachRoundScan, Finset.mem_image, Finset.mem_filter, Finset.mem_map]
    exact ⟨_, ⟨⟨a, hb, rfl⟩, (reachVertexScan_hit _ _ _ _).mpr he⟩, rfl⟩

private theorem reachRoundsScan_set [DecidableEq X] (vertices : Finset X)
    (edge : X → X → Scan) (root : X) (n : Nat) :
    (reachRoundsScan vertices edge root n).1 =
      reachRounds vertices (fun a b => (edge a b).1) root n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [reachRoundsScan, reachRoundScan_set, ih, reachRounds]

private theorem reachRoundScan_count [DecidableEq X] (vertices seen : Finset X)
    (edge : X → X → Scan) (N E : Nat) (hv : vertices.card = N) (hs : seen.card ≤ N)
    (he : ∀ a b, (edge a b).2 ≤ E) :
    (reachRoundScan vertices seen edge).2 ≤ roundScanWork N E := by
  have count (a : X) :
      (reachVertexScan vertices seen edge a).2 ≤ 2 + N + N * (1 + N + E) := by
    simp only [reachVertexScan, scanFinset_count, scanMember_count]
    have hsum :
        (∑ b ∈ vertices, (1 + (edge a b).2 + seen.card)) ≤ N * (1 + N + E) := by
      calc
        _ ≤ ∑ b ∈ vertices, (1 + N + E) := Finset.sum_le_sum fun b _ => by
          have := he a b
          omega
        _ = _ := by simp [hv]
    omega
  simp only [reachRoundScan, Finset.sum_map, roundScanWork, hv]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ a ∈ vertices, (2 + N + N * (1 + N + E)) :=
      Finset.sum_le_sum fun a _ => count a
    _ = _ := by simp [hv]

private theorem reachRoundsScan_count [DecidableEq X] [Fintype X] (edge : X → X → Scan)
    (E : Nat) (he : ∀ a b, (edge a b).2 ≤ E) (root : X) (n : Nat) :
    (reachRoundsScan Finset.univ edge root n).2 ≤
      1 + n * roundScanWork (Fintype.card X) E := by
  induction n with
  | zero => simp [reachRoundsScan]
  | succ n ih =>
    let previous := reachRoundsScan Finset.univ edge root n
    have h := reachRoundScan_count Finset.univ previous.1 edge (Fintype.card X) E
      Finset.card_univ (Finset.card_le_univ _) he
    simpa only [reachRoundsScan, Nat.succ_mul, Nat.add_assoc] using Nat.add_le_add ih h

end Scans

section Extraction

variable [DecidableEq V] [∀ x, DecidableEq (D x)]

private theorem inspectTable_hit (T : ExplicitTable D) (a b : Σ x, D x) :
    (inspectTable T a b).1 = true ↔
      (if ha : a.1 ∈ T.scope then
        if hb : b.1 ∈ T.scope then
          decide (∃ r ∈ T.rows, r ⟨a.1, ha⟩ = a.2 ∧ r ⟨b.1, hb⟩ = b.2)
        else false
      else false) = true := by
  by_cases ha : a.1 ∈ T.scope <;> by_cases hb : b.1 ∈ T.scope <;>
    simp [inspectTable, ha, hb, scanFinset_hit]

private theorem valueAdjacencyScan_result (tables : List (ExplicitTable D)) (a b : Σ x, D x) :
    (valueAdjacencyScan tables a b).1 = valueAdjacent tables a b := by
  apply Bool.eq_iff_iff.mpr
  by_cases h : a.1 = b.1 <;>
    simp [valueAdjacencyScan, valueAdjacent, h, scanList_hit, inspectTable_hit]

private theorem inspectTable_count (T : ExplicitTable D) (a b : Σ x, D x) :
    (inspectTable T a b).2 ≤ tableScanWork T := by
  by_cases ha : a.1 ∈ T.scope <;> by_cases hb : b.1 ∈ T.scope <;>
    simp [inspectTable, ha, hb, tableScanWork, scanFinset_count] <;> omega

private theorem valueAdjacencyScan_count (tables : List (ExplicitTable D)) (a b : Σ x, D x) :
    (valueAdjacencyScan tables a b).2 ≤ edgeScanWork tables := by
  unfold valueAdjacencyScan edgeScanWork
  split
  · exact Nat.le_add_right _ _
  · change 1 + (scanList tables fun T => inspectTable T a b).2 ≤ _
    rw [scanList_count]
    apply Nat.add_le_add_left
    induction tables with
    | nil => rfl
    | cons T tail ih =>
      exact Nat.add_le_add (inspectTable_count T a b) ih

omit [DecidableEq V] [∀ x, DecidableEq (D x)] in
private theorem explicit_binary_iff (T : Table D) (E : ExplicitTable D) (h : T = E.toTable)
    (a b : Σ x, D x) (ha : a.1 ∈ T.scope) (hb : b.1 ∈ T.scope)
    (ha' : a.1 ∈ E.scope) (hb' : b.1 ∈ E.scope) :
    T.binary ⟨a.1, ha⟩ ⟨b.1, hb⟩ a.2 b.2 ↔
      ∃ r ∈ E.rows, r ⟨a.1, ha'⟩ = a.2 ∧ r ⟨b.1, hb'⟩ = b.2 := by
  subst T
  rfl

private theorem valueAdjacent_iff (tables : List (ExplicitTable D)) (a b : Σ x, D x) :
    valueAdjacent tables a b = true ↔ (explicitTableInstance tables).valueGraph.Adj a b := by
  change _ ↔ a.1 ≠ b.1 ∧ ∃ e : (explicitTableInstance tables).Step a.1 b.1, e.rel a.2 b.2
  simp only [valueAdjacent, Bool.and_eq_true, bne_iff_ne, List.any_eq_true]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨T, hT, hr⟩
    split at hr
    next ha =>
      split at hr
      next hb =>
        have hm : T.toTable ∈ (explicitTableInstance tables).constraints :=
          List.mem_map.mpr ⟨T, hT, rfl⟩
        obtain ⟨k, hk⟩ := List.mem_iff_get.mp hm
        change (explicitTableInstance tables).table k = T.toTable at hk
        have hs : ((explicitTableInstance tables).table k).scope = T.scope :=
          congrArg Table.scope hk
        have ha' : a.1 ∈ ((explicitTableInstance tables).table k).scope := by rwa [hs]
        have hb' : b.1 ∈ ((explicitTableInstance tables).table k).scope := by rwa [hs]
        exact ⟨⟨k, ha', hb'⟩, (explicit_binary_iff _ T hk a b ha' hb' ha hb).mpr
          (of_decide_eq_true hr)⟩
      next => contradiction
    next => contradiction
  · rintro ⟨e, he⟩
    have hm : (explicitTableInstance tables).table e.index ∈ tables.map ExplicitTable.toTable :=
      List.mem_iff_get.mpr ⟨e.index, rfl⟩
    obtain ⟨T, hT, hk⟩ := List.mem_map.mp hm
    change T.toTable = (explicitTableInstance tables).table e.index at hk
    have hs : ((explicitTableInstance tables).table e.index).scope = T.scope :=
      congrArg Table.scope hk.symm
    have ha : a.1 ∈ T.scope := hs ▸ e.left
    have hb : b.1 ∈ T.scope := hs ▸ e.right
    refine ⟨T, hT, ?_⟩
    simp only [dite_eq_left ha, dite_eq_left hb, decide_eq_true_eq]
    exact (explicit_binary_iff _ T hk.symm a b e.left e.right ha hb).mp he

private theorem mem_reachRounds_iff {X : Type v} [DecidableEq X] [Fintype X]
    (G : SimpleGraph X) (edge : X → X → Bool)
    (hEdge : ∀ x y, edge x y = true ↔ G.Adj x y) (root b : X) (n : Nat) :
    b ∈ reachRounds Finset.univ edge root n ↔ ∃ p : G.Walk b root, p.length ≤ n := by
  induction n generalizing b with
  | zero =>
    simp only [reachRounds, Finset.mem_singleton, Nat.le_zero]
    exact SimpleGraph.Walk.exists_length_eq_zero_iff.symm
  | succ n ih =>
    simp only [reachRounds, reachRound, Finset.mem_filter, Finset.mem_univ, true_and, ih, hEdge]
    constructor
    · rintro (⟨p, hp⟩ | ⟨y, e, p, hp⟩)
      · exact ⟨p, Nat.le_succ_of_le hp⟩
      · exact ⟨.cons e p, Nat.succ_le_succ hp⟩
    · rintro ⟨p, hp⟩
      cases p with
      | nil => exact Or.inl ⟨.nil, Nat.zero_le n⟩
      | @cons _ y _ e p =>
        exact Or.inr ⟨y, e, p, Nat.le_of_succ_le_succ hp⟩

theorem componentBlocksCorrect : LinkedComponentsSpec.componentBlocksCorrect := by
  intro V D _ _ _ _ tables a b
  let I := explicitTableInstance tables
  change b ∈ (reachRoundsScan Finset.univ (valueAdjacencyScan tables) a (Fintype.card (Σ x, D x))).1 ↔
    I.valueGraph.connectedComponentMk b = I.valueGraph.connectedComponentMk a
  rw [reachRoundsScan_set, show (fun a b => (valueAdjacencyScan tables a b).1) =
    valueAdjacent tables from funext fun a => funext fun b => valueAdjacencyScan_result tables a b,
    SimpleGraph.ConnectedComponent.eq,
    mem_reachRounds_iff I.valueGraph _ (valueAdjacent_iff tables)]
  constructor
  · rintro ⟨p, _⟩
    exact p.reachable
  · intro h
    obtain ⟨p, hp⟩ := h.exists_isPath
    exact ⟨p, hp.length_lt.le⟩

/-- The finite list of branches can be indexed by the roots of the computed blocks. -/
theorem explicit_component_split [Fintype V] [∀ x, Fintype (D x)] (tables : List (ExplicitTable D))
    (hs : (explicitTableInstance tables).ScopeConnected) :
    (explicitTableInstance tables).Solvable ↔
      ∃ root : Σ x, D x, ((explicitTableInstance tables).cap
        (fun x => {a | (⟨x, a⟩ : Σ x, D x) ∈ componentBlocks tables root})).Solvable := by
  let I := explicitTableInstance tables
  refine (componentSplit I hs).trans ?_
  change (∃ C : I.valueGraph.ConnectedComponent, (I.cap (componentDomain I C)).Solvable) ↔ _
  rw [SimpleGraph.ConnectedComponent.exists]
  apply exists_congr
  intro root
  have hcap : componentDomain I (I.valueGraph.connectedComponentMk root) =
      (fun x => {a | (⟨x, a⟩ : Σ x, D x) ∈ componentBlocks tables root}) :=
    funext fun x => Set.ext fun a => (componentBlocksCorrect tables root ⟨x, a⟩).symm
  rw [hcap]

end Extraction

theorem componentWorkBound : LinkedComponentsSpec.componentWorkBound := by
  intro V D _ _ _ _ tables
  let N := Fintype.card (Σ x, D x)
  calc
    (∑ root : Σ x, D x, (componentBlockScan tables root).2) ≤
        ∑ _ : Σ x, D x, (1 + N * roundScanWork N (edgeScanWork tables)) :=
      Finset.sum_le_sum fun root _ =>
        reachRoundsScan_count (valueAdjacencyScan tables) _ (valueAdjacencyScan_count tables) root N
    _ = scanWork N tables := by simp [scanWork, N]

private theorem table_scan_bound (tables : List (ExplicitTable D)) (r : Nat)
    (hr : ∀ T ∈ tables, T.scope.card ≤ r) :
    edgeScanWork tables ≤ 1 + tables.length * (1 + 2 * r) + 3 * rowCount tables := by
  unfold edgeScanWork
  induction tables with
  | nil => simp [rowCount]
  | cons T tail ih =>
    have hT := hr T List.mem_cons_self
    have ht := ih fun U hU => hr U (List.mem_cons_of_mem T hU)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
      Nat.one_mul, rowCount, tableScanWork] at ht ⊢
    omega

private theorem scan_work_polynomial (tables : List (ExplicitTable D)) (N r : Nat)
    (hr : ∀ T ∈ tables, T.scope.card ≤ r) :
    scanWork N tables ≤ 16 * (1 + N + tables.length + rowCount tables + r)^6 := by
  let M := 1 + N + tables.length + rowCount tables + r
  have hN : N ≤ M := by dsimp [M]; omega
  have hL : tables.length ≤ M := by dsimp [M]; omega
  have hR : rowCount tables ≤ M := by dsimp [M]; omega
  have hrM : r ≤ M := by dsimp [M]; omega
  have h_M : 1 ≤ M := by dsimp [M]; omega
  calc
    scanWork N tables ≤
        M * (1 + M * (1 + M ^ 2 + M *
          (2 + M + M * (1 + M + (1 + M * (1 + 2 * M) + 3 * M))))) := by
      unfold scanWork roundScanWork
      gcongr
      exact (table_scan_bound tables r hr).trans (by gcongr)
    _ ≤ 16 * M ^ 6 := by
      have h2 : M ≤ M ^ 2 := by nlinarith only [Nat.mul_le_mul_left M h_M]
      have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith only [Nat.mul_le_mul_left (M ^ 2) h_M]
      have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith only [Nat.mul_le_mul_left (M ^ 3) h_M]
      have h5 : M ^ 4 ≤ M ^ 5 := by nlinarith only [Nat.mul_le_mul_left (M ^ 4) h_M]
      have h6 : M ^ 5 ≤ M ^ 6 := by nlinarith only [Nat.mul_le_mul_left (M ^ 5) h_M]
      nlinarith only [h2, h3, h4, h5, h6]

theorem componentWorkPolynomial : LinkedComponentsSpec.componentWorkPolynomial := by
  intro V D _ _ _ _ tables r hr
  exact (componentWorkBound tables).trans (scan_work_polynomial tables _ r hr)

end TopicsUA.CSP.LinkedComponents
