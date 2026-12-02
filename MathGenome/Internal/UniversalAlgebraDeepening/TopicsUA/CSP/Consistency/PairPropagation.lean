import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Consistency.PairPropagation
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Instances.Walks
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

namespace TopicsUA.CSP.PairPropagation

open UniversalAlgebra
open Recipe

set_option linter.unusedSectionVars false

universe v u

variable {V : Type v} {D : V → Type u}
variable [Fintype V] [DecidableEq V] [∀ x, Fintype (D x)] [∀ x, DecidableEq (D x)]

private theorem mem_collapse (T : OrderedTable D) (r : ScopeTuple D (collapseScope T)) :
    r ∈ (collapse T).rows ↔ expand T r ∈ T.rows := by
  let p : ScopeTuple D (collapseScope T) → Prop := fun r => expand T r ∈ T.rows
  change r ∈ Finset.univ.filter p ↔ p r
  exact (Finset.mem_filter (p := p)).trans
    ⟨And.right, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem collapse_rows : Spec.collapseExact (Recipe.collapse (D := D)) := by
  intro T r
  exact ⟨rfl, mem_collapse T r⟩

theorem collapse_holds_and_compatible : Spec.collapseSound (Recipe.collapse (D := D)) := by
  refine ⟨?_, ?_⟩
  · intro T a
    exact mem_collapse T (fun i => a i.val)
  · intro m f T hT σ r hr
    change (fun i : collapseScope T => f i.val (fun j => r j i)) ∈ (collapse T).rows
    have h (j : Fin m) : expand T (r j) ∈ T.rows := (mem_collapse T (r j)).mp (hr j)
    exact (mem_collapse T _).mpr (hT _ h)

theorem collapse_size : Spec.collapseSize (Recipe.collapse (D := D)) := by
  intro d hd T
  have hc : (collapse T).scope.card ≤ T.arity :=
    (Finset.card_image_le).trans (by simp)
  refine ⟨hc, ?_⟩
  rw [Fintype.card_pi]
  calc
    (∏ i : (collapse T).scope, Fintype.card (D i.val)) ≤
        ∏ _i : (collapse T).scope, (d + 1) :=
      Finset.prod_le_prod (fun i _ => (hd i.val).trans (Nat.le_succ _))
    _ = (d + 1) ^ (collapse T).scope.card := by simp
    _ ≤ (d + 1) ^ T.arity := Nat.pow_le_pow_right (by omega) hc

private theorem mem_active {Ts : List (ExplicitTable D)} {x : V} :
    x ∈ activeVariables Ts ↔ activeSpec Ts x := by
  change x ∈ Finset.univ.filter _ ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨T, hT, hx⟩
    exact ⟨T, (List.mem_filter.mp hT).1, hx⟩
  · rintro ⟨T, hT, hx⟩
    exact ⟨T, List.mem_filter.mpr ⟨hT, decide_eq_true ⟨x, hx⟩⟩, hx⟩

private theorem mem_initial {Ts : List (ExplicitTable D)} {x y : V} {a : D x} {b : D y} :
    Feasible (initial Ts (activeVariables Ts)) x y a b ↔ Starts Ts x y a b := by
  simp only [Feasible, initial, Finset.mem_filter, Finset.mem_univ, true_and, mem_active]
  change _ ↔ activeSpec Ts x ∧ activeSpec Ts y ∧ _
  refine and_congr_right (fun _ => and_congr_right (fun _ => and_congr_right (fun _ => ?_)))
  constructor
  · intro h T hT hx hy
    exact h T (List.mem_filter.mpr ⟨hT, decide_eq_true ⟨x, hx⟩⟩) hx hy
  · intro h T hT hx hy
    exact h T (List.mem_filter.mp hT).1 hx hy

private theorem tagged_eq_iff {x : V} {a b : D x} :
    (⟨x, a⟩ : Value D) = ⟨x, b⟩ ↔ a = b := by simp

private theorem starts_diagonal {Ts : List (ExplicitTable D)} {x : V} {a b : D x}
    (h : Starts Ts x x a b) : a = b :=
  tagged_eq_iff.mp (h.2.2.1.resolve_right (fun hne => hne rfl))

private theorem compatible_of_mem {m : Nat} (f : DomainOperations D m)
    (Ts : List (ExplicitTable D)) (h : (explicitTableInstance Ts).Compatible (domainAlgebras f))
    {T : Table D} (hT : T ∈ (explicitTableInstance Ts).constraints) :
    T.Compatible (domainAlgebras f) := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hT
  exact hi ▸ h i

private theorem initial_closed {m : Nat} (f : DomainOperations D m) (Ts : List (ExplicitTable D))
    (h : (explicitTableInstance Ts).Compatible (domainAlgebras f)) :
    Closed f Ts (initial Ts (activeVariables Ts)) := by
  classical
  intro x y hx hy a b hab
  have hs (j : Fin m) := mem_initial.mp (hab j)
  apply mem_initial.mpr
  refine ⟨hx, hy, ?_, ?_⟩
  · by_cases e : x = y
    · subst y
      have eab : a = b := funext fun j => starts_diagonal (hs j)
      subst b
      exact Or.inl rfl
    · exact Or.inr e
  · intro T hT hxi hyi
    have ht : T.toTable.Compatible (domainAlgebras f) :=
      compatible_of_mem f Ts h (List.mem_map.mpr ⟨T, hT, rfl⟩)
    have hr := T.toTable.binary_compatible (domainAlgebras f) ht ⟨x, hxi⟩ ⟨y, hyi⟩
    exact hr () (fun j => (a j, b j)) (fun j => (hs j).2.2.2 T hT hxi hyi)

private def PreservesSolutions (Ts : List (ExplicitTable D)) (P : PairTable D) : Prop :=
  ∀ a ∈ (explicitTableInstance Ts).solutions, ∀ x y, activeSpec Ts x → activeSpec Ts y →
    Feasible P x y (a x) (a y)

private theorem initial_preserves (Ts : List (ExplicitTable D)) :
    PreservesSolutions Ts (initial Ts (activeVariables Ts)) := by
  intro a ha x y hx hy
  apply mem_initial.mpr
  refine ⟨hx, hy, ?_, ?_⟩
  · by_cases e : x = y
    · subst y
      exact Or.inl rfl
    · exact Or.inr e
  · intro T hT hxi hyi
    have hrow := ((explicitTableInstance Ts).mem_solutions_iff a).mp ha _
      (List.mem_map.mpr ⟨T, hT, rfl⟩)
    exact ⟨_, hrow, rfl, rfl⟩

private theorem mem_sweep {Ts : List (ExplicitTable D)} {P : PairTable D}
    {x y : V} {a : D x} {b : D y} :
    Feasible (sweep (activeVariables Ts) P) x y a b ↔ Feasible P x y a b ∧
      ∀ z, activeSpec Ts z → ∃ c : D z, Feasible P x z a c ∧ Feasible P z y c b := by
  change ((⟨x, a⟩, ⟨y, b⟩) ∈ P.filter _) ↔ _
  rw [Finset.mem_filter]
  simp only [supported, mem_active, Feasible]

private theorem sweep_closed {m : Nat} (f : DomainOperations D m) (Ts : List (ExplicitTable D))
    {P : PairTable D} (hP : Closed f Ts P) :
    Closed f Ts (sweep (activeVariables Ts) P) := by
  classical
  intro x y hx hy a b hab
  apply mem_sweep.mpr
  refine ⟨hP x y hx hy a b (fun j => (mem_sweep.mp (hab j)).1), ?_⟩
  intro z hz
  have witnesses (j : Fin m) := (mem_sweep.mp (hab j)).2 z hz
  choose c hac hcb using witnesses
  exact ⟨f z c, hP x z hx hz a c hac, hP z y hz hy c b hcb⟩

private theorem sweep_preserves (Ts : List (ExplicitTable D)) {P : PairTable D}
    (hP : PreservesSolutions Ts P) : PreservesSolutions Ts (sweep (activeVariables Ts) P) := by
  intro a ha x y hx hy
  exact mem_sweep.mpr ⟨hP a ha x y hx hy, fun z hz =>
    ⟨a z, hP a ha x z hx hz, hP a ha z y hz hy⟩⟩

private theorem settle_spec (A : Finset V) (Inv : PairTable D → Prop)
    (step : ∀ P, Inv P → Inv (sweep A P)) (n : Nat) (P : PairTable D)
    (hn : P.card < n) (hP : Inv P) :
    let out := settle A n P
    sweep A out.1 = out.1 ∧ out.1 ⊆ P ∧ Inv out.1 ∧ out.2 ≤ n := by
  induction n generalizing P with
  | zero => omega
  | succ n ih =>
    have hsub : sweep A P ⊆ P := Finset.filter_subset _ _
    by_cases he : sweep A P = P
    · simp [settle, he, hP]
    · have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne hsub he)
      have hh := ih (sweep A P) (by omega) (step P hP)
      simpa only [settle, ite_eq_right he] using
        And.intro hh.1 ⟨hh.2.1.trans hsub, hh.2.2.1, Nat.succ_le_succ hh.2.2.2⟩

private theorem value_count_le (d : Nat) (hd : ∀ x, Fintype.card (D x) ≤ d) :
    valueCount V D ≤ Fintype.card V * d := by
  rw [valueCount, Fintype.card_sigma]
  calc
    (∑ x, Fintype.card (D x)) ≤ ∑ _x : V, d := Finset.sum_le_sum (fun x _ => hd x)
    _ = _ := by simp [Nat.mul_comm]

theorem propagate_correct : Spec.propagateSound (Recipe.propagate (D := D)) := by
  intro m f Ts _ hTs
  let A := activeVariables Ts
  let P := initial Ts A
  let Inv := fun Q => Closed f Ts Q ∧ PreservesSolutions Ts Q
  have hinv : Inv P := ⟨initial_closed f Ts hTs, initial_preserves Ts⟩
  have hstep (Q : PairTable D) (hQ : Inv Q) : Inv (sweep A Q) :=
    ⟨sweep_closed f Ts hQ.1, sweep_preserves Ts hQ.2⟩
  have hs := settle_spec A Inv hstep (P.card + 1) P (Nat.lt_succ_self _) hinv
  change Stable Ts (settle A (P.card + 1) P).1 ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨?_, hs.2.2.1.1, ?_, hs.2.2.1.2, ?_⟩
  · intro x y a b hp
    have hp' : Feasible (sweep A (settle A (P.card + 1) P).1) x y a b := hs.1.symm ▸ hp
    exact (mem_sweep.mp hp').2
  · intro x y a b hp
    exact mem_initial.mp (hs.2.1 hp)
  · intro d hd
    have hcard : P.card ≤ valueCount V D * valueCount V D := by
      simpa [valueCount, Fintype.card_prod] using Finset.card_le_univ P
    have hmul := Nat.mul_le_mul (value_count_le (D := D) d hd) (value_count_le (D := D) d hd)
    have hp := hcard.trans hmul
    exact hs.2.2.2.trans (Nat.succ_le_succ (by simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hp))

private theorem table_mem (I : TableInstance D) (i : I.Index) :
    I.table i ∈ I.constraints := List.mem_iff_get.mpr ⟨i, rfl⟩

private theorem active_of_scope {Ts : List (ExplicitTable D)} {T : Table D}
    (hT : T ∈ (explicitTableInstance Ts).constraints) {x : V} (hx : x ∈ T.scope) :
    activeSpec Ts x := by
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hT
  exact ⟨E, hE, hx⟩

private theorem starts_projects {Ts : List (ExplicitTable D)} {x y : V} {a : D x} {b : D y}
    (h : Starts Ts x y a b) {T : Table D} (hT : T ∈ (explicitTableInstance Ts).constraints)
    (hx : x ∈ T.scope) (hy : y ∈ T.scope) :
    T.binary ⟨x, hx⟩ ⟨y, hy⟩ a b := by
  obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hT
  exact h.2.2.2 E hE hx hy

private theorem propagates_along_walk {Ts : List (ExplicitTable D)} {P : PairTable D}
    (hstart : ∀ x y a b, Feasible P x y a b → Starts Ts x y a b) (hstable : Stable Ts P)
    {x y : V} (p : (explicitTableInstance Ts).Walk x y) {a : D x} {b : D y}
    (hp : Feasible P x y a b) : p.rel a b := by
  induction p with
  | nil => exact starts_diagonal (hstart _ _ _ _ hp)
  | @cons x z y e p ih =>
    have he := table_mem (explicitTableInstance Ts) e.index
    obtain ⟨c, hac, hcb⟩ := hstable x y a b hp z (active_of_scope he e.right)
    exact ⟨c, starts_projects (hstart x z a c hac) he e.left e.right, ih hcb⟩

private theorem caps_iff {A : Finset V} {P : PairTable D} {x : V} {a : D x} :
    a ∈ caps (allowed A P) x ↔ x ∉ A ∨ Feasible P x x a a := by
  change (⟨x, a⟩ : Value D) ∈ Finset.univ.filter _ ↔ _
  simp [Feasible]

private theorem certify_correct {Ts : List (ExplicitTable D)} {P : PairTable D}
    (hstart : ∀ x y a b, Feasible P x y a b → Starts Ts x y a b) (hstable : Stable Ts P)
    (hfull : allowed (activeVariables Ts) P = Finset.univ) :
    (explicitTableInstance Ts).CycleConsistent := by
  have hdiag (x : V) (hx : activeSpec Ts x) (a : D x) : Feasible P x x a a :=
    (caps_iff.mp (show a ∈ caps (allowed (activeVariables Ts) P) x by
      change (⟨x, a⟩ : Value D) ∈ allowed (activeVariables Ts) P
      rw [hfull]
      exact Finset.mem_univ _)).resolve_left (fun h => h (mem_active.mpr hx))
  constructor
  · intro k
    let T := (explicitTableInstance Ts).table k
    apply T.subdirect_iff.mpr
    intro i a
    have ht := table_mem (explicitTableInstance Ts) k
    have h := hdiag i.val (active_of_scope ht i.property) a
    obtain ⟨r, hr, ha, _⟩ := starts_projects (hstart _ _ _ _ h) ht i.property i.property
    exact ⟨r, hr, ha⟩
  · intro x p a
    cases p with
    | nil => rfl
    | cons e p =>
      have he := table_mem (explicitTableInstance Ts) e.index
      exact propagates_along_walk hstart hstable (.cons e p)
        (hdiag x (active_of_scope he e.left) a)

private theorem bad_input_unsolvable {Ts : List (ExplicitTable D)} (h : badInput Ts) :
    ¬ (explicitTableInstance Ts).Solvable := by
  rintro ⟨a, ha⟩
  rcases h with ⟨x, hx⟩ | ⟨T, hT, he⟩
  · have hi := Fintype.card_pos_iff.mpr (Nonempty.intro (a x))
    omega
  · have hr := ((explicitTableInstance Ts).mem_solutions_iff a).mp ha T.toTable
      (List.mem_map.mpr ⟨T, hT, rfl⟩)
    change (fun i : T.scope => a i.val) ∈ T.rows at hr
    rw [he] at hr
    exact Finset.notMem_empty _ hr

private theorem bad_pair_unsolvable {Ts : List (ExplicitTable D)} {P : PairTable D}
    (hpres : PreservesSolutions Ts P) (hbad : badPair (activeVariables Ts) P) :
    ¬ (explicitTableInstance Ts).Solvable := by
  rintro ⟨a, ha⟩
  obtain ⟨x, hx, y, hy, h⟩ := hbad
  exact h ⟨a x, a y, hpres a ha x y (mem_active.mp hx) (mem_active.mp hy)⟩

private theorem restrict_correct {m : Nat} (f : DomainOperations D m) (Ts : List (ExplicitTable D))
    {P : PairTable D} (hclosed : Closed f Ts P)
    (hstart : ∀ x y a b, Feasible P x y a b → Starts Ts x y a b)
    (hpres : PreservesSolutions Ts P) (hnin : ¬ badInput Ts)
    (hnpair : ¬ badPair (activeVariables Ts) P)
    (hproper : allowed (activeVariables Ts) P ≠ Finset.univ)
    (hTs : (explicitTableInstance Ts).Compatible (domainAlgebras f)) :
    Correct f Ts (.restrict (allowed (activeVariables Ts) P)) := by
  classical
  let I := explicitTableInstance Ts
  let U := caps (allowed (activeVariables Ts) P)
  have hc (x : V) : IsSubuniverse (domainAlgebras f x) (U x) := by
    intro σ a ha
    change f x a ∈ U x
    by_cases hx : x ∈ activeVariables Ts
    · have hdiag (j : Fin m) : Feasible P x x (a j) (a j) :=
        (caps_iff.mp (ha j)).resolve_left (fun hn => hn hx)
      exact caps_iff.mpr (Or.inr (hclosed x x (mem_active.mp hx) (mem_active.mp hx) a a hdiag))
    · exact caps_iff.mpr (Or.inl hx)
  refine ⟨?_, ?_, hc, ?_, I.cap_solutions_iff U, ?_⟩
  · by_contra! h
    apply hproper
    ext ⟨x, a⟩
    refine ⟨fun _ => Finset.mem_univ _, fun _ => ?_⟩
    change a ∈ caps (allowed (activeVariables Ts) P) x
    rw [h x]
    exact Set.mem_univ _
  · intro x
    by_cases hx : x ∈ activeVariables Ts
    · have hf : ∃ a b : D x, Feasible P x x a b := by
        by_contra he
        exact hnpair ⟨x, hx, x, hx, he⟩
      obtain ⟨a, b, hab⟩ := hf
      have he := starts_diagonal (hstart x x a b hab)
      exact ⟨a, caps_iff.mpr (Or.inr (he ▸ hab))⟩
    · have hn : Fintype.card (D x) ≠ 0 := fun h => hnin (Or.inl ⟨x, h⟩)
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hn)
      exact ⟨a, caps_iff.mpr (Or.inl hx)⟩
  · intro a ha x
    by_cases hx : x ∈ activeVariables Ts
    · exact caps_iff.mpr (Or.inr (hpres a ha x x (mem_active.mp hx) (mem_active.mp hx)))
    · exact caps_iff.mpr (Or.inl hx)
  · intro k
    have hk := table_mem (I.cap U) k
    change (I.cap U).table k ∈ I.constraints.map (fun T => T.cap U) at hk
    obtain ⟨T, hT, he⟩ := List.mem_map.mp hk
    exact he ▸ T.cap_compatible (domainAlgebras f) U hc (compatible_of_mem f Ts hTs hT)

theorem test_correct : Spec.testSound (Recipe.test (D := D)) := by
  intro m f Ts hf hTs
  have hp := propagate_correct (D := D) (f := f) Ts hf hTs
  let A := activeVariables Ts
  let P := (propagate Ts).1
  change Correct f Ts (if badInput Ts then .reject else
    if badPair A P then .reject else
      if allowed A P = Finset.univ then .certify else .restrict (allowed A P))
  split
  · next h => exact bad_input_unsolvable h
  · next hn =>
    split
    · next h => exact bad_pair_unsolvable hp.2.2.2.1 h
    · next hnp =>
      split
      · next h => exact certify_correct hp.2.2.1 hp.1 h
      · next h => exact restrict_correct f Ts hp.2.1 hp.2.2.1 hp.2.2.2.1 hn hnp h hTs

private theorem induced_table_exact (U : Finset (Value D)) (T : ExplicitTable D) :
    (inducedTable U T).toTable = T.toTable.cap (caps U) := by
  change Table.mk T.scope _ = Table.mk T.scope _
  congr 1
  ext a
  change a ∈ Finset.image _ (Finset.attach (T.rows.filter _)) ↔ (fun i => (a i).val) ∈ T.rows
  constructor
  · intro h
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp r.property).1
  · intro ha
    let r : ScopeTuple D T.scope := fun i => (a i).val
    have hr : r ∈ T.rows.filter (fun r => ∀ i, (⟨i.val, r i⟩ : Value D) ∈ U) :=
      Finset.mem_filter.mpr ⟨ha, fun i => (a i).property⟩
    exact Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_attach _ _, rfl⟩

theorem induced_exact : Spec.inducedExact (Recipe.induced (D := D)) := by
  intro allowed Ts
  change TableInstance.mk ((Ts.map (inducedTable allowed)).map ExplicitTable.toTable) =
    TableInstance.mk ((Ts.map ExplicitTable.toTable).map (fun T => T.cap (caps allowed)))
  simp only [List.map_map]
  congr 1
  exact List.map_congr_left fun T _ => induced_table_exact allowed T

namespace Measured

@[simp] private theorem atom_true (b : Bool) : (atom b).1 = true ↔ b = true := Iff.rfl

@[simp] private theorem both_true (p q : TableWork Bool) :
    (both p q).1 = true ↔ p.1 = true ∧ q.1 = true := by simp [both]

@[simp] private theorem either_true (p q : TableWork Bool) :
    (either p q).1 = true ↔ p.1 = true ∨ q.1 = true := by simp [either]

@[simp] private theorem neg_true (p : TableWork Bool) :
    (neg p).1 = true ↔ ¬ p.1 = true := by simp [neg]

@[simp] private theorem anyFinset_true (s : Finset α) (p : α → TableWork Bool) :
    (anyFinset s p).1 = true ↔ ∃ a ∈ s, (p a).1 = true := by
  simp only [anyFinset, decide_eq_true_eq, exists_prop]
  constructor
  · rintro ⟨_, h, ht⟩
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp h
    exact ⟨a, ha, ht⟩
  · rintro ⟨a, ha, ht⟩
    exact ⟨p a, Multiset.mem_map.mpr ⟨a, ha, rfl⟩, ht⟩

@[simp] private theorem allFinset_true (s : Finset α) (p : α → TableWork Bool) :
    (allFinset s p).1 = true ↔ ∀ a ∈ s, (p a).1 = true := by
  simp only [allFinset, decide_eq_true_eq]
  constructor
  · intro h a ha
    exact h _ (Multiset.mem_map.mpr ⟨a, ha, rfl⟩)
  · intro h b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact h a ha

@[simp] private theorem anyList_true (s : List α) (p : α → TableWork Bool) :
    (anyList s p).1 = true ↔ ∃ a ∈ s, (p a).1 = true := by
  simp [anyList, List.any_eq_true]

@[simp] private theorem allList_true (s : List α) (p : α → TableWork Bool) :
    (allList s p).1 = true ↔ ∀ a ∈ s, (p a).1 = true := by
  simp [allList, List.all_eq_true]

@[simp] private theorem mem_filter_output (s : Finset α) (p : α → TableWork Bool) (a : α) :
    a ∈ (filter s p).1 ↔ a ∈ s ∧ (p a).1 = true :=
  Finset.mem_filter

@[simp] private theorem mem_true [DecidableEq α] (a : α) (s : Finset α) :
    (mem a s).1 = true ↔ a ∈ s := observed_mem a s

private theorem active_result (Ts : List (ExplicitTable D)) :
    (active (Recipe.realTables Ts)).1 = Recipe.activeVariables Ts := by
  ext x
  simp [active, Recipe.activeVariables]

private theorem projection_true (T : ExplicitTable D) (p : Value D × Value D) :
    (pairProjection T p).1 = true ↔
      ∀ (hx : p.1.1 ∈ T.scope) (hy : p.2.1 ∈ T.scope),
        ∃ r ∈ T.rows, r ⟨p.1.1, hx⟩ = p.1.2 ∧ r ⟨p.2.1, hy⟩ = p.2.2 := by
  have he : (mem p.1.1 T.scope).1 = true ∧ (mem p.2.1 T.scope).1 = true ↔
      p.1.1 ∈ T.scope ∧ p.2.1 ∈ T.scope :=
    and_congr (mem_true _ _) (mem_true _ _)
  by_cases h : p.1.1 ∈ T.scope ∧ p.2.1 ∈ T.scope
  · simp only [pairProjection, dite_eq_left (he.mpr h), anyFinset_true, both_true, atom_true,
      decide_eq_true_eq]
    exact ⟨fun hr _ _ => hr, fun hr => hr h.1 h.2⟩
  · simp only [pairProjection, dite_eq_right (he.not.mpr h), true_iff]
    exact fun hx hy => (h ⟨hx, hy⟩).elim

private theorem start_result (Ts : List (ExplicitTable D)) (A : Finset V) :
    (start (Recipe.realTables Ts) A).1 = Recipe.initial Ts A := by
  ext p
  simp only [start, mem_filter_output, Finset.mem_univ, true_and, both_true, mem_true,
    either_true, atom_true, decide_eq_true_eq, allList_true, projection_true,
    Recipe.initial, Finset.mem_filter, and_assoc]

private theorem sweep_result (A : Finset V) (P : PairTable D) :
    (Measured.sweep A P).1 = Recipe.sweep A P := by
  ext p
  simp [Measured.sweep, Recipe.sweep, support, supported]

private theorem settle_result (A : Finset V) (n : Nat) (P : PairTable D) :
    (Measured.settle A n P).1 = Recipe.settle A n P := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    have hQ := sweep_result A P
    have hsub : Recipe.sweep A P ⊆ P := Finset.filter_subset _ _
    have he : (Measured.sweep A P).1.card = P.card ↔ Recipe.sweep A P = P := by
      rw [hQ]
      exact ⟨fun h => Finset.eq_of_subset_of_card_le hsub h.ge, congrArg Finset.card⟩
    by_cases h : Recipe.sweep A P = P
    · simp [Measured.settle, Recipe.settle, h, he.mpr h]
    · simp only [Measured.settle, Recipe.settle, ite_eq_right h, ite_eq_right (he.not.mpr h)]
      rw [hQ, ih]

private theorem invalid_true (Ts : List (ExplicitTable D)) :
    (invalid Ts).1 = true ↔ badInput Ts := by simp [invalid, badInput]

private theorem emptyPair_true (A : Finset V) (P : PairTable D) :
    (emptyPair A P).1 = true ↔ badPair A P := by simp [emptyPair, badPair]

private theorem keep_result (A : Finset V) (P : PairTable D) :
    (keep A P).1 = allowed A P := by
  ext p
  simp [keep, allowed]

private theorem test_result (Ts : List (ExplicitTable D)) :
    (Measured.test Ts).1 = Recipe.test Ts := by
  simp only [Measured.test, Recipe.test, invalid_true]
  split
  · rfl
  · simp only [active_result, start_result, settle_result, emptyPair_true, Recipe.propagate]
    split
    · next h => simp only [h, ite_true]
    · next h =>
      simp only [h, ite_false, keep_result]
      have hu (U : Finset (Value D)) : U.card = Fintype.card (Value D) ↔ U = Finset.univ :=
        ⟨Finset.eq_univ_of_card U, fun e => e ▸ Finset.card_univ⟩
      simp only [hu]
      split <;> simp_all only [ite_eq_left, ite_false]

private theorem collapse_result (T : OrderedTable D) :
    (Measured.collapse T).1 = Recipe.collapse T := by
  change ExplicitTable.mk (collapseScope T) _ = ExplicitTable.mk (collapseScope T) _
  congr 1
  ext r
  change _ ↔ r ∈ (Recipe.collapse T).rows
  rw [mem_collapse]
  simp only [mem_filter_output, anyFinset_true, allFinset_true, Finset.mem_univ, true_and,
    tupleEq, atom_true, decide_eq_true_eq]
  exact ⟨fun ⟨s, hs, h⟩ => (funext (fun i => h i trivial)).symm ▸ hs,
    fun h => ⟨_, h, fun _ _ => rfl⟩⟩

private theorem sum_set_bound (s : Finset α) (p : α → Nat) (k : Nat)
    (h : ∀ a ∈ s, p a ≤ k) : (s.val.map p).sum ≤ s.card * k := by
  change (∑ a ∈ s, p a) ≤ _
  calc
    _ ≤ ∑ _a ∈ s, k := Finset.sum_le_sum h
    _ = _ := by simp [Nat.mul_comm]

private theorem sum_list_bound (s : List α) (p : α → Nat) (k : Nat)
    (h : ∀ a ∈ s, p a ≤ k) : (s.map p).sum ≤ s.length * k := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha := h a List.mem_cons_self
    have hs := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem scan_arithmetic {L n W c i j : Nat} (hL : 1 ≤ L) (hn : n ≤ L^i)
    (hW : W ≤ n * (c * L^j)) :
    W + 5*n + 1 ≤ (c+6) * L^(i+j) := by
  have hi := Nat.pow_le_pow_right hL (Nat.le_add_right i j)
  have h1 : 1 ≤ L^(i+j) := Nat.one_le_pow _ _ hL
  calc
    _ ≤ L^i * (c * L^j) + 5*L^(i+j) + 1 := by
      exact Nat.add_le_add_right
        (Nat.add_le_add (hW.trans (Nat.mul_le_mul_right _ hn))
          (Nat.mul_le_mul_left _ (hn.trans hi))) 1
    _ = c*L^(i+j) + 5*L^(i+j) + 1 := by rw [pow_add]; ring
    _ ≤ _ := by rw [Nat.add_mul, show 6 * L^(i+j) = 5 * L^(i+j) + L^(i+j) by ring]; omega

private theorem anyFinset_pow {L c i j : Nat} {s : Finset α} {p : α → TableWork Bool}
    (hL : 1 ≤ L) (hs : s.card ≤ L^i) (hp : ∀ a ∈ s, (p a).2 ≤ c * L^j) :
    (anyFinset s p).2 ≤ (c+6) * L^(i+j) := by
  simp only [anyFinset, Multiset.map_map, Function.comp_def]
  exact scan_arithmetic hL hs (sum_set_bound s _ _ hp)

private theorem allFinset_pow {L c i j : Nat} {s : Finset α} {p : α → TableWork Bool}
    (hL : 1 ≤ L) (hs : s.card ≤ L^i) (hp : ∀ a ∈ s, (p a).2 ≤ c * L^j) :
    (allFinset s p).2 ≤ (c+6) * L^(i+j) :=
  anyFinset_pow hL hs hp

private theorem anyList_pow {L c i j : Nat} {s : List α} {p : α → TableWork Bool}
    (hL : 1 ≤ L) (hs : s.length ≤ L^i) (hp : ∀ a ∈ s, (p a).2 ≤ c * L^j) :
    (anyList s p).2 ≤ (c+6) * L^(i+j) := by
  simp only [anyList, List.map_map, Function.comp_def]
  exact scan_arithmetic hL hs (sum_list_bound s _ _ hp)

private theorem allList_pow {L c i j : Nat} {s : List α} {p : α → TableWork Bool}
    (hL : 1 ≤ L) (hs : s.length ≤ L^i) (hp : ∀ a ∈ s, (p a).2 ≤ c * L^j) :
    (allList s p).2 ≤ (c+6) * L^(i+j) :=
  anyList_pow hL hs hp

private theorem filter_pow {L c i j : Nat} {s : Finset α} {p : α → TableWork Bool}
    (hL : 1 ≤ L) (hs : s.card ≤ L^i) (hp : ∀ a ∈ s, (p a).2 ≤ c * L^j) :
    (filter s p).2 ≤ (2*c+6) * L^(i+j) := by
  unfold filter
  apply scan_arithmetic hL hs
  calc
    _ ≤ 2 * (s.card * (c * L^j)) := Nat.mul_le_mul_left _ (sum_set_bound s _ _ hp)
    _ = _ := by ring

private theorem mem_pow [DecidableEq α] {L i : Nat} {s : Finset α}
    (hL : 1 ≤ L) (hs : s.card ≤ L^i) (a : α) : (mem a s).2 ≤ 7 * L^i := by
  unfold mem
  simpa using (anyFinset_pow (p := fun b => atom (decide (a = b))) (c := 1) (j := 0)
    hL hs (fun _ _ => by simp [atom]))

private theorem domain_card_le_value_count (x : V) : Fintype.card (D x) ≤ valueCount V D := by
  rw [valueCount, Fintype.card_sigma]
  exact Finset.single_le_sum (f := fun x => Fintype.card (D x))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

private theorem pair_card_le {L : Nat} (hQ : valueCount V D ≤ L) (P : PairTable D) :
    P.card ≤ L^2 := by
  have hP : P.card ≤ valueCount V D * valueCount V D := by
    simpa [valueCount, Fintype.card_prod] using Finset.card_le_univ P
  exact hP.trans (by simpa [pow_two] using Nat.mul_le_mul hQ hQ)

private theorem sweep_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (hq : valueCount V D ≤ L) (A : Finset V) (P : PairTable D) :
    (Measured.sweep A P).2 ≤ 60 * L^6 := by
  have hA : A.card ≤ L^1 := by simpa using (Finset.card_le_univ A).trans hn
  have hP := pair_card_le hq P
  have hs : ∀ p, (support A P p).2 ≤ 27 * L^4 := by
    intro p
    apply allFinset_pow (c := 21) (i := 1) (j := 3) hL hA
    intro z _
    have hz : (Finset.univ : Finset (D z)).card ≤ L^1 := by
      simpa using (domain_card_le_value_count z).trans hq
    apply anyFinset_pow (c := 15) (i := 1) (j := 2) hL hz
    intro c _
    have hl := mem_pow hL hP (p.1, ⟨z, c⟩)
    have hr := mem_pow hL hP (⟨z, c⟩, p.2)
    have h1 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
    change _ + _ + 1 ≤ 15 * L^2
    omega
  exact filter_pow (c := 27) (i := 2) (j := 4) hL hP (fun p _ => hs p)

theorem sweep_work (A : Finset V) (P : PairTable D) :
    (Measured.sweep A P).1 = Recipe.sweep A P ∧
    (Measured.sweep A P).2 ≤ 100 * (1 + Fintype.card V + valueCount V D)^6 := by
  refine ⟨sweep_result A P, ?_⟩
  have hs := sweep_pow (L := 1 + Fintype.card V + valueCount V D)
    (by omega) (by omega) (by omega) A P
  exact hs.trans (Nat.mul_le_mul_right _ (by decide))

private theorem settle_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (hq : valueCount V D ≤ L) (A : Finset V) (k : Nat) (P : PairTable D) :
    (Measured.settle A k P).2 ≤ k * (64 * L^6) := by
  induction k generalizing P with
  | zero => simp [Measured.settle]
  | succ k ih =>
    have hs := sweep_pow hL hn hq A P
    have hP := (pair_card_le hq P).trans (Nat.pow_le_pow_right hL (by decide : 2 ≤ 6))
    have h1 : 1 ≤ L^6 := Nat.one_le_pow _ _ hL
    have hQ := (pair_card_le hq (Measured.sweep A P).1).trans
      (Nat.pow_le_pow_right hL (by decide : 2 ≤ 6))
    have hstep : (Measured.sweep A P).2 + (Measured.sweep A P).1.card + P.card + 2 ≤
        64 * L^6 := by omega
    have hi := ih (Measured.sweep A P).1
    simp only [Measured.settle, Nat.add_mul, Nat.one_mul]
    calc
      _ ≤ (Measured.sweep A P).2 + (Measured.sweep A P).1.card + P.card + 2 +
          (Measured.settle A k (Measured.sweep A P).1).2 := by split <;> omega
      _ ≤ _ := by omega

private theorem active_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (Ts : List (ExplicitTable D)) (ht : Ts.length ≤ L) (hs : ∀ T ∈ Ts, T.scope.card ≤ L) :
    (active Ts).2 ≤ 32 * L^3 := by
  apply filter_pow (c := 13) (i := 1) (j := 2) hL (by simpa using hn)
  intro x _
  apply anyList_pow (c := 7) (i := 1) (j := 1) hL (by simpa using ht)
  intro T hT
  exact mem_pow hL (by simpa using hs T hT) x

private theorem projection_pow {L : Nat} (hL : 1 ≤ L) (T : ExplicitTable D)
    (hs : T.scope.card ≤ L) (hr : T.rows.card ≤ L) (p : Value D × Value D) :
    (pairProjection T p).2 ≤ 26 * L := by
  have hs' : T.scope.card ≤ L^1 := by simpa using hs
  have hl := mem_pow hL hs' p.1.1
  have hright := mem_pow hL hs' p.2.1
  simp only [pow_one] at hl hright
  simp only [pairProjection]
  split
  · next h =>
    let hx := (observed_mem p.1.1 T.scope).mp h.1
    let hy := (observed_mem p.2.1 T.scope).mp h.2
    let score := fun r : ScopeTuple D T.scope =>
      both (atom (decide (r ⟨p.1.1, hx⟩ = p.1.2))) (atom (decide (r ⟨p.2.1, hy⟩ = p.2.2)))
    have hw : (anyFinset T.rows score).2 ≤ 9 * L := by
      simpa using anyFinset_pow (p := score) (c := 3) (i := 1) (j := 0) hL (by simpa using hr)
        (by simp [score, both, atom])
    change (mem p.1.1 T.scope).2 + (mem p.2.1 T.scope).2 + 2 +
      (anyFinset T.rows score).2 + 1 ≤ _
    omega
  · change (mem p.1.1 T.scope).2 + (mem p.2.1 T.scope).2 + 2 + 1 ≤ _
    omega

private theorem start_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (hq : valueCount V D ≤ L) (Ts : List (ExplicitTable D)) (A : Finset V)
    (ht : Ts.length ≤ L) (hs : ∀ T ∈ Ts, T.scope.card ≤ L)
    (hr : ∀ T ∈ Ts, T.rows.card ≤ L) : (start Ts A).2 ≤ 110 * L^4 := by
  apply filter_pow (c := 52) (i := 2) (j := 2) hL (pair_card_le hq Finset.univ)
  intro p _
  have hA : A.card ≤ L^1 := by simpa using (Finset.card_le_univ A).trans hn
  have hl := mem_pow hL hA p.1.1
  have hr' := mem_pow hL hA p.2.1
  have hT := allList_pow (c := 26) (i := 1) (j := 1) hL
    (s := Ts) (p := fun T => pairProjection T p) (by simpa using ht)
    (fun T hT => by simpa using projection_pow hL T (hs T hT) (hr T hT) p)
  have hle : L ≤ L^2 := by simpa using Nat.pow_le_pow_right hL (by decide : 1 ≤ 2)
  have h1 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  simp only [pow_one] at hl hr'
  simp only [show (1 : Nat) + 1 = 2 by decide] at hT
  change (mem p.1.1 A).2 + (mem p.2.1 A).2 + 1 +
      (3 + (allList Ts (fun T => pairProjection T p)).2 + 1) + 1 ≤ _
  omega

private theorem invalid_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (hq : valueCount V D ≤ L) (Ts : List (ExplicitTable D)) (ht : Ts.length ≤ L)
    (hr : ∀ T ∈ Ts, T.rows.card ≤ L) : (invalid Ts).2 ≤ 17 * L^2 := by
  have h1 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
  have hd := anyFinset_pow (c := 2) (i := 1) (j := 1) hL (s := Finset.univ)
    (p := fun x => (decide (Fintype.card (D x) = 0), 1 + Fintype.card (D x))) (by simpa using hn)
    (fun x _ => by
      have hc := (domain_card_le_value_count x).trans hq
      simp only [pow_one]
      omega)
  have hT := anyList_pow (c := 2) (i := 1) (j := 1) hL (s := Ts)
    (p := fun T => (decide (T.rows = ∅), 1 + T.rows.card)) (by simpa using ht)
    (fun T hT => by
      have hc := hr T hT
      simp only [pow_one]
      omega)
  simp only [show (1 : Nat) + 1 = 2 by decide] at hd hT
  change _ + _ + 1 ≤ _
  omega

set_option maxHeartbeats 800000 in
private theorem empty_pair_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (hq : valueCount V D ≤ L) (A : Finset V) (P : PairTable D) :
    (emptyPair A P).2 ≤ 32 * L^6 := by
  have hA : A.card ≤ L^1 := by simpa using (Finset.card_le_univ A).trans hn
  have hD (x : V) : (Finset.univ : Finset (D x)).card ≤ L^1 := by
    simpa using (domain_card_le_value_count x).trans hq
  apply anyFinset_pow (c := 26) (i := 1) (j := 5) hL hA
  intro x _
  apply anyFinset_pow (c := 20) (i := 1) (j := 4) hL hA
  intro y _
  have hp := anyFinset_pow (c := 13) (i := 1) (j := 3) hL (hD x)
    (p := fun a => anyFinset Finset.univ (fun b : D y => mem (⟨x, a⟩, ⟨y, b⟩) P))
    (fun a _ => anyFinset_pow (c := 7) (i := 1) (j := 2) hL (hD y)
      (fun b _ => mem_pow hL (pair_card_le hq P) (⟨x, a⟩, ⟨y, b⟩)))
  have h1 : 1 ≤ L^4 := Nat.one_le_pow _ _ hL
  simp only [show (1 : Nat) + 3 = 4 by decide] at hp
  change _ + 1 ≤ _
  omega

private theorem keep_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (hq : valueCount V D ≤ L) (A : Finset V) (P : PairTable D) :
    (keep A P).2 ≤ 38 * L^3 := by
  apply filter_pow (c := 16) (i := 1) (j := 2) hL
  · simpa [valueCount] using hq
  · intro p _
    have hA : A.card ≤ L^1 := by simpa using (Finset.card_le_univ A).trans hn
    have ha := mem_pow hL hA p.1
    have hp := mem_pow hL (pair_card_le hq P) (p, p)
    have hle : L ≤ L^2 := by simpa using Nat.pow_le_pow_right hL (by decide : 1 ≤ 2)
    have h1 : 1 ≤ L^2 := Nat.one_le_pow _ _ hL
    simp only [pow_one] at ha
    change _ + 1 + _ + 1 ≤ _
    omega

private theorem length_le_sum_weights (xs : List α) (weight : α → Nat)
    (h : ∀ x ∈ xs, 1 ≤ weight x) : xs.length ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hl := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem weight_le_sum_weights (xs : List α) (weight : α → Nat) (a : α)
    (h : a ∈ xs) : weight a ≤ (xs.map weight).sum := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with h | h
    · subst b
      omega
    · have hh := ih h
      omega

private theorem test_pow {L : Nat} (hL : 1 ≤ L) (hn : Fintype.card V ≤ L)
    (hq : valueCount V D ≤ L) (Ts : List (ExplicitTable D))
    (ht : Ts.length ≤ L) (hs : ∀ T ∈ Ts, T.scope.card ≤ L) (hr : ∀ T ∈ Ts, T.rows.card ≤ L) :
    (Measured.test Ts).2 ≤ 375 * L^8 := by
  let R := Recipe.realTables Ts
  let A := active R
  let P := start R A.1
  let result := Measured.settle A.1 (P.1.card + 1) P.1
  have hRt (T : ExplicitTable D) (hT : T ∈ R) : T ∈ Ts := (List.mem_filter.mp hT).1
  have hR : R.length ≤ L := List.length_filter_le _ _ |>.trans ht
  have hi := invalid_pow hL hn hq Ts ht hr
  have ha := active_pow hL hn R hR (fun T hT => hs T (hRt T hT))
  have hp := start_pow hL hn hq R A.1 hR (fun T hT => hs T (hRt T hT))
    (fun T hT => hr T (hRt T hT))
  have hc := pair_card_le hq P.1
  have h1 (e : Nat) : 1 ≤ L^e := Nat.one_le_pow _ _ hL
  have hmono (i : Nat) (h : i ≤ 8) : L^i ≤ L^8 := Nat.pow_le_pow_right hL h
  have hscale (c i : Nat) (h : i ≤ 8) : c * L^i ≤ c * L^8 :=
    Nat.mul_le_mul_left _ (hmono i h)
  have hsatur : result.2 ≤ 128 * L^8 := by
    calc
      _ ≤ (P.1.card + 1) * (64 * L^6) := settle_pow hL hn hq A.1 _ _
      _ ≤ (2 * L^2) * (64 * L^6) := Nat.mul_le_mul_right _ (by have := h1 2; omega)
      _ = _ := by ring
  have he := empty_pair_pow hL hn hq A.1 result.1.1
  have hu := keep_pow hL hn hq A.1 result.1.1
  have hi' := hi.trans (hscale _ _ (by decide))
  have ha' : A.2 ≤ 32 * L^8 := ha.trans (hscale _ _ (by decide))
  have hp' : P.2 ≤ 110 * L^8 := hp.trans (hscale _ _ (by decide))
  have he' := he.trans (hscale _ _ (by decide))
  have hu' := hu.trans (hscale _ _ (by decide))
  have hc' := hc.trans (hmono _ (by decide))
  have hlength : L ≤ L^8 := by simpa using hmono 1 (by decide)
  have hOne := h1 8
  let base := (invalid Ts).2 + 2 * (Ts.length + 1) + A.2 + P.2 + (1 + P.1.card) +
    result.2 + (emptyPair A.1 result.1.1).2 + 3
  have hbase : base ≤ 375 * L^8 := by
    change (invalid Ts).2 + 2 * (Ts.length + 1) + A.2 + P.2 + (1 + P.1.card) +
      result.2 + (emptyPair A.1 result.1.1).2 + 3 ≤ _
    omega
  have hfull : base + (keep A.1 result.1.1).2 + 2 * (1 + valueCount V D) ≤ 375 * L^8 := by
    change (invalid Ts).2 + 2 * (Ts.length + 1) + A.2 + P.2 + (1 + P.1.card) +
      result.2 + (emptyPair A.1 result.1.1).2 + 3 + (keep A.1 result.1.1).2 +
        2 * (1 + valueCount V D) ≤ _
    omega
  change (if (invalid Ts).1 = true then (.reject, (invalid Ts).2 + 1)
    else if (emptyPair A.1 result.1.1).1 = true then (.reject, base)
    else (if (keep A.1 result.1.1).1.card = Fintype.card (Value D) then .certify
      else .restrict (keep A.1 result.1.1).1,
      base + (keep A.1 result.1.1).2 + 2 * (1 + valueCount V D)) : TableWork (Outcome D)).2 ≤ _
  split
  · change (invalid Ts).2 + 1 ≤ _
    omega
  · split
    · exact hbase
    · exact hfull

theorem measured_test (Ts : List (ExplicitTable D)) :
    (Measured.test Ts).1 = Recipe.test Ts ∧
    (Measured.test Ts).2 ≤ 1000 * (1 + inputSize V D Ts)^10 := by
  refine ⟨test_result Ts, ?_⟩
  let w := fun T : ExplicitTable D => 1 + T.scope.card + T.rows.card * (1 + T.scope.card)
  let L := 1 + inputSize V D Ts
  have hsum : (Ts.map w).sum ≤ L := by dsimp [L, inputSize, w]; omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hn : Fintype.card V ≤ L := by dsimp [L, inputSize]; omega
  have hq : valueCount V D ≤ L := by dsimp [L, inputSize]; omega
  have ht : Ts.length ≤ L :=
    (length_le_sum_weights Ts w (by intro T _; dsimp [w]; omega)).trans hsum
  have hW (T : ExplicitTable D) (hT : T ∈ Ts) : w T ≤ L :=
    (weight_le_sum_weights Ts w T hT).trans hsum
  have hs (T : ExplicitTable D) (hT : T ∈ Ts) : T.scope.card ≤ L := by
    have h := hW T hT
    dsimp [w] at h
    omega
  have hr (T : ExplicitTable D) (hT : T ∈ Ts) : T.rows.card ≤ L := by
    have h := hW T hT
    dsimp [w] at h
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  exact (test_pow hL hn hq Ts ht hs hr).trans
    (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right hL (by decide)))

private theorem enumeration_space_le (d : Nat) (hd : ∀ x, Fintype.card (D x) ≤ d)
    (T : OrderedTable D) : enumerationSpace T ≤ (d + 1)^T.arity := by
  calc
    enumerationSpace T ≤ ∏ _i : Fin T.arity, (d+1) :=
      Finset.prod_le_prod (fun i _ => by have := hd (T.scope i); omega)
    _ = _ := by simp

private theorem collapse_pow {L : Nat} (hL : 1 ≤ L) (T : OrderedTable D)
    (ha : 1 + T.arity ≤ L) (hr : T.rows.card ≤ L)
    (hn : Fintype.card (ScopeTuple D (collapseScope T)) ≤ L)
    (henum : enumerationSpace T ≤ L) :
    (Measured.collapse T).2 ≤ 42 * L^3 := by
  have hw : (filter (Finset.univ : Finset (ScopeTuple D (collapseScope T)))
      (fun r => anyFinset T.rows (fun s => tupleEq T (Recipe.expand T r) s))).2 ≤ 32 * L^3 := by
    apply filter_pow (c := 13) (i := 1) (j := 2) hL (by simpa using hn)
    intro r _
    apply anyFinset_pow (c := 7) (i := 1) (j := 1) hL (by simpa using hr)
    intro s _
    exact allFinset_pow (c := 1) (i := 1) (j := 0) hL (by
      simp only [Finset.card_univ, Fintype.card_fin, pow_one]
      omega) (by simp [atom])
  have hsquare : (1 + T.arity)^2 ≤ L^2 := Nat.pow_le_pow_left ha _
  have h : 10 * (1 + T.arity)^2 * enumerationSpace T ≤ 10 * L^3 := by
    calc
      _ ≤ 10 * L^2 * L := Nat.mul_le_mul (Nat.mul_le_mul_left 10 hsquare) henum
      _ = _ := by ring
  change _ + 10 * (1 + T.arity)^2 * enumerationSpace T ≤ _
  omega

private theorem sum_map_scale_le (xs : List α) (p q : α → Nat) (k : Nat)
    (h : ∀ a ∈ xs, p a ≤ k * q a) : (xs.map p).sum ≤ k * (xs.map q).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := h a List.mem_cons_self
    have hh := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using Nat.add_le_add ha hh

private theorem normalized_size (Ts : List (OrderedTable D)) (d k : Nat)
    (hd : ∀ x, Fintype.card (D x) ≤ d) (hk : ∀ T ∈ Ts, T.arity ≤ k) :
    1 + inputSize V D (Ts.map Recipe.collapse) ≤
      (1 + k + (d+1)^k) * (1 + orderedInputSize V D Ts) := by
  let K := 1 + k + (d+1)^k
  let w := fun T : OrderedTable D => 1 + T.arity + T.rows.card * (1 + T.arity)
  let w' := fun T : OrderedTable D =>
    1 + (Recipe.collapse T).scope.card +
      (Recipe.collapse T).rows.card * (1 + (Recipe.collapse T).scope.card)
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hw : (Ts.map w').sum ≤ K * (Ts.map w).sum := by
    apply sum_map_scale_le
    intro T hT
    obtain ⟨hs, hc⟩ := collapse_size (D := D) d hd T
    have hrows := (Finset.card_le_univ (Recipe.collapse T).rows).trans
      (hc.trans (Nat.pow_le_pow_right (by omega) (hk T hT)))
    have hkc : (Recipe.collapse T).rows.card + 1 ≤ K := by dsimp [K]; omega
    have hrs : 1 + (Recipe.collapse T).scope.card ≤ w T := by dsimp [w]; omega
    calc
      w' T = ((Recipe.collapse T).rows.card + 1) * (1 + (Recipe.collapse T).scope.card) := by
        dsimp [w']; ring
      _ ≤ K * w T := Nat.mul_le_mul hkc hrs
  simp only [inputSize, orderedInputSize, List.map_map, Function.comp_def]
  change 1 + (Fintype.card V + valueCount V D + (Ts.map w').sum) ≤
    K * (1 + (Fintype.card V + valueCount V D + (Ts.map w).sum))
  calc
    _ ≤ K + (K * Fintype.card V + K * valueCount V D + K * (Ts.map w).sum) :=
      Nat.add_le_add hK (Nat.add_le_add
        (Nat.add_le_add (by simpa using Nat.mul_le_mul_right (Fintype.card V) hK)
          (by simpa using Nat.mul_le_mul_right (valueCount V D) hK)) hw)
    _ = _ := by ring

private theorem ordered_work (Ts : List (OrderedTable D)) (d k : Nat)
    (hd : ∀ x, Fintype.card (D x) ≤ d) (hk : ∀ T ∈ Ts, T.arity ≤ k) :
    (orderedTest Ts).2 ≤
      10000 * (1 + k + (d+1)^k)^12 * (1 + orderedInputSize V D Ts)^10 := by
  let K := 1 + k + (d+1)^k
  let L := 1 + orderedInputSize V D Ts
  let B := K * L
  let w := fun T : OrderedTable D => 1 + T.arity + T.rows.card * (1 + T.arity)
  have hK : 1 ≤ K := by dsimp [K]; omega
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hKB : K ≤ B := by simpa [B] using Nat.mul_le_mul_left K hL
  have hLB : L ≤ B := by simpa [B] using Nat.mul_le_mul_right L hK
  have hB := hK.trans hKB
  have hsize : 1 + inputSize V D (Ts.map Recipe.collapse) ≤ B := normalized_size Ts d k hd hk
  have hsum : (Ts.map w).sum ≤ L := by dsimp [L, orderedInputSize, w]; omega
  have hlen : Ts.length ≤ B :=
    (length_le_sum_weights Ts w (by intro T _; dsimp [w]; omega)).trans (hsum.trans hLB)
  have hcandidate (T : OrderedTable D) (hT : T ∈ Ts) : (d+1)^T.arity ≤ B :=
    (Nat.pow_le_pow_right (n := d+1) (by omega) (hk T hT)).trans
      ((show (d+1)^k ≤ K from by dsimp [K]; omega).trans hKB)
  have hcollapse (T : OrderedTable D) (hT : T ∈ Ts) : (Measured.collapse T).2 ≤ 42 * B^3 := by
    apply collapse_pow hB T
    · have h := hk T hT
      exact (show 1 + T.arity ≤ K from by dsimp [K]; omega).trans hKB
    · have hw := (weight_le_sum_weights Ts w T hT).trans (hsum.trans hLB)
      dsimp [w] at hw
      rw [Nat.mul_add, Nat.mul_one] at hw
      omega
    · exact (collapse_size (D := D) d hd T).2.trans (hcandidate T hT)
    · exact (enumeration_space_le d hd T).trans (hcandidate T hT)
  have hcollapseSum : (Ts.map (fun T => (Measured.collapse T).2)).sum ≤ 42 * B^4 := by
    calc
      _ ≤ Ts.length * (42 * B^3) := sum_list_bound Ts _ _ hcollapse
      _ ≤ B * (42 * B^3) := Nat.mul_le_mul_right _ hlen
      _ = _ := by ring
  have htest := (measured_test (Ts.map Recipe.collapse)).2.trans
    (Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hsize _))
  have hpow (i : Nat) (hi : i ≤ 10) : B^i ≤ B^10 := Nat.pow_le_pow_right hB hi
  have h4 := Nat.mul_le_mul_left 42 (hpow 4 (by decide))
  have hlen10 := hlen.trans (show B ≤ B^10 from by simpa using hpow 1 (by decide))
  have h1 : 1 ≤ B^10 := Nat.one_le_pow _ _ hB
  have hfinal : (orderedTest Ts).2 ≤ 1050 * B^10 := by
    simp only [orderedTest, List.map_map, Function.comp_def, collapse_result]
    change (Measured.test (Ts.map Recipe.collapse)).2 +
      (Ts.map (fun T => (Measured.collapse T).2)).sum + 5 * Ts.length + 1 ≤ _
    omega
  calc
    _ ≤ 1050 * B^10 := hfinal
    _ = 1050 * K^10 * L^10 := by simp [B, mul_pow, Nat.mul_assoc]
    _ ≤ 10000 * K^12 * L^10 := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
        (Nat.pow_le_pow_right hK (by decide)))

private theorem ordered_result (Ts : List (OrderedTable D)) :
    (orderedTest Ts).1 = Recipe.test (Ts.map Recipe.collapse) := by
  simp only [orderedTest, List.map_map, Function.comp_def, collapse_result, test_result]

end Measured

open Measured in
theorem ordered_test : Spec.orderedTestExpected.{v, u} := by
  intro V D _ _ _ _ Ts
  let normalized := Ts.map Recipe.collapse
  let I := explicitTableInstance normalized
  change (∀ a : ∀ x, D x, a ∈ I.solutions ↔ ∀ T ∈ Ts, T.Holds a) ∧ _ ∧ _
  refine ⟨?_, ?_, Measured.ordered_work Ts⟩
  · intro a
    rw [I.mem_solutions_iff]
    constructor
    · intro h T hT
      have he : Recipe.collapse T ∈ normalized := List.mem_map.mpr ⟨T, hT, rfl⟩
      exact collapse_holds_and_compatible.1 T a |>.mp
        (h _ (List.mem_map.mpr ⟨_, he, rfl⟩))
    · intro h _ hTable
      obtain ⟨E, hNormalized, rfl⟩ := List.mem_map.mp hTable
      obtain ⟨T, hT, rfl⟩ := (List.mem_map (f := Recipe.collapse)).mp hNormalized
      exact (collapse_holds_and_compatible.1 T a).mpr (h T hT)
  · intro m f hf hTs
    have hcomp : I.Compatible (domainAlgebras f) := by
      intro i
      obtain ⟨E, hE, he⟩ := List.mem_map.mp (table_mem I i)
      obtain ⟨T, hT, rfl⟩ := (List.mem_map (f := Recipe.collapse)).mp hE
      exact he ▸ collapse_holds_and_compatible.2 f T (hTs T hT)
    rw [Measured.ordered_result]
    exact test_correct f normalized hf hcomp

end TopicsUA.CSP.PairPropagation
