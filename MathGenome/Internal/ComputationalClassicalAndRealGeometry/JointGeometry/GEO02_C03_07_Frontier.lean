import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_07_Frontier
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Lemmas

namespace JointGeometry.FGLM.Frontier

open JointGeometry.GEO02
open Specs.GEO02.FGLMDefs
open scoped BigOperators

open private value_zero value_add value_mul bind_value bind_cost tabulate_get tabulate_cost
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear

universe u v
variable {K : Type u} [Field K] {n D : ℕ} {E : EffectiveField K}
variable {order : MonomialOrder.{0,v} (Fin n)}

private theorem dot_value (row col : Vector (IncrementalLinear.Code E) D) (indices : List (Fin D)) :
    IncrementalLinear.value (dot row col indices).1 =
      (indices.map fun j => IncrementalLinear.value row[j] * IncrementalLinear.value col[j]).sum := by
  induction indices with
  | nil => simp [dot, value_zero]
  | cons j js ih => simp [dot, bind_value, value_add, value_mul, ih]

private theorem dot_cost (row col : Vector (IncrementalLinear.Code E) D) (indices : List (Fin D)) :
    (dot row col indices).2 = 2 * indices.length := by
  induction indices with
  | nil => rfl
  | cons j js ih =>
    simp only [dot, bind_cost, ih, List.length_cons]
    change 2 * js.length + (1 + 1) = 2 * (js.length + 1)
    omega

private theorem coded_cost (data : CodedInput E n D) {r : ℕ}
    (s : IncrementalLinear.State E D r) (source : VectorSource n r) :
    (codedColumn data s source).2 = sourceFieldOperationsValue D source := by
  cases source with
  | unit => rfl
  | multiple i p =>
    unfold codedColumn sourceFieldOperationsValue
    rw [tabulate_cost _ (2 * D) (fun j => by rw [dot_cost, List.length_finRange])]
    ring

private theorem coded_value (data : CodedInput E n D)
    {accepted : List (Accepted K n D)} {s : IncrementalLinear.State E D accepted.length}
    (hs : Linked accepted s) (source : VectorSource n accepted.length) :
    IncrementalLinear.vectorValue (codedColumn data s source).1 =
      sourceColumnValue (data.interpret order) accepted source := by
  cases source with
  | unit => rfl
  | multiple i p =>
    funext j
    change IncrementalLinear.value (IncrementalLinear.tabulate
      (fun k => dot (data.matrix i k) (s.columns p) (List.finRange D))).1[j] = _
    rw [tabulate_get, dot_value]
    change ((List.finRange D).map fun k => IncrementalLinear.vectorValue (data.matrix i j) k *
      IncrementalLinear.vectorValue (s.columns p) k).sum =
      (data.interpret order).multiplication i j ⬝ᵥ (accepted.get p).coordinates
    rw [hs.2 p]
    simp [List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_def,
      dotProduct, CodedInput.interpret]

/-- The executable version of a variable multiple uses the finite index set. -/
private def nextMonomial (a : Monomial n) (i : Fin n) : Monomial n where
  support := Finset.univ.filter fun j => a j + (if i = j then 1 else 0) ≠ 0
  toFun j := a j + (if i = j then 1 else 0)
  mem_support_toFun j := by simp

private theorem nextMonomial_eq (a : Monomial n) (i : Fin n) :
    nextMonomial a i = variableMultipleValue a i := by
  ext j
  simp [nextMonomial, variableMultipleValue, Finsupp.single_apply]

private theorem multiple_gt (a : Monomial n) (i : Fin n) :
    order.toSyn a < order.toSyn (variableMultipleValue a i) := by
  apply order.toSyn_strictMono
  change a < a + Finsupp.single i 1
  refine lt_of_le_of_ne le_self_add (fun he => ?_)
  have h := congrArg (fun f : Monomial n => f i) he
  simp at h

private def compareLE (cmp : OrderComparison order) (a b : Monomial n) : Bool :=
  !cmp.less (fun i => b i) (fun i => a i)

private theorem compareLE_iff (cmp : OrderComparison order) (a b : Monomial n) :
    compareLE cmp a b = true ↔ order.toSyn a ≤ order.toSyn b := by
  unfold compareLE
  rw [Bool.not_eq_true', ← Bool.not_eq_true, cmp.correct, not_lt]
  have cast_back (c : Monomial n) : Exponent.toFinsupp (fun i => c i) = c :=
    Finsupp.equivFunOnFinite.symm_apply_apply c
  rw [cast_back, cast_back]

private def enqueue (cmp : OrderComparison order) (a : Monomial n)
    (pending : List (Monomial n)) : List (Monomial n) :=
  ((pending ++ (List.finRange n).map (nextMonomial a)).dedup).mergeSort (compareLE cmp)

private theorem enqueue_correct (cmp : OrderComparison order) (a : Monomial n)
    (pending : List (Monomial n)) :
    enqueuesMultiplesValue order a pending (enqueue cmp a pending) := by
  let l := (pending ++ (List.finRange n).map (nextMonomial a)).dedup
  have hp := List.mergeSort_perm l (compareLE cmp)
  have hn := hp.nodup_iff.mpr (List.nodup_dedup _)
  have hs := List.pairwise_mergeSort (le := compareLE cmp)
    (fun a b c hab hbc => (compareLE_iff cmp a c).mpr
      ((compareLE_iff cmp a b).mp hab |>.trans ((compareLE_iff cmp b c).mp hbc)))
    (fun a b => Bool.or_eq_true_iff.mpr ((le_total (order.toSyn a) (order.toSyn b)).imp
      (compareLE_iff cmp a b).mpr (compareLE_iff cmp b a).mpr)) l
  refine ⟨?_, ?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    exact lt_of_le_of_ne
      ((compareLE_iff cmp _ _).mp (List.pairwise_iff_getElem.mp hs i j hi hj hij))
      (fun he => (List.pairwise_iff_getElem.mp hn i j hi hj hij) (order.toSyn.injective he))
  · intro b
    change b ∈ l.mergeSort (compareLE cmp) ↔ _
    rw [hp.mem_iff]
    simp [l, nextMonomial_eq]

private theorem enqueued_length {a : Monomial n} {pending queue : List (Monomial n)}
    (h : enqueuesMultiplesValue order a pending queue) :
    queue.length ≤ pending.length + n := by
  have hn : queue.Nodup := h.1.imp (fun hlt he => (ne_of_lt hlt) (congrArg order.toSyn he))
  calc
    _ ≤ (pending ++ (List.finRange n).map (nextMonomial a)).length := by
      apply List.Nodup.length_le_of_subset hn
      intro b hb
      simpa [nextMonomial_eq] using (h.2 b).mp hb
    _ = _ := by simp

private def findParent (accepted : List (Accepted K n D)) (a : Monomial n) :
    Option (VectorSource n accepted.length) :=
  if a = 0 then some .unit
  else
    (List.finRange accepted.length).findSome? fun j =>
      (List.finRange n).findSome? fun i =>
        if nextMonomial (accepted.get j).monomial i = a then some (.multiple i j) else none

omit [Field K] in
private theorem findParent_correct {accepted : List (Accepted K n D)} {a : Monomial n}
    (ha : a = 0 ∨ ∃ j : Fin accepted.length, ∃ i,
      variableMultipleValue (accepted.get j).monomial i = a) :
    ∃ source, findParent accepted a = some source ∧ sourceMonomialValue accepted source = a := by
  unfold findParent
  split
  · exact ⟨.unit, rfl, ‹a = 0›.symm⟩
  · rename_i hn
    cases he : (List.finRange accepted.length).findSome? (fun j =>
        (List.finRange n).findSome? fun i =>
          if nextMonomial (accepted.get j).monomial i = a then some (VectorSource.multiple i j)
          else none) with
    | none =>
      exfalso
      obtain h | ⟨j, i, hi⟩ := ha
      · exact hn h
      · have hnone := List.findSome?_eq_none_iff.mp he j (by simp)
        have hmiss := List.findSome?_eq_none_iff.mp hnone i (by simp)
        simp [nextMonomial_eq] at hmiss
        exact hmiss hi
    | some source =>
      obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some he
      obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some hj
      split at hi
      · rename_i heq
        cases hi
        exact ⟨.multiple i j, rfl, by simpa only [nextMonomial_eq, sourceMonomialValue] using heq⟩
      · contradiction


private def HasSource (s : State K n D) : Prop :=
  ∀ a ∈ s.frontier, a = 0 ∨ ∃ j : Fin s.accepted.length, ∃ i,
    variableMultipleValue (s.accepted.get j).monomial i = a

private def Ready (order : MonomialOrder.{0,v} (Fin n)) (s : WorkState E n D) : Prop :=
  leastFirstValue order s.state.frontier ∧ HasSource s.state ∧ Linked s.state.accepted s.echelon

private theorem linked_independent {accepted : List (Accepted K n D)}
    {s : IncrementalLinear.State E D accepted.length} (hl : Linked accepted s) :
    LinearIndependent K (fun i : Fin accepted.length => (accepted.get i).coordinates) := by
  convert hl.1.2.1 using 1
  funext i
  exact (hl.2 i).symm

private def reindex {r r' : ℕ} (h : r = r') (s : IncrementalLinear.State E D r) :
    IncrementalLinear.State E D r' := h ▸ s

private theorem reindex_valid {r r' : ℕ} (h : r = r') {s : IncrementalLinear.State E D r}
    (hv : IncrementalLinear.Valid s) : IncrementalLinear.Valid (reindex h s) := by
  subst r'
  exact hv

private theorem reindex_heq {r r' : ℕ} (h : r = r') (s : IncrementalLinear.State E D r) :
    HEq s (reindex h s) := by subst r'; rfl

private theorem reindex_columns {r r' : ℕ} (h : r = r') (s : IncrementalLinear.State E D r)
    (i : Fin r') : (reindex h s).columns i = s.columns (Fin.cast h.symm i) := by
  subst r'
  rfl

private theorem lastCases_get {α : Type*} (xs : List α) (a : α)
    (i : Fin (xs ++ [a]).length) :
    Fin.lastCases a xs.get (Fin.cast (by simp) i) = (xs ++ [a]).get i := by
  by_cases h : i.val < xs.length
  · have hi : Fin.cast (by simp) i = (⟨i.val, h⟩ : Fin xs.length).castSucc := rfl
    rw [hi, Fin.lastCases_castSucc]
    exact (List.getElem_append_left h).symm
  · have he : i.val = xs.length := by have := i.isLt; simp at this; omega
    have hi : Fin.cast (by simp) i = Fin.last xs.length := Fin.ext he
    rw [hi, Fin.lastCases_last]
    change a = (xs ++ [a])[i.val]
    rw [List.getElem_append_right (by omega)]
    simp [he]

private theorem append_linked {accepted : List (Accepted K n D)}
    {s : IncrementalLinear.State E D accepted.length}
    (hl : Linked accepted s) (a : Monomial n) (w : Vector (IncrementalLinear.Code E) D)
    {next : IncrementalLinear.State E D (accepted.length + 1)}
    (hv : IncrementalLinear.Valid next) (he : next.columns = Fin.lastCases w s.columns) :
    let entry : Accepted K n D := ⟨a, IncrementalLinear.vectorValue w⟩
    Linked (accepted ++ [entry]) (reindex (by simp) next) := by
  intro entry
  refine ⟨reindex_valid _ hv, ?_⟩
  intro i
  rw [reindex_columns, he]
  rw [show (accepted ++ [entry]).get i = Fin.lastCases entry accepted.get (Fin.cast (by simp) i)
    from (lastCases_get accepted entry i).symm]
  generalize Fin.cast _ i = j
  induction j using Fin.lastCases with
  | last => simp [entry]
  | cast j => simpa using hl.2 j

private theorem inserted_outside {r : ℕ} (s : IncrementalLinear.State E D r)
    (w : Vector (IncrementalLinear.Code E) D) {next : IncrementalLinear.State E D (r + 1)}
    (hv : IncrementalLinear.Valid next) (he : next.columns = Fin.lastCases w s.columns) :
    ∀ c, IncrementalLinear.vectorValue w ≠
      IncrementalLinear.combination (IncrementalLinear.vectorValue ∘ s.columns) c := by
  have hi := hv.2.1
  rw [he] at hi
  intro c hc
  let coeff : Fin (r + 1) → K := Fin.lastCases (-1) c
  have hsum : ∑ j, coeff j • (IncrementalLinear.vectorValue ∘ Fin.lastCases w s.columns) j = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp only [coeff, Fin.lastCases_castSucc, Fin.lastCases_last, Function.comp_apply, neg_smul, one_smul]
    change IncrementalLinear.combination (IncrementalLinear.vectorValue ∘ s.columns) c +
      -IncrementalLinear.vectorValue w = 0
    rw [← hc, add_neg_cancel]
  have hz := Fintype.linearIndependent_iff.mp hi coeff hsum (Fin.last r)
  simp [coeff] at hz

private theorem linearCombination_linked {accepted : List (Accepted K n D)}
    {s : IncrementalLinear.State E D accepted.length} (hl : Linked accepted s)
    (c : Fin accepted.length → K) :
    IncrementalLinear.combination (IncrementalLinear.vectorValue ∘ s.columns) c =
      linearCombinationValue accepted c := by
  simp only [IncrementalLinear.combination, linearCombinationValue, Function.comp_apply, hl.2]

private def advance (cmp : OrderComparison order) (data : CodedInput E n D)
    (s : WorkState E n D) (hs : Ready order s) (a : Monomial n)
    (pending : List (Monomial n)) (hfront : s.state.frontier = a :: pending) :
    {next : WorkState E n D × ℕ //
      MeasuredStep (order := order) data s next.1 a next.2} := by
  let rels := s.relations
  let accepted := s.accepted
  have hlinked : Linked accepted s.echelon := hs.2.2
  have hdec : rels.any (fun g => decide (g.head ≤ a)) = true ↔
      ∃ g ∈ s.state.relations, g.head ≤ a := by
    simp [WorkState.state, rels, CodedRelation.interpret]
  if hprune : rels.any (fun g => decide (g.head ≤ a)) = true then
    let next : WorkState E n D := ⟨pending, accepted, rels, s.echelon⟩
    refine ⟨(next, 0), ⟨pending, hfront⟩, hs.2.2, hs.2.2, .skip, ?_, HEq.rfl, rfl, rfl⟩
    exact ⟨hs.1, a, pending, hfront, hdec.mp hprune, rfl⟩
  else
    have hnp : ¬ ∃ g ∈ s.state.relations, g.head ≤ a := fun h => hprune (hdec.mpr h)
    have havail := hs.2.1 a (by simp [hfront])
    let candidateSource := findParent accepted a
    have hsourceExists := findParent_correct havail
    let source := candidateSource.get (by
      obtain ⟨t, ht, _⟩ := hsourceExists
      change (findParent s.state.accepted a).isSome = true
      simp [ht])
    have hm : sourceMonomialValue accepted source = a := by
      obtain ⟨t, ht, h⟩ := hsourceExists
      have hget : source = t := by
        change (findParent s.state.accepted a).get _ = t
        exact Option.some.inj ((Option.some_get _).trans ht)
      rw [hget]
      exact h
    let w := codedColumn data s.echelon source
    let result := IncrementalLinear.update s.echelon w.1
    have hc : IncrementalLinear.Correct s.echelon w.1 result.1 :=
      IncrementalLinear.update_correct s.echelon w.1 hs.2.2.1
    have hw : IncrementalLinear.vectorValue w.1 =
        sourceColumnValue (data.interpret order) accepted source := coded_value data hs.2.2 source
    match hresult : result.1 with
    | .dependent c =>
      let coefficients := IncrementalLinear.vectorValue c
      let next : WorkState E n D :=
        ⟨pending, accepted, rels ++ [codedDependence a accepted c], s.echelon⟩
      have hcorrect : IncrementalLinear.vectorValue w.1 =
          IncrementalLinear.combination (IncrementalLinear.vectorValue ∘ s.echelon.columns)
            coefficients := by
        rw [hresult] at hc
        exact hc
      refine ⟨(next, w.2 + result.2), ⟨pending, hfront⟩, hs.2.2, hs.2.2,
        .dependent source coefficients, ?_, ⟨c, hresult, rfl, rfl⟩, HEq.rfl, rfl⟩
      refine ⟨hs.1, a, pending, hfront, hnp, hm, ?_, ?_⟩
      · change sourceColumnValue (data.interpret order) accepted source =
          linearCombinationValue accepted coefficients
        rw [← hw, hcorrect, linearCombination_linked hlinked]
      · simp [next, rels, accepted, WorkState.state, CodedRelation.interpret, codedDependence,
          dependenceRelationValue, coefficients, List.map_ofFn, Function.comp_def,
          IncrementalLinear.vectorValue]
    | .inserted stored =>
      let entry : Accepted K n D := ⟨a, IncrementalLinear.vectorValue w.1⟩
      let next : WorkState E n D :=
        ⟨enqueue cmp a pending, accepted ++ [entry], rels,
          reindex (by change accepted.length + 1 = (accepted ++ [entry]).length; simp) stored⟩
      have hcorrect : IncrementalLinear.Valid stored ∧
          stored.columns = Fin.lastCases w.1 s.echelon.columns := by
        rw [hresult] at hc
        exact hc
      refine ⟨(next, w.2 + result.2), ⟨pending, hfront⟩, hs.2.2,
        append_linked hs.2.2 a w.1 hcorrect.1 hcorrect.2, .independent source,
        ?_, ⟨stored, hresult, reindex_heq _ _⟩, rfl, rfl⟩
      refine ⟨hs.1, a, pending, hfront, hnp, hm, ?_, enqueue_correct cmp a pending, ?_, rfl⟩
      · intro c he
        exact inserted_outside s.echelon w.1 hcorrect.1 hcorrect.2 c
          (hw.trans (he.trans (linearCombination_linked hlinked c).symm))
      · change accepted ++ [entry] = accepted ++ [⟨a, sourceColumnValue _ accepted source⟩]
        rw [← hw]


private inductive StepShape (input : Input.{u,v} K n D) (s : State K n D)
    (a : Monomial n) (pending : List (Monomial n)) : State K n D → Prop
  | skip : StepShape input s a pending ⟨pending, s.accepted, s.relations⟩
  | dependent (source : VectorSource n s.accepted.length) (c : Fin s.accepted.length → K)
      (monomial : sourceMonomialValue s.accepted source = a)
      (column : sourceColumnValue input s.accepted source = linearCombinationValue s.accepted c) :
      StepShape input s a pending
        ⟨pending, s.accepted, s.relations ++ [dependenceRelationValue a s.accepted c]⟩
  | independent (source : VectorSource n s.accepted.length) (queue : List (Monomial n))
      (monomial : sourceMonomialValue s.accepted source = a)
      (enqueues : enqueuesMultiplesValue input.order a pending queue) :
      StepShape input s a pending
        ⟨queue, s.accepted ++ [⟨a, sourceColumnValue input s.accepted source⟩], s.relations⟩

private theorem step_shape {data : CodedInput E n D} {s t : WorkState E n D} {a cost}
    (h : MeasuredStep (order := order) data s t a cost) :
    ∃ pending, s.state.frontier = a :: pending ∧ leastFirstValue order (a :: pending) ∧
      StepShape (data.interpret order) s.state a pending t.state := by
  obtain ⟨⟨pending, hp⟩, _, _, outcome, hs, _⟩ := h
  obtain ⟨sorted, b, rest, hb, ht⟩ := hs
  obtain ⟨hba, hrest⟩ := List.cons.inj (hb.symm.trans hp)
  subst b
  subst rest
  refine ⟨pending, hp, hp ▸ sorted, ?_⟩
  cases outcome with
  | skip =>
    obtain ⟨_, he⟩ := ht
    rw [he]
    exact .skip
  | dependent src c =>
    obtain ⟨_, hm, hc, he⟩ := ht
    rw [he]
    exact .dependent src c hm hc
  | independent src =>
    obtain ⟨_, hm, _, hq, ha, hr⟩ := ht
    have he : t.state = ⟨t.state.frontier,
        s.state.accepted ++ [⟨a, sourceColumnValue (data.interpret order) s.state.accepted src⟩],
        s.state.relations⟩ := by
      cases ht : t.state
      simp only [ht] at ha hr ⊢
      congr
    exact he.symm ▸ StepShape.independent src _ hm hq

private theorem step_budget {data : CodedInput E n D} {s t : WorkState E n D} {a cost}
    (h : MeasuredStep (order := order) data s t a cost) :
    1 + t.state.frontier.length + n * s.state.accepted.length ≤
      s.state.frontier.length + n * t.state.accepted.length := by
  obtain ⟨pending, hp, _, hshape⟩ := step_shape h
  rw [hp]
  generalize t.state = ts at hshape ⊢
  cases hshape with
  | skip => simp; omega
  | dependent => simp; omega
  | independent src queue hm hq =>
    have hlen := enqueued_length hq
    simp [Nat.mul_add]
    omega

/-- Every pop consumes one unit of the total queue budget. -/
theorem trace_budget {data : CodedInput E n D} {s t : WorkState E n D} {history cost}
    (trace : Trace (order := order) data s history cost t) :
    history.length + t.state.frontier.length + n * s.state.accepted.length ≤
      s.state.frontier.length + n * t.state.accepted.length := by
  induction trace with
  | nil => simp
  | cons hs _ ih =>
    have hb := step_budget hs
    simp only [List.length_cons]
    omega

private theorem step_ready {data : CodedInput E n D} {s t : WorkState E n D} {a cost}
    (hr : Ready order s) (h : MeasuredStep (order := order) data s t a cost) : Ready order t := by
  obtain ⟨pending, hp, sorted, hshape⟩ := step_shape h
  refine ⟨?_, ?_, h.2.2.1⟩
  · generalize t.state = ts at hshape ⊢
    cases hshape with
    | skip => exact List.Pairwise.of_cons sorted
    | dependent => exact List.Pairwise.of_cons sorted
    | independent _ _ _ hq => exact hq.1
  · have hprev : ∀ b ∈ pending, b = 0 ∨ ∃ j : Fin s.state.accepted.length, ∃ i,
        variableMultipleValue (s.state.accepted.get j).monomial i = b :=
      fun b hb => hr.2.1 b (by rw [hp]; exact List.mem_cons_of_mem _ hb)
    generalize t.state = ts at hshape ⊢
    cases hshape with
    | skip => exact hprev
    | dependent => exact hprev
    | independent src queue hm hq =>
      intro b hb
      let entry : Accepted K n D :=
        ⟨a, sourceColumnValue (data.interpret order) s.state.accepted src⟩
      have available (e : Accepted K n D) (he : e ∈ s.state.accepted ++ [entry])
          (i : Fin n) (heq : variableMultipleValue e.monomial i = b) :
          ∃ j : Fin (s.state.accepted ++ [entry]).length, ∃ k,
            variableMultipleValue ((s.state.accepted ++ [entry]).get j).monomial k = b := by
        obtain ⟨j, hj⟩ := List.mem_iff_get.mp he
        exact ⟨j, i, hj.symm ▸ heq⟩
      obtain old | ⟨i, hi⟩ := (hq.2 b).mp hb
      · obtain hz | ⟨j, i, hi⟩ := hprev b old
        · exact Or.inl hz
        · exact Or.inr (available _ (List.mem_append_left _ (List.get_mem _ j)) i hi)
      · exact Or.inr (available entry (by simp) i hi)

private theorem step_frontier_gt {data : CodedInput E n D} {s t : WorkState E n D} {a cost}
    (h : MeasuredStep (order := order) data s t a cost) :
    ∀ b ∈ t.state.frontier, order.toSyn a < order.toSyn b := by
  obtain ⟨pending, _, sorted, hshape⟩ := step_shape h
  have hh := List.pairwise_cons.mp sorted |>.1
  generalize t.state = ts at hshape ⊢
  cases hshape with
  | skip => exact hh
  | dependent => exact hh
  | independent _ queue _ hq =>
    intro b hb
    obtain hb | ⟨i, rfl⟩ := (hq.2 b).mp hb
    · exact hh _ hb
    · exact multiple_gt a i

private theorem trace_after {data : CodedInput E n D} {s t : WorkState E n D} {history cost}
    (trace : Trace (order := order) data s history cost t) (lower : Monomial n)
    (h : ∀ b ∈ s.state.frontier, order.toSyn lower < order.toSyn b) :
    ∀ b ∈ history, order.toSyn lower < order.toSyn b := by
  induction trace with
  | nil => simp
  | @cons here next out a rest c total hs tail ih =>
    obtain ⟨pending, hp⟩ := hs.1
    have ha := h a (by simp [hp])
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih (fun d hd => ha.trans (step_frontier_gt hs d hd)) b hb

theorem trace_increasing {data : CodedInput E n D} {s t : WorkState E n D} {history cost}
    (trace : Trace (order := order) data s history cost t) : leastFirstValue order history := by
  induction trace with
  | nil => exact List.Pairwise.nil
  | cons hs tail ih =>
    exact List.pairwise_cons.mpr ⟨trace_after tail _ (step_frontier_gt hs), ih⟩

private theorem start_ready (E : EffectiveField K) : Ready order (start E n D) := by
  refine ⟨by simp [leastFirstValue, start, WorkState.state], ?_, IncrementalLinear.empty_valid E D, ?_⟩
  · intro a h
    exact Or.inl (by simpa [start, WorkState.state] using h)
  · intro i
    exact Fin.elim0 i

private theorem rank_work {s : WorkState E n D} (h : Linked s.state.accepted s.echelon) :
    s.state.accepted.length ≤ D := IncrementalLinear.rank_le s.echelon h.1

private def remaining (s : WorkState E n D) : ℕ :=
  s.state.frontier.length + n * (D - s.state.accepted.length)

private theorem remaining_decreases {data : CodedInput E n D} {s t : WorkState E n D} {a cost}
    (h : MeasuredStep (order := order) data s t a cost) : remaining t < remaining s := by
  have hs := Nat.mul_le_mul_left n (rank_work h.2.1)
  have ht := Nat.mul_le_mul_left n (rank_work h.2.2.1)
  have hb := step_budget h
  simp only [remaining, Nat.mul_sub_left_distrib]
  omega

/-- Verified execution using the sorted queue and the incremental echelon state. -/
private def execute (cmp : OrderComparison order) (data : CodedInput E n D)
    (s : WorkState E n D) (hs : Ready order s) :
    { result : WorkState E n D × List (Monomial n) × ℕ //
      Trace (order := order) data s result.2.1 result.2.2 result.1 ∧
      result.1.state.frontier = [] } :=
  match hf : s.frontier with
  | [] => ⟨(s, [], 0), .nil s, hf⟩
  | a :: pending =>
    let next := advance cmp data s hs a pending hf
    have _hdecrease := remaining_decreases next.2
    let tail := execute cmp data next.1.1 (step_ready hs next.2)
    ⟨(tail.1.1, a :: tail.1.2.1, next.1.2 + tail.1.2.2),
      .cons next.2 tail.2.1, tail.2.2⟩
termination_by remaining s


/-- Run the frontier algorithm from the queue containing just the unit monomial. -/
def run (cmp : OrderComparison order) (data : CodedInput E n D) :
    { result : WorkState E n D × List (Monomial n) × ℕ //
      Trace (order := order) data (start E n D) result.2.1 result.2.2 result.1 ∧
      result.1.state.frontier = [] } :=
  execute cmp data (start E n D) (start_ready E)

section Quotient

variable {I : Ideal (MvPolynomial (Fin n) K)}
variable {coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D}

def ColumnsCorrect (I : Ideal (MvPolynomial (Fin n) K))
    (coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D)
    (accepted : List (Accepted K n D)) : Prop :=
  ∀ a ∈ accepted, a.coordinates = quotientColumn I coordinates a.monomial

theorem source_correct {input : Input.{u,v} K n D}
    (h : representsQuotientValue input I coordinates) {accepted : List (Accepted K n D)}
    (ha : ColumnsCorrect I coordinates accepted) (source : VectorSource n accepted.length) :
    sourceColumnValue input accepted source =
      quotientColumn I coordinates (sourceMonomialValue accepted source) := by
  cases source with
  | unit =>
    simpa [sourceColumnValue, sourceMonomialValue, quotientColumn, MvPolynomial.monomial_zero'] using h.1
  | multiple i j =>
    simp only [sourceColumnValue, sourceMonomialValue]
    rw [ha _ (List.get_mem _ j)]
    unfold quotientColumn
    rw [h.2 i, ← map_mul]
    congr 2
    rw [variableMultipleValue, add_comm, MvPolynomial.monomial_single_add, pow_one]

private theorem dependence_polynomial (a : Monomial n)
    (accepted : List (Accepted K n D)) (c : Fin accepted.length → K) :
    polynomialValue (dependenceRelationValue a accepted c) =
      MvPolynomial.monomial a 1 -
        ∑ j, MvPolynomial.monomial (accepted.get j).monomial (c j) := by
  simp [polynomialValue, dependenceRelationValue, List.map_ofFn, List.sum_ofFn, Function.comp_def]

private theorem dependence_mem {accepted : List (Accepted K n D)} (a : Monomial n)
    (c : Fin accepted.length → K) (ha : ColumnsCorrect I coordinates accepted)
    (hc : quotientColumn I coordinates a = linearCombinationValue accepted c) :
    polynomialValue (dependenceRelationValue a accepted c) ∈ I := by
  let L : MvPolynomial (Fin n) K →ₗ[K] Column K D :=
    coordinates.toLinearMap.comp (Ideal.Quotient.mkₐ K I).toLinearMap
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply coordinates.injective
  change L (polynomialValue (dependenceRelationValue a accepted c)) = coordinates 0
  rw [dependence_polynomial, map_sub, map_sum, map_zero, sub_eq_zero]
  have hl (j : Fin accepted.length) :
      L (MvPolynomial.monomial (accepted.get j).monomial (c j)) =
        c j • (accepted.get j).coordinates := by
    rw [ha _ (List.get_mem _ j)]
    change L (MvPolynomial.monomial (accepted.get j).monomial (c j)) =
      c j • L (MvPolynomial.monomial (accepted.get j).monomial 1)
    rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [show L (MvPolynomial.monomial a 1) = quotientColumn I coordinates a from rfl, hc]
  simp only [linearCombinationValue, hl]

private theorem dependence_leading {accepted : List (Accepted K n D)} (a : Monomial n)
    (c : Fin accepted.length → K)
    (hlt : ∀ b ∈ accepted, order.toSyn b.monomial < order.toSyn a) :
    order.degree (polynomialValue (dependenceRelationValue a accepted c)) = a ∧
      order.Monic (polynomialValue (dependenceRelationValue a accepted c)) := by
  classical
  let f := polynomialValue (dependenceRelationValue a accepted c)
  have hf : ∀ d : Monomial n, order.toSyn a ≤ order.toSyn d →
      f.coeff d = if a = d then 1 else 0 := by
    intro d hd
    dsimp only [f]
    rw [dependence_polynomial, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
    have hz (j : Fin accepted.length) : (accepted.get j).monomial ≠ d :=
      fun h => (not_lt_of_ge hd) (h ▸ hlt _ (List.get_mem _ j))
    simp only [MvPolynomial.coeff_monomial]
    rw [show (∑ j, if (accepted.get j).monomial = d then c j else 0) = 0 by
      exact Finset.sum_eq_zero (fun j _ => ite_eq_right (hz j))]
    exact sub_zero _
  have ha : f.coeff a = 1 := by simp [hf a le_rfl]
  have hdeg₁ := order.le_degree (MvPolynomial.mem_support_iff.mpr
    (show f.coeff a ≠ 0 by rw [ha]; exact one_ne_zero))
  have hdeg₂ : order.toSyn (order.degree f) ≤ order.toSyn a := by
    apply MonomialOrder.degree_le_iff.mpr
    intro d hd
    by_contra! h
    have hz := hf d h.le
    have hne : a ≠ d := fun he => (ne_of_lt h) (congrArg order.toSyn he)
    exact (MvPolynomial.mem_support_iff.mp hd) (by simpa [hne] using hz)
  have hdeg := order.toSyn.injective (le_antisymm hdeg₂ hdeg₁)
  exact ⟨hdeg, by change f.coeff (order.degree f) = 1; rw [hdeg, ha]⟩

private def SemanticInvariant (order : MonomialOrder.{0,v} (Fin n))
    (I : Ideal (MvPolynomial (Fin n) K))
    (coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D)
    (s : State K n D) : Prop :=
  ColumnsCorrect I coordinates s.accepted ∧ RelationsCorrect order I s ∧
  ∀ a ∈ s.accepted, ∀ b ∈ s.frontier, order.toSyn a.monomial < order.toSyn b

private theorem step_semantic {data : CodedInput E n D} {s t : WorkState E n D} {a cost}
    (hq : representsQuotientValue (data.interpret order) I coordinates)
    (hs : SemanticInvariant order I coordinates s.state)
    (h : MeasuredStep (order := order) data s t a cost) :
    SemanticInvariant order I coordinates t.state := by
  obtain ⟨pending, hp, _, hshape⟩ := step_shape h
  rcases hs with ⟨hcoords, hrels, hlt⟩
  have hhead : ∀ e ∈ s.state.accepted, order.toSyn e.monomial < order.toSyn a :=
    fun e he => hlt e he a (by simp [hp])
  have htail : ∀ e ∈ s.state.accepted, ∀ b ∈ pending, order.toSyn e.monomial < order.toSyn b :=
    fun e he b hb => hlt e he b (by rw [hp]; exact List.mem_cons_of_mem _ hb)
  have hnext := step_frontier_gt h
  generalize t.state = ts at hshape hnext ⊢
  cases hshape with
  | skip => exact ⟨hcoords, hrels, htail⟩
  | dependent source c hm hc =>
    refine ⟨hcoords, ?_, htail⟩
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact hrels g hg
    · rw [List.mem_singleton] at hg
      subst g
      have hv := source_correct hq hcoords source
      rw [hm, hc] at hv
      have hl := dependence_leading (order := order) a c hhead
      refine ⟨dependence_mem a c hcoords hv.symm, hl.1, hl.2, ?_⟩
      intro p hmem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
      exact ⟨hhead _ (List.get_mem _ j), _, List.get_mem _ j, rfl⟩
  | independent source queue hm he =>
    have hv := source_correct hq hcoords source
    rw [hm] at hv
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      rcases List.mem_append.mp he with he | he
      · exact hcoords _ he
      · rw [List.mem_singleton] at he
        subst e
        exact hv
    · intro g hg
      obtain ⟨hmem, hdeg, hmonic, htail⟩ := hrels g hg
      refine ⟨hmem, hdeg, hmonic, fun p hp => ?_⟩
      obtain ⟨hp', e, he', heq⟩ := htail p hp
      exact ⟨hp', e, List.mem_append_left _ he', heq⟩
    · intro e he b hb
      rcases List.mem_append.mp he with he' | he'
      · exact (hhead e he').trans (hnext b hb)
      · rw [List.mem_singleton] at he'
        subst e
        exact hnext b hb

private theorem trace_semantic {data : CodedInput E n D} {s t : WorkState E n D} {history cost}
    (hq : representsQuotientValue (data.interpret order) I coordinates)
    (trace : Trace (order := order) data s history cost t)
    (hs : SemanticInvariant order I coordinates s.state) :
    SemanticInvariant order I coordinates t.state := by
  induction trace with
  | nil => exact hs
  | cons hstep _ ih => exact ih (step_semantic hq hs hstep)

end Quotient

private theorem trace_linked {data : CodedInput E n D} {s t : WorkState E n D} {history cost}
    (trace : Trace (order := order) data s history cost t)
    (h : Linked s.state.accepted s.echelon) : Linked t.state.accepted t.echelon := by
  induction trace with
  | nil => exact h
  | cons hstep _ ih => exact ih hstep.2.2.1

/-- The executable result has the semantic and counting invariants of the frontier. -/
theorem run_result_correct (cmp : OrderComparison order) (data : CodedInput E n D)
    (I : Ideal (MvPolynomial (Fin n) K))
    (coordinates : (MvPolynomial (Fin n) K ⧸ I) ≃ₗ[K] Column K D)
    (hq : representsQuotientValue (data.interpret order) I coordinates) :
    let result := (run cmp data).1
    let out := result.1
    leastFirstValue order result.2.1 ∧ Linked out.state.accepted out.echelon ∧
      LinearIndependent K (fun i : Fin out.state.accepted.length =>
        (out.state.accepted.get i).coordinates) ∧
      (∀ a ∈ out.state.accepted, a.coordinates = quotientColumn I coordinates a.monomial) ∧
      RelationsCorrect order I out.state ∧ out.state.accepted.length ≤ D ∧
      result.2.1.length ≤ 1 + n * out.state.accepted.length := by
  obtain ⟨⟨out, history, cost⟩, trace, _⟩ := run cmp data
  have hl := trace_linked trace (start_ready (order := order) E).2.2
  have hs := trace_semantic hq trace (by simp [SemanticInvariant, ColumnsCorrect, RelationsCorrect,
    start, WorkState.state])
  have hb := trace_budget trace
  refine ⟨trace_increasing trace, hl, linked_independent hl, hs.1, hs.2.1, rank_work hl, ?_⟩
  simp [start, WorkState.state] at hb ⊢
  omega

theorem run_correct : runSpec.{u,v} := by
  intro K _ n D E order cmp data I coordinates hq
  let computed := run cmp data
  exact ⟨computed.1.1, computed.1.2.1, computed.1.2.2, computed.2.1, computed.2.2,
    run_result_correct cmp data I coordinates hq⟩

private theorem step_cost {data : CodedInput E n D} {s t : WorkState E n D} {a cost}
    (h : MeasuredStep (order := order) data s t a cost)
    {C : ℕ} (hC : ∀ w, (IncrementalLinear.update s.echelon w).2 ≤ C * D ^ 2) :
    cost ≤ (2 + C) * D ^ 2 := by
  obtain ⟨_, _, _, outcome, _, hm⟩ := h
  have source_bound (source : VectorSource n s.accepted.length) :
      (codedColumn data s.echelon source).2 ≤ 2 * D ^ 2 := by
    rw [coded_cost]
    cases source <;> simp [sourceFieldOperationsValue, pow_two, Nat.mul_assoc]
  have add_bound (source : VectorSource n s.accepted.length) :
      let w := codedColumn data s.echelon source
      w.2 + (IncrementalLinear.update s.echelon w.1).2 ≤ (2 + C) * D ^ 2 := by
    simpa only [Nat.add_mul] using Nat.add_le_add (source_bound source)
      (hC (codedColumn data s.echelon source).1)
  cases outcome with
  | skip => exact hm.2.2 ▸ Nat.zero_le _
  | dependent src c => exact hm.2.2.symm ▸ add_bound src
  | independent src => exact hm.2.2.symm ▸ add_bound src

theorem cost_bound : costSpec.{u,v} := by
  obtain ⟨C, hC⟩ := IncrementalLinear.update_cost.{u}
  refine ⟨2 * (2 + C), ?_⟩
  intro K _ n D E order data out history cost trace hn hD
  have hl := trace_linked trace (start_ready (order := order) E).2.2
  have hsize : history.length ≤ 1 + n * D := by
    have hb := trace_budget trace
    have hr := Nat.mul_le_mul_left n (rank_work hl)
    simp [start, WorkState.state] at hb hr
    omega
  have hsum {s t : WorkState E n D} {history cost}
      (trace : Trace (order := order) data s history cost t) :
      cost ≤ history.length * ((2 + C) * D ^ 2) := by
    induction trace with
    | nil => simp
    | cons hs _ ih =>
      have hp := step_cost hs (fun w => hC _ w hs.2.1.1 hD)
      rw [List.length_cons, Nat.succ_mul]
      exact (Nat.add_le_add hp ih).trans_eq (Nat.add_comm _ _)
  have hprod : 1 ≤ n * D := Nat.mul_pos hn hD
  calc
    cost ≤ history.length * ((2 + C) * D ^ 2) := hsum trace
    _ ≤ (2 * (n * D)) * ((2 + C) * D ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    _ = 2 * (2 + C) * n * D ^ 3 := by ring

end JointGeometry.FGLM.Frontier
