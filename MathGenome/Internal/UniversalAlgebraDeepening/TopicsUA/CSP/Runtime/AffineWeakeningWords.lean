import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineWeakeningWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.AffineWeakeningWords

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open FrameEncodingSpec TimeModelSpec

section WeakeningRoutines

open FiniteDecisionSpec FrameEncodingSpec Affine

section OrderedInsertion

variable {T K : Type*} [LinearOrder K]

/-- One sorted insertion with duplicate suppression. The second result counts
the actual key comparisons in the scan. -/
def insertRecordCount (key : T → K) (x : T) : List T → List T × Nat
  | [] => ([x], 0)
  | y :: ys =>
    if key x < key y then (x :: y :: ys, 1)
    else if key y < key x then
      let tail := insertRecordCount key x ys
      (y :: tail.1, tail.2 + 2)
    else (y :: ys, 2)

theorem insertRecordCount_work (key : T → K) (x : T) (ys : List T) :
    (insertRecordCount key x ys).2 ≤ 2 * ys.length := by
  induction ys with
  | nil => simp [insertRecordCount]
  | cons y ys ih =>
    by_cases hxy : key x < key y <;> by_cases hyx : key y < key x <;>
      simp [insertRecordCount, hxy, hyx] <;> omega

theorem mem_insertRecordCount (key : T → K) (hinj : Function.Injective key)
    (x z : T) (ys : List T) :
    z ∈ (insertRecordCount key x ys).1 ↔ z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp [insertRecordCount]
  | cons y ys ih =>
    by_cases hxy : key x < key y
    · simp [insertRecordCount, hxy]
    by_cases hyx : key y < key x
    · simp only [insertRecordCount, hxy, hyx, ↓reduceIte, List.mem_cons, ih]
      tauto
    · have h : x = y := hinj (le_antisymm (le_of_not_gt hyx) (le_of_not_gt hxy))
      simp [insertRecordCount, h]

theorem insertRecordCount_sorted (key : T → K) (hinj : Function.Injective key)
    (x : T) (ys : List T) (h : ys.Pairwise fun a b => key a < key b) :
    (insertRecordCount key x ys).1.Pairwise fun a b => key a < key b := by
  induction ys with
  | nil => simp [insertRecordCount]
  | cons y ys ih =>
    have hy := List.pairwise_cons.mp h
    by_cases hxy : key x < key y
    · rw [insertRecordCount, ite_eq_left hxy]
      apply List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact hxy.trans (hy.1 z hz)
    by_cases hyx : key y < key x
    · rw [insertRecordCount, ite_eq_right hxy, ite_eq_left hyx]
      apply List.pairwise_cons.mpr ⟨?_, ih hy.2⟩
      intro z hz
      rcases (mem_insertRecordCount key hinj x z ys).mp hz with rfl | hz
      · exact hyx
      · exact hy.1 z hz
    · rwa [insertRecordCount, ite_eq_right hxy, ite_eq_right hyx]

theorem insertRecordCount_length (key : T → K) (x : T) (ys : List T) :
    (insertRecordCount key x ys).1.length ≤ ys.length + 1 := by
  induction ys with
  | nil => simp [insertRecordCount]
  | cons y ys ih =>
    by_cases hxy : key x < key y
    · simp [insertRecordCount, hxy]
    · by_cases hyx : key y < key x
      · simp [insertRecordCount, hxy, hyx]; omega
      · simp [insertRecordCount, hxy, hyx]

/-- Scan the input once from right to left, charging the comparisons made
in each ordered insertion. -/
def orderRecordsCount (key : T → K) : List T → List T × Nat
  | [] => ([], 0)
  | x :: xs =>
    let tail := orderRecordsCount key xs
    let next := insertRecordCount key x tail.1
    (next.1, tail.2 + next.2)

theorem mem_orderRecordsCount (key : T → K) (hinj : Function.Injective key) (x : T)
    (xs : List T) : x ∈ (orderRecordsCount key xs).1 ↔ x ∈ xs := by
  induction xs with
  | nil => simp [orderRecordsCount]
  | cons y ys ih => simp [orderRecordsCount, mem_insertRecordCount key hinj, ih]

theorem orderRecordsCount_sorted (key : T → K) (hinj : Function.Injective key)
    (xs : List T) : (orderRecordsCount key xs).1.Pairwise fun a b => key a < key b := by
  induction xs with
  | nil => simp [orderRecordsCount]
  | cons x xs ih =>
    exact insertRecordCount_sorted key hinj x _ ih

theorem orderRecordsCount_length_work (key : T → K) (xs : List T) :
    (orderRecordsCount key xs).1.length ≤ xs.length ∧
      (orderRecordsCount key xs).2 ≤ xs.length ^ 2 := by
  induction xs with
  | nil => simp [orderRecordsCount]
  | cons x xs ih =>
    have hlen := insertRecordCount_length key x (orderRecordsCount key xs).1
    have hwork := insertRecordCount_work key x (orderRecordsCount key xs).1
    constructor
    · simpa only [orderRecordsCount, List.length_cons] using hlen.trans (Nat.add_le_add_right ih.1 _)
    · simp only [orderRecordsCount, List.length_cons]
      rw [Nat.pow_succ, Nat.pow_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one,
        ← Nat.pow_two]
      omega

/-- Remove the indicated occurrence and deduplicate all retained and child
records in their key order. -/
def replaceRecordsCount (key : T → K) (records : List T) (j : Nat) (children : List T) :
    List T × Nat :=
  orderRecordsCount key (records.eraseIdx j ++ children)

theorem replaceRecordsCount_work (key : T → K) (records : List T) (j : Fin records.length)
    (children : List T) :
    (replaceRecordsCount key records j.val children).2 ≤
      (records.length - 1 + children.length) ^ 2 := by
  simpa only [replaceRecordsCount, List.length_append, List.length_eraseIdx_of_lt j.isLt] using
    (orderRecordsCount_length_work key (records.eraseIdx j.val ++ children)).2

end OrderedInsertion

section RecordKeys

universe a

variable {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def carrierOrdinal : A ≃o Fin (Fintype.card A) :=
  (Fintype.orderIsoFinOfCardEq A rfl).symm

/-- Valid tokens are compared by carrier order, even when the supplied
numbering does not preserve that order. Malformed tokens keep their ordinals. -/
def carrierTokenRank (number : A ≃ Fin (Fintype.card A)) (i : Nat) : Nat :=
  if h : i < Fintype.card A then (carrierOrdinal (number.symm ⟨i, h⟩)).val else i

private theorem carrierTokenRank_written (number : A ≃ Fin (Fintype.card A)) (x : A) :
    carrierTokenRank number (number x).val = (carrierOrdinal x).val := by
  simp [carrierTokenRank, (number x).isLt]

private theorem carrierTokenRank_injective (number : A ≃ Fin (Fintype.card A)) :
    Function.Injective (carrierTokenRank number) := by
  intro i j h
  by_cases hi : i < Fintype.card A <;> by_cases hj : j < Fintype.card A
  · simp only [carrierTokenRank, dite_eq_left hi, dite_eq_left hj] at h
    exact congrArg Fin.val (number.symm.injective (carrierOrdinal.injective (Fin.ext h)))
  · simp only [carrierTokenRank, dite_eq_left hi, dite_eq_right hj] at h
    exact (hj (h ▸ (carrierOrdinal (number.symm ⟨i, hi⟩)).isLt)).elim
  · simp only [carrierTokenRank, dite_eq_right hi, dite_eq_left hj] at h
    exact (hi (h ▸ (carrierOrdinal (number.symm ⟨j, hj⟩)).isLt)).elim
  · simpa [carrierTokenRank, hi, hj] using h

def affineRecordKey (number : A ≃ Fin (Fintype.card A)) (T : TableRecord) :
    List Nat ×ₗ List (List Nat) :=
  toLex (T.scope, T.rows.map (List.map (carrierTokenRank number)))

theorem affineRecordKey_injective (number : A ≃ Fin (Fintype.card A)) :
    Function.Injective (affineRecordKey number) := by
  intro P Q h
  have hs := congrArg (fun x => (ofLex x).1) h
  have hr := congrArg (fun x => (ofLex x).2) h
  have e := List.map_injective_iff.mpr
    (List.map_injective_iff.mpr (carrierTokenRank_injective number)) hr
  exact TableRecord.mk.injEq .. |>.mpr ⟨hs, e⟩

private theorem map_lex_lt {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    {f : X → Y} (hf : StrictMono f) (xs ys : List X) :
    xs.map f < ys.map f ↔ xs < ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      change List.Lex (· < ·) (f x :: xs.map f) (f y :: ys.map f) ↔
        List.Lex (· < ·) (x :: xs) (y :: ys)
      rw [List.cons_lex_cons_iff, List.cons_lex_cons_iff, hf.lt_iff_lt, hf.injective.eq_iff]
      exact or_congr Iff.rfl (and_congr Iff.rfl (ih ys))

omit [Fintype A] [LinearOrder A] in
private theorem variableOrdinal_strictMono (S : Frame.{a,0} w) :
    StrictMono (fun x : S.Variable => S.vars.idxOf x) := by
  intro x y hxy
  have hsorted : S.vars.Pairwise (fun x y => x < y) := Finset.sortedLT_sort _ |>.pairwise
  have hx : S.vars.idxOf x < S.vars.length :=
    List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr (Finset.mem_univ x))
  have hy : S.vars.idxOf y < S.vars.length :=
    List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr (Finset.mem_univ y))
  by_contra! h
  rcases lt_or_eq_of_le h with hyx | he
  · have hh := List.pairwise_iff_getElem.mp hsorted _ _ hy hx hyx
    rw [List.getElem_idxOf hy, List.getElem_idxOf hx] at hh
    exact (not_lt_of_gt hh) hxy
  · have hfin : (⟨S.vars.idxOf y, hy⟩ : Fin S.vars.length) = ⟨S.vars.idxOf x, hx⟩ := Fin.ext he
    have e := congrArg S.vars.get hfin
    change S.vars[S.vars.idxOf y] = S.vars[S.vars.idxOf x] at e
    rw [List.getElem_idxOf hy, List.getElem_idxOf hx] at e
    exact (ne_of_lt hxy) e.symm

/-- Canonical table record with global variable ordinals and carrier tokens. -/
def affineTableRecord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
    (ofLex (tableKey T)).2.map (List.map fun a => (number a).val)⟩

theorem affineRecordKey_lt_iff (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (P Q : ExplicitTable S.D) :
    affineRecordKey number (affineTableRecord number S P) <
      affineRecordKey number (affineTableRecord number S Q) ↔ tableKey P < tableKey Q := by
  let rank : A → Nat := fun x => (carrierOrdinal x).val
  have hr : StrictMono rank := fun _ _ h => carrierOrdinal.strictMono h
  have hv := variableOrdinal_strictMono S
  have hrow : StrictMono (List.map rank) := fun x y h => (map_lex_lt hr x y).mpr h
  simp only [affineRecordKey, affineTableRecord, Prod.Lex.toLex_lt_toLex, List.map_map,
    Function.comp_def, carrierTokenRank_written]
  change (ofLex (tableKey P)).1.map S.vars.idxOf <
      (ofLex (tableKey Q)).1.map S.vars.idxOf ∨
    (ofLex (tableKey P)).1.map S.vars.idxOf = (ofLex (tableKey Q)).1.map S.vars.idxOf ∧
      (ofLex (tableKey P)).2.map (List.map rank) < (ofLex (tableKey Q)).2.map (List.map rank) ↔ _
  rw [map_lex_lt hv, map_lex_lt hrow, (List.map_injective_iff.mpr hv.injective).eq_iff]
  exact Prod.Lex.toLex_lt_toLex.symm

omit [Fintype A] in
private theorem ordered_occurrence (S : Frame.{a,0} w) (s : Finset (ExplicitTable S.D)) :
    ((occurrenceOrder (U := S.domains)).list s).Pairwise
      fun P Q => tableKey P < tableKey Q := by
  let := LinearOrder.lift' (tableKey (U := S.domains)) tableKey_injective
  exact s.sortedLT_sort.pairwise

theorem affineTableRecord_injective (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w) :
    Function.Injective (affineTableRecord number S) := by
  intro P Q he
  apply tableKey_injective
  rcases lt_trichotomy (tableKey P) (tableKey Q) with h | h | h
  · have e := (affineRecordKey_lt_iff number S P Q).mpr h
    rw [he] at e
    exact (lt_irrefl _ e).elim
  · exact h
  · have e := (affineRecordKey_lt_iff number S Q P).mpr h
    rw [he] at e
    exact (lt_irrefl _ e).elim

theorem replaceRecordsCount_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{a,0} w)
    (j : Fin S.tables.length) (children : List TableRecord)
    (hchildren : ∀ R, R ∈ children ↔ ∃ P ∈ ExplicitCSPTablesSpec.weakenings S.operations S.tables[j],
      affineTableRecord number S P = R) :
    (replaceRecordsCount (affineRecordKey number) (recordOf number S).tables j.val children).1 =
      (LearningSpec.replaceExplicit S.operations (occurrenceOrder (U := S.domains)) S.tables j).map
        (affineTableRecord number S) := by
  let key := affineRecordKey number
  let encode := affineTableRecord number S
  let records := (recordOf number S).tables.eraseIdx j.val ++ children
  have hsorted := orderRecordsCount_sorted key (affineRecordKey_injective number) records
  have hinj : Function.Injective (List.map key) :=
    List.map_injective_iff.mpr (affineRecordKey_injective number)
  apply hinj
  apply List.SortedLT.eq_of_mem_iff
  · exact (List.pairwise_map.mpr hsorted).sortedLT
  · rw [List.map_map]
    apply (List.pairwise_map.mpr ?_).sortedLT
    exact (ordered_occurrence S (ExplicitCSPTablesSpec.replaceOne S.operations S.tables j)).imp
      (fun {P Q} h => (affineRecordKey_lt_iff number S P Q).mpr h)
  intro x
  simp only [replaceRecordsCount, List.mem_map]
  constructor
  · rintro ⟨R, hR, rfl⟩
    have hr := (mem_orderRecordsCount key (affineRecordKey_injective number) R records).mp hR
    change R ∈ (S.tables.map encode).eraseIdx j.val ++ children at hr
    rw [List.eraseIdx_map, List.mem_append, List.mem_map, hchildren] at hr
    rcases hr with ⟨P, hP, rfl⟩ | ⟨P, hP, rfl⟩ <;>
      refine ⟨encode P, ⟨P, ?_, rfl⟩, rfl⟩
    · apply (occurrenceOrder.complete _ P).mpr
      exact Finset.mem_union.mpr (Or.inl (List.mem_toFinset.mpr hP))
    · apply (occurrenceOrder.complete _ P).mpr
      exact Finset.mem_union.mpr (Or.inr hP)
  · rintro ⟨R, ⟨P, hP, rfl⟩, rfl⟩
    refine ⟨encode P, (mem_orderRecordsCount key (affineRecordKey_injective number) _ records).mpr ?_, rfl⟩
    change encode P ∈ (S.tables.map encode).eraseIdx j.val ++ children
    rw [List.eraseIdx_map, List.mem_append, List.mem_map, hchildren]
    have hh := (occurrenceOrder.complete _ P).mp hP
    rcases Finset.mem_union.mp hh with hh | hh
    · exact Or.inl ⟨P, List.mem_toFinset.mp hh, rfl⟩
    · exact Or.inr ⟨P, hh, rfl⟩

/-- Perform the replacement on a frame record using the children obtained
from the bounded-scope computation. -/
def replaceAffineFrameCount (number : A ≃ Fin (Fintype.card A))
    (R : FrameRecord) (j : Nat) (children : List TableRecord) : FrameRecord × Nat :=
  let out := replaceRecordsCount (affineRecordKey number) R.tables j children
  ({ R with tables := out.1 }, out.2)

theorem replaceAffineFrameCount_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{a,0} w) (j : Fin S.tables.length) (children : List TableRecord)
    (hchildren : ∀ R, R ∈ children ↔ ∃ P ∈ ExplicitCSPTablesSpec.weakenings S.operations S.tables[j],
      affineTableRecord number S P = R) :
    (replaceAffineFrameCount number (recordOf number S) j.val children).1 =
      recordOf number { S with tables := (LearningSpec.replaceExplicit S.operations
        (occurrenceOrder (U := S.domains)) S.tables j) } := by
  unfold replaceAffineFrameCount
  dsimp only
  rw [replaceRecordsCount_recordOf number S j children hchildren]
  rfl

end RecordKeys

section BoundedLookup

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe b
open FrameLocalTablesSpec (RawTable rawWord rawBound decodeRaw orderedRows tokens)
open TimeModelSpec (Word readUnary)
open ExplicitCSPTablesSpec (weakenings)
open private readUnary_append from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

variable {A : Type b} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def localFrame {r : Nat} (T : RawTable A r)
    (h : ∀ i, Frame.operationClosed (w := w) (T.domains i)) : Frame.{b,0} w :=
  ⟨Fin r, inferInstance, inferInstance, T.domains, fun i => (h i).subuniverse, [T.table]⟩

/-- The output uses positions in the original scope; a sequential scope
lookup can change those positions back to the global variable identifiers. -/
def localWeakeningRecords (number : A ≃ Fin (Fintype.card A))
    {r : Nat} (T : RawTable A r) (closed : ∀ i, Frame.operationClosed (w := w) (T.domains i)) :
    List TableRecord :=
  ((occurrenceOrder (U := T.domains)).list
    (weakenings (localFrame T closed).operations T.table)).map fun Q =>
      ⟨(Q.scope.sort (· ≤ ·)).map Fin.val, (orderedRows Q).map (tokens number)⟩

/-- The finite control lookup reads only the domains and rows of one
bounded scope. The global scope identifiers stay outside this operation. -/
noncomputable def localWeakeningLookup (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) : Word :=
  if input.length ≤ rawBound (Fintype.card A) k then
    match readUnary input with
    | none => []
    | some (r, _) =>
      if r ≤ k then
        match decodeRaw number r input with
        | none => []
        | some T =>
          if closed : ∀ i, Frame.operationClosed (w := w) (T.domains i) then
            writeList writeTable (localWeakeningRecords number T closed)
          else []
      else []
  else []

theorem localWeakeningLookup_time (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    FrameLocalTablesSpec.RetainingTime (localWeakeningLookup number w k) :=
  FrameLocalTables.finiteLookupTime (rawBound (Fintype.card A) k) _ (by
    intro input h
    simp [localWeakeningLookup, Nat.not_le_of_lt h])

theorem localWeakeningLookup_written (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) {k r : Nat} (T : RawTable A r) (hr : r ≤ k)
    (closed : ∀ i, Frame.operationClosed (w := w) (T.domains i)) :
    localWeakeningLookup number w k (rawWord number T) =
      writeList writeTable (localWeakeningRecords number T closed) := by
  have hsize := (FrameLocalTables.localWordBounds number).2 k r T hr
  have hdecode := (FrameLocalTables.localRoundTrips number).1 _ T
  have hread : readUnary (rawWord number T) =
      some (r, (List.ofFn T.domains).flatMap (FrameLocalTablesSpec.domainWord number) ++
        FrameLocalTablesSpec.rowsWord number (orderedRows T.table)) := by
    simp [rawWord, FrameLocalTablesSpec.counted, List.append_assoc,
      readUnary_append]
  simp [localWeakeningLookup, hsize, hread, hr, hdecode, closed]

open ExplicitCSPTablesSpec (strictRows compatibleRows closedRows normalize isFull)
open private relabelRow relabelRow_val relabelRow_key sorted_indices
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

private def scopePositions (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    Fin P.scope.card ≃o P.scope :=
  P.scope.orderIsoOfFin rfl

private def coordinateDomains (S : Frame.{b,0} w) (P : ExplicitTable S.D)
    (i : Fin P.scope.card) : Finset A :=
  S.domains (scopePositions S P i).val

private def coordinateOrder (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    (Finset.univ : Finset (Fin P.scope.card)) ≃o P.scope where
  toFun i := scopePositions S P i.val
  invFun j := ⟨(scopePositions S P).symm j, Finset.mem_univ _⟩
  left_inv i := Subtype.ext ((scopePositions S P).symm_apply_apply i.val)
  right_inv j := (scopePositions S P).apply_symm_apply j
  map_rel_iff' := (scopePositions S P).le_iff_le

private def scopeRowEquiv (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    ScopeTuple (Domains (coordinateDomains S P)) (Finset.univ : Finset (Fin P.scope.card)) ≃
      ScopeTuple S.D P.scope :=
  relabelRow (coordinateOrder S P) (fun _ => rfl)

private def localScopeTable (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    RawTable A P.scope.card :=
  ⟨coordinateDomains S P, P.rows.map (scopeRowEquiv S P).symm.toEmbedding⟩

private theorem coordinateDomains_closed (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    ∀ i, Frame.operationClosed (w := w) (coordinateDomains S P i) := by
  intro i x
  exact S.closed (scopePositions S P i).val () (fun j => (x j).val)
    (fun j => (x j).property)

private theorem scopeRowEquiv_val (S : Frame.{b,0} w) (P : ExplicitTable S.D)
    (row : ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card))) (i : Finset.univ) :
    (scopeRowEquiv S P row (coordinateOrder S P i)).val = (row i).val :=
  relabelRow_val _ _ _ _

private theorem coordinate_closedRows (S : Frame.{b,0} w) (P : ExplicitTable S.D)
    (R : Finset (ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card)))) :
    let T : RawTable A P.scope.card := ⟨coordinateDomains S P, R⟩
    closedRows (localFrame T (coordinateDomains_closed S P)).operations T.table ↔
      closedRows S.operations ⟨P.scope, R.map (scopeRowEquiv S P).toEmbedding⟩ := by
  dsimp only
  let T : RawTable A P.scope.card := ⟨coordinateDomains S P, R⟩
  let f : DomainOperations (Domains (coordinateDomains S P)) m :=
    (localFrame T (coordinateDomains_closed S P)).operations
  let e := scopeRowEquiv S P
  have equiv_eval (a : Fin m → ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card))) :
      e (fun i => f i.val (fun j => a j i)) = fun i => S.operations i.val (fun j => e (a j) i) := by
    funext i
    obtain ⟨j, rfl⟩ := (coordinateOrder S P).surjective i
    apply Subtype.ext
    change (scopeRowEquiv S P (fun i => f i.val (fun j => a j i))
      (coordinateOrder S P j)).val = _
    rw [scopeRowEquiv_val]
    change w (fun l => (a l j).val) =
      w (fun l => (scopeRowEquiv S P (a l) (coordinateOrder S P j)).val)
    congr 1
    funext l
    rw [scopeRowEquiv_val]
  have mem_map (r : ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card))) :
      e r ∈ R.map e.toEmbedding ↔ r ∈ R := by
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
  change (∀ a : Fin m → ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card)),
      (∀ j, a j ∈ R) →
      ((fun i => f i.val (fun j => a j i)) :
        ScopeTuple (Domains (coordinateDomains S P)) (Finset.univ : Finset (Fin P.scope.card))) ∈ R) ↔
    (∀ a : Fin m → ScopeTuple S.D P.scope, (∀ j, a j ∈ R.map e.toEmbedding) →
      ((fun i => S.operations i.val (fun j => a j i)) : ScopeTuple S.D P.scope) ∈ R.map e.toEmbedding)
  constructor
  · intro h a ha
    let b := fun j => e.symm (a j)
    have eb (j) : e (b j) = a j := e.apply_symm_apply _
    have hb (j) : b j ∈ R := (mem_map _).mp (eb j ▸ ha j : e (b j) ∈ R.map e.toEmbedding)
    change ((fun i => S.operations i.val (fun j => a j i)) : ScopeTuple S.D P.scope) ∈ R.map e.toEmbedding
    have hEval : (fun i : P.scope => S.operations i.val (fun j => a j i)) =
        e (fun i => f i.val (fun j => b j i)) := by
      rw [equiv_eval]
      simp only [eb]
    rw [hEval, mem_map]
    exact h b hb
  · intro h a ha
    have hh := h (fun j => e (a j)) (fun j => (mem_map _).mpr (ha j))
    change ((fun i => S.operations i.val (fun j => e (a j) i)) : ScopeTuple S.D P.scope) ∈ R.map e.toEmbedding at hh
    rw [← equiv_eval, mem_map] at hh
    exact hh

private theorem coordinate_rows_inverse (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    (localScopeTable S P).rows.map (scopeRowEquiv S P).toEmbedding = P.rows := by
  ext r
  simp [localScopeTable, Finset.mem_map_equiv]

private theorem coordinate_strictRows (S : Frame.{b,0} w) (P : ExplicitTable S.D)
    (R : Finset (ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card)))) :
    R ∈ strictRows (localFrame (localScopeTable S P) (coordinateDomains_closed S P)).operations
      (localScopeTable S P).table ↔
    R.map (scopeRowEquiv S P).toEmbedding ∈ strictRows S.operations P := by
  let T := localScopeTable S P
  let f : DomainOperations (Domains (coordinateDomains S P)) m :=
    (localFrame T (coordinateDomains_closed S P)).operations
  change R ∈ (compatibleRows f (Finset.univ : Finset (Fin P.scope.card))).filter (T.rows ⊂ ·) ↔ _
  simp only [strictRows, compatibleRows, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and]
  apply and_congr
  · exact coordinate_closedRows S P R
  · change (localScopeTable S P).rows ⊂ R ↔ P.rows ⊂ R.map (scopeRowEquiv S P).toEmbedding
    rw [← coordinate_rows_inverse S P, Finset.map_ssubset_map]

private theorem scopeRows_key (S : Frame.{b,0} w) (P : ExplicitTable S.D)
    (R : Finset (ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card)))) :
    let T : RawTable A P.scope.card := ⟨coordinateDomains S P, R⟩
    orderedRows T.table = orderedRows
      (U := S.domains) ⟨P.scope, R.map (scopeRowEquiv S P).toEmbedding⟩ := by
  dsimp only
  change (R.image rowKey).sort (· ≤ ·) =
    ((R.map (scopeRowEquiv S P).toEmbedding).image rowKey).sort (· ≤ ·)
  rw [Finset.map_eq_image, Finset.image_image]
  congr 2
  funext row
  exact (relabelRow_key (coordinateOrder S P) (fun _ => rfl) row).symm

private def localRecord (number : A ≃ Fin (Fintype.card A))
    {r : Nat} {U : Fin r → Finset A} (Q : ExplicitTable (Domains U)) : TableRecord :=
  ⟨(Q.scope.sort (· ≤ ·)).map Fin.val, (orderedRows Q).map (tokens number)⟩

/-- Recover a child's sorted global scope by looking up its local positions
in the original table's sorted scope. -/
def relabelWeakeningRecord (scope : List Nat) (child : TableRecord) : Option TableRecord := do
  let positions ← child.scope.mapM (fun j => scope[j]?)
  pure ⟨positions, child.rows⟩

private theorem coordinates_ofFn (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    List.ofFn (fun i => (scopePositions S P i).val) = P.scope.sort (· ≤ ·) := by
  let f : P.scope ↪ S.Variable := Function.Embedding.subtype _
  have hmap : (Finset.univ : Finset P.scope).map f = P.scope := by
    ext x
    simp [Finset.mem_map, f]
  have hscope : ((Finset.univ : Finset P.scope).sort (· ≤ ·)).map Subtype.val =
      P.scope.sort (· ≤ ·) := by
    exact (Finset.map_sort f Finset.univ (· ≤ ·) (· ≤ ·)
      (fun _ _ _ _ => Iff.rfl)).trans (congrArg (fun U => U.sort (· ≤ ·)) hmap)
  have hpos : (List.finRange P.scope.card).map (scopePositions S P) =
      (Finset.univ : Finset P.scope).sort (· ≤ ·) := by
    rw [← Fin.sort_univ]
    change ((Finset.univ : Finset (Fin P.scope.card)).sort (· ≤ ·)).map
      (scopePositions S P).toEquiv.toEmbedding = _
    rw [Finset.map_sort _ _ _ _ (fun _ _ _ _ => (scopePositions S P).le_iff_le.symm),
      Finset.map_univ_equiv]
  rw [List.ofFn_eq_map, ← hscope, ← hpos, List.map_map]
  rfl

private theorem mapM_ofFn_indices {X : Type*} {r : Nat} (f : Fin r → X)
    (xs : List (Fin r)) :
    (xs.map Fin.val).mapM (fun j => (List.ofFn f)[j]?) = some (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : (List.ofFn f)[x.val]? = some (f x) := by
      rw [List.getElem?_ofFn, dite_eq_left x.isLt]
    simp only [List.map_cons, List.mapM_cons, hx, pure, Option.bind_eq_bind, Option.bind_some, ih]

private theorem coordinate_normalize_record (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{b,0} w) (P : ExplicitTable S.D)
    (R : Finset (ScopeTuple (Domains (coordinateDomains S P))
      (Finset.univ : Finset (Fin P.scope.card)))) :
    let T : RawTable A P.scope.card := ⟨coordinateDomains S P, R⟩
    let Q : ExplicitTable S.D := ⟨P.scope, R.map (scopeRowEquiv S P).toEmbedding⟩
    relabelWeakeningRecord (affineTableRecord number S P).scope (localRecord number (normalize T.table)) =
      some (affineTableRecord number S (normalize Q)) ∧
      (isFull (normalize T.table) ↔ isFull (normalize Q)) := by
  dsimp only
  let T : RawTable A P.scope.card := ⟨coordinateDomains S P, R⟩
  let Q : ExplicitTable S.D := ⟨P.scope, R.map (scopeRowEquiv S P).toEmbedding⟩
  have rel := FrameLocalTables.relabelCorrect T Q 0 (coordinateOrder S P)
    (fun _ => rfl) (scopeRows_key S P R)
  refine ⟨?_, rel.2.2.1⟩
  have hsub : (normalize Q).scope ⊆ P.scope := Finset.filter_subset _ _
  let f : Fin P.scope.card ↪ S.Variable :=
    ⟨fun i => (scopePositions S P i).val,
      fun _ _ h => (scopePositions S P).injective (Subtype.ext h)⟩
  have hmap : (normalize T.table).scope.map f = (normalize Q).scope := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
      exact (rel.1 ⟨i, Finset.mem_univ _⟩).mp hi
    · intro hx
      obtain ⟨i, hi⟩ := (scopePositions S P).surjective ⟨x, hsub hx⟩
      refine Finset.mem_map.mpr ⟨i, (rel.1 ⟨i, Finset.mem_univ _⟩).mpr ?_, congrArg Subtype.val hi⟩
      exact (congrArg Subtype.val hi).symm ▸ hx
  have hsort : ((normalize T.table).scope.sort (· ≤ ·)).map f =
      (normalize Q).scope.sort (· ≤ ·) := by
    have eq := Finset.map_sort f (normalize T.table).scope (· ≤ ·) (· ≤ ·)
      (fun i _ j _ => (scopePositions S P).le_iff_le.symm)
    rw [hmap] at eq
    exact eq
  have hinput : (affineTableRecord number S P).scope =
      List.ofFn (fun i : Fin P.scope.card => S.vars.idxOf (f i)) := by
    change (P.scope.sort (· ≤ ·)).map S.vars.idxOf = _
    rw [← coordinates_ofFn S P, List.map_ofFn]
    rfl
  change relabelWeakeningRecord _ (localRecord number (normalize T.table)) =
    some (affineTableRecord number S (normalize Q))
  unfold relabelWeakeningRecord localRecord
  simp only [hinput, mapM_ofFn_indices, Option.bind_eq_bind, Option.bind_some]
  change some ⟨((normalize T.table).scope.sort (· ≤ ·)).map (S.vars.idxOf ∘ f),
    (orderedRows (normalize T.table)).map (tokens number)⟩ =
      some (affineTableRecord number S (normalize Q))
  rw [← List.map_map, hsort, rel.2.1]
  rfl

private theorem mem_relabelWeakeningRecords (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{b,0} w) (P : ExplicitTable S.D) (record : TableRecord) :
    record ∈ (localWeakeningRecords number (localScopeTable S P)
      (coordinateDomains_closed S P)).filterMap
        (relabelWeakeningRecord (affineTableRecord number S P).scope) ↔
      ∃ Q ∈ weakenings S.operations P, affineTableRecord number S Q = record := by
  unfold localWeakeningRecords
  simp only [List.mem_filterMap, List.mem_map, occurrenceOrder.complete, exists_exists_and_eq_and]
  constructor
  · rintro ⟨Q, hQ, eQ⟩
    obtain ⟨⟨R, hR, rfl⟩, hfull⟩ := Finset.mem_filter.mp hQ |>.imp Finset.mem_image.mp id
    let T : ExplicitTable S.D := ⟨P.scope, R.map (scopeRowEquiv S P).toEmbedding⟩
    have hnorm := coordinate_normalize_record number S P R
    refine ⟨normalize T, Finset.mem_filter.mpr ⟨?_, mt hnorm.2.mpr hfull⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨_, (coordinate_strictRows S P R).mp hR, rfl⟩
    · exact Option.some.inj (hnorm.1.symm.trans eQ)
  · rintro ⟨Q, hQ, rfl⟩
    obtain ⟨⟨R, hR, rfl⟩, hfull⟩ := Finset.mem_filter.mp hQ |>.imp Finset.mem_image.mp id
    let e := scopeRowEquiv S P
    let R' := R.map e.symm.toEmbedding
    have eR : R'.map e.toEmbedding = R := by
      ext r
      simp [R', Finset.mem_map_equiv]
    have hnorm := coordinate_normalize_record number S P R'
    refine ⟨normalize (⟨coordinateDomains S P, R'⟩ : RawTable A P.scope.card).table,
      Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr
        ⟨R', (coordinate_strictRows S P R').mpr (eR.symm ▸ hR), rfl⟩
    · exact mt hnorm.2.mp (eR.symm ▸ hfull)
    · simpa only [eR, e, localRecord] using hnorm.1

private theorem scopeDomainToken_at (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{b,0} w) (x : S.Variable) :
    (recordOf number S).domains[S.vars.idxOf x]? =
      some (FrameLocalTablesSpec.domainTokens number (S.domains x)) := by
  have hindex : S.vars.idxOf x < S.vars.length :=
    List.idxOf_lt_length_of_mem ((Finset.mem_sort _).mpr (Finset.mem_univ x))
  change (S.vars.map (fun y => (S.values y).map (fun a => (number a.val).val)))[S.vars.idxOf x]? = _
  rw [List.getElem?_eq_getElem (by simpa using hindex), List.getElem_map,
    List.getElem_idxOf hindex]
  unfold FrameLocalTablesSpec.domainTokens tokens
  congr 1
  have e : (S.values x).map Subtype.val = (S.domains x).sort (· ≤ ·) := by
    let f : S.D x ↪ A := Function.Embedding.subtype _
    have hmap : (Finset.univ : Finset (S.D x)).map f = S.domains x := by
      ext a
      simp [Finset.mem_map, f]
    exact (Finset.map_sort f Finset.univ (· ≤ ·) (· ≤ ·)
      (fun _ _ _ _ => Iff.rfl)).trans (congrArg (fun U => U.sort (· ≤ ·)) hmap)
  rw [← e, List.map_map]
  rfl

private theorem rawScopeInput_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{b,0} w) (P : ExplicitTable S.D) :
    let R := recordOf number S
    let T := affineTableRecord number S P
    T.scope.mapM (fun j => R.domains[j]?) =
      some (List.ofFn fun i => FrameLocalTablesSpec.domainTokens number (coordinateDomains S P i)) ∧
    writeList (writeList TimeModelSpec.unary)
        (List.ofFn fun i => FrameLocalTablesSpec.domainTokens number (coordinateDomains S P i)) ++
      writeList (writeList TimeModelSpec.unary) T.rows = rawWord number (localScopeTable S P) := by
  dsimp only
  constructor
  · change ((P.scope.sort (· ≤ ·)).map S.vars.idxOf).mapM _ = _
    rw [← coordinates_ofFn S P, List.ofFn_eq_map, List.map_map, List.mapM_map, List.ofFn_eq_map]
    have hfun : (fun j => (recordOf number S).domains[j]?) ∘
        (S.vars.idxOf ∘ fun i => (scopePositions S P i).val) =
        (fun i => pure (f := Option) (FrameLocalTablesSpec.domainTokens number (coordinateDomains S P i))) :=
      funext fun i => scopeDomainToken_at number S (scopePositions S P i).val
    rw [hfun, List.mapM_pure]
    rfl
  · have he : (P.rows.map (scopeRowEquiv S P).symm.toEmbedding).map
        (scopeRowEquiv S P).toEmbedding = P.rows := by
      exact coordinate_rows_inverse S P
    have hrows := scopeRows_key S P (localScopeTable S P).rows
    change orderedRows (localScopeTable S P).table =
      orderedRows (U := S.domains) ⟨P.scope, (P.rows.map (scopeRowEquiv S P).symm.toEmbedding).map
        (scopeRowEquiv S P).toEmbedding⟩ at hrows
    rw [he] at hrows
    have hP : ({scope := P.scope, rows := P.rows} : ExplicitTable S.D) = P := by
      cases P
      rfl
    rw [hP] at hrows
    change _ ++ writeList (writeList TimeModelSpec.unary) ((orderedRows P).map (tokens number)) = _
    unfold rawWord FrameLocalTablesSpec.rowsWord
    rw [hrows]
    have hdom :
        (List.ofFn fun i => FrameLocalTablesSpec.domainTokens number (coordinateDomains S P i)) =
        (List.ofFn (localScopeTable S P).domains).map (FrameLocalTablesSpec.domainTokens number) := by
      rw [List.map_ofFn]
      rfl
    rw [hdom]
    simp only [writeList, FrameLocalTablesSpec.counted, List.length_map, List.flatMap_map]
    rfl

private theorem readCounted_writeList {V : Type} {f : V → Word}
    {g : Word → Option (V × Word)} (hg : ∀ x tail, g (f x ++ tail) = some (x, tail))
    (xs : List V) (rest : Word) : readCounted g (writeList f xs ++ rest) = some (xs, rest) := by
  unfold readCounted writeList
  rw [List.append_assoc, readUnary_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [TimeModelSpec.readList, List.append_assoc, hg, ih]

private theorem readTable_writeTable (T : TableRecord) (rest : Word) :
    readTable (writeTable T ++ rest) = some (T, rest) := by
  unfold readTable writeTable
  rw [List.append_assoc, readCounted_writeList readUnary_append]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [readCounted_writeList (readCounted_writeList readUnary_append)]
  cases T
  rfl

/-- Read a table's bounded domains, enumerate its local weakenings, then
restore the global identifiers for the unchanged comparison order. -/
noncomputable def affineWeakeningChildren (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (R : FrameRecord) (T : TableRecord) :
    Option (List TableRecord) := do
  let ds ← T.scope.mapM (fun j => R.domains[j]?)
  let raw := writeList (writeList TimeModelSpec.unary) ds ++
    writeList (writeList TimeModelSpec.unary) T.rows
  let (children, []) ← readCounted readTable (localWeakeningLookup number w k raw) | none
  pure (children.filterMap (relabelWeakeningRecord T.scope))

theorem affineWeakeningChildren_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{b,0} w) (P : ExplicitTable S.D) {k : Nat} (hk : P.scope.card ≤ k) :
    ∃ children,
      affineWeakeningChildren number w k (recordOf number S) (affineTableRecord number S P) =
        some children ∧
      ∀ record, record ∈ children ↔
        ∃ Q ∈ weakenings S.operations P, affineTableRecord number S Q = record := by
  have hraw := rawScopeInput_recordOf number S P
  refine ⟨_, ?_, mem_relabelWeakeningRecords number S P⟩
  unfold affineWeakeningChildren
  rw [hraw.1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hraw.2, localWeakeningLookup_written number w _ hk (coordinateDomains_closed S P)]
  have h := readCounted_writeList readTable_writeTable
    (localWeakeningRecords number (localScopeTable S P) (coordinateDomains_closed S P)) []
  rw [List.append_nil] at h
  rw [h]
  rfl

/-- Replace one occurrence of an explicit frame at its current ordinal index. -/
noncomputable def affineWeakeningTrial (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (R : FrameRecord) (j : Nat) :
    Option (FrameRecord × Nat) := do
  let T ← R.tables[j]?
  let children ← affineWeakeningChildren number w k R T
  pure (replaceAffineFrameCount number R j children)

theorem affineWeakeningTrial_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{b,0} w) (j : Fin S.tables.length) {k : Nat} (hk : (S.tables[j]).scope.card ≤ k) :
    ∃ comparisons, affineWeakeningTrial number w k (recordOf number S) j.val =
      some (recordOf number { S with tables := (LearningSpec.replaceExplicit S.operations
        (occurrenceOrder (U := S.domains)) S.tables j) }, comparisons) := by
  obtain ⟨children, hchildren, hmem⟩ := affineWeakeningChildren_recordOf number S S.tables[j] hk
  have hj : (recordOf number S).tables[j.val]? = some (affineTableRecord number S S.tables[j]) := by
    change (S.tables.map (affineTableRecord number S))[j.val]? = _
    rw [List.getElem?_eq_getElem (by simp), List.getElem_map]
    rfl
  refine ⟨(replaceAffineFrameCount number (recordOf number S) j.val children).2, ?_⟩
  unfold affineWeakeningTrial
  rw [hj]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [hchildren]
  simp only [Option.bind_some, Option.pure_def, Option.some.injEq]
  exact Prod.ext (replaceAffineFrameCount_recordOf number S j children hmem) rfl

/-- The lookup has at most one result for each candidate subset of local
rows, so the outgoing list has a template-dependent constant bound. -/
theorem localWeakeningRecords_length_le (number : A ≃ Fin (Fintype.card A))
    {k r : Nat} (T : RawTable A r) (hr : r ≤ k)
    (closed : ∀ i, Frame.operationClosed (w := w) (T.domains i)) :
    (localWeakeningRecords number T closed).length ≤ 2 ^ ((max 1 (Fintype.card A)) ^ k) := by
  let E := ScopeTuple (Domains T.domains) (Finset.univ : Finset (Fin r))
  let ops : DomainOperations (Domains T.domains) m := (localFrame T closed).operations
  let : LinearOrder (ExplicitTable (Domains T.domains)) :=
    LinearOrder.lift' tableKey tableKey_injective
  have hlen :
      (localWeakeningRecords number T closed).length = (weakenings ops T.table).card := by
    unfold localWeakeningRecords
    rw [List.length_map]
    exact Finset.length_sort _
  have hcard : (weakenings ops T.table).card ≤ 2 ^ Fintype.card E := by
    calc
      (weakenings ops T.table).card ≤
          ((strictRows ops T.table).image
            (fun R => normalize (⟨T.table.scope, R⟩ : ExplicitTable (Domains T.domains)))).card :=
        Finset.card_filter_le _ _
      _ ≤ (strictRows ops T.table).card := Finset.card_image_le
      _ ≤ (compatibleRows ops T.table.scope).card := Finset.card_filter_le _ _
      _ ≤ ((Finset.univ : Finset E).powerset).card := Finset.card_filter_le _ _
      _ = _ := by rw [Finset.card_powerset, Finset.card_univ]
  let row : E → Fin r → A := fun a i => (a ⟨i, Finset.mem_univ _⟩).val
  have hinj : Function.Injective row := by
    intro x y hxy
    funext j
    apply Subtype.ext
    exact congrFun hxy j.val
  have htuple := Fintype.card_le_of_injective row hinj
  rw [Fintype.card_fun, Fintype.card_fin] at htuple
  rw [hlen]
  apply hcard.trans
  exact Nat.pow_le_pow_right (by decide) <|
    htuple.trans <| (Nat.pow_le_pow_left (Nat.le_max_right _ _) _).trans <|
      Nat.pow_le_pow_right (lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)) hr

/-- For canonical inputs the replacement is exact, and the counted global
scan compares at most this many pairs of table keys. -/
theorem affineWeakeningTrial_comparisons (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{b,0} w) (j : Fin S.tables.length) {k : Nat} (hk : (S.tables[j]).scope.card ≤ k) :
    ∃ comparisons, affineWeakeningTrial number w k (recordOf number S) j.val =
      some (recordOf number { S with tables := (LearningSpec.replaceExplicit S.operations
        (occurrenceOrder (U := S.domains)) S.tables j) }, comparisons) ∧
      comparisons ≤ (S.tables.length - 1 + 2 ^ ((max 1 (Fintype.card A)) ^ k)) ^ 2 := by
  let P := S.tables[j]
  let T := localScopeTable S P
  let all := localWeakeningRecords number T (coordinateDomains_closed S P)
  let children := all.filterMap (relabelWeakeningRecord (affineTableRecord number S P).scope)
  have hchildren :
      affineWeakeningChildren number w k (recordOf number S) (affineTableRecord number S P) =
        some children := by
    have hraw := rawScopeInput_recordOf number S P
    unfold affineWeakeningChildren
    rw [hraw.1]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hraw.2, localWeakeningLookup_written number w _ hk (coordinateDomains_closed S P)]
    have h := readCounted_writeList readTable_writeTable all []
    rw [List.append_nil] at h
    rw [h]
    rfl
  have hmem := mem_relabelWeakeningRecords number S P
  have hj : (recordOf number S).tables[j.val]? = some (affineTableRecord number S P) := by
    change (S.tables.map (affineTableRecord number S))[j.val]? = _
    rw [List.getElem?_eq_getElem (by simp), List.getElem_map]
    rfl
  let R := recordOf number S
  refine ⟨(replaceAffineFrameCount number R j.val children).2, ?_, ?_⟩
  · unfold affineWeakeningTrial
    rw [hj]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [hchildren]
    simp only [Option.bind_some, Option.pure_def, Option.some.injEq]
    exact Prod.ext (replaceAffineFrameCount_recordOf number S j children hmem) rfl
  · change (replaceRecordsCount (affineRecordKey number) R.tables j.val children).2 ≤ _
    have e : R.tables.length = S.tables.length := List.length_map _
    let j' : Fin R.tables.length := ⟨j.val, e.symm ▸ j.isLt⟩
    have h := replaceRecordsCount_work (affineRecordKey number) R.tables j' children
    have hchild : children.length ≤ 2 ^ ((max 1 (Fintype.card A)) ^ k) :=
      (List.length_filterMap_le _ _).trans (localWeakeningRecords_length_le number T hk _)
    exact h.trans (Nat.pow_le_pow_left (by rw [e]; exact Nat.add_le_add_left hchild _) _)

end BoundedLookup

end WeakeningRoutines

section WeakeningKeyEncoding

open FrameEncodingSpec
open TimeModelSpec (Word unary)

private def lexicalListWord {X : Type*} (encode : X → Word) : List X → Word
  | [] => [false]
  | x :: xs => true :: (encode x ++ lexicalListWord encode xs)

private theorem consBit_lt_iff (a b : Bool) (as bs : Word) :
    a :: as < b :: bs ↔ a < b ∨ a = b ∧ as < bs :=
  List.cons_lex_cons_iff

private theorem unary_append_lt_iff (a b : Nat) (as bs : Word) :
    unary a ++ as < unary b ++ bs ↔ a < b ∨ a = b ∧ as < bs := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [unary]
    | succ b =>
      change false :: as < true :: (unary b ++ bs) ↔ _
      rw [consBit_lt_iff]
      simp
  | succ a ih =>
    cases b with
    | zero =>
      change true :: (unary a ++ as) < false :: bs ↔ _
      rw [consBit_lt_iff]
      simp
    | succ b =>
      change true :: (unary a ++ as) < true :: (unary b ++ bs) ↔ _
      rw [consBit_lt_iff]
      simpa only [lt_self_iff_false, true_and, false_or, Nat.succ_lt_succ_iff,
        Nat.succ.injEq] using ih b

private theorem lexicalListWord_append_lt_iff {X : Type*} [LinearOrder X]
    (encode : X → Word)
    (step : ∀ (a b : X) (as bs : Word),
      encode a ++ as < encode b ++ bs ↔ a < b ∨ a = b ∧ as < bs)
    (xs ys : List X) (as bs : Word) :
    lexicalListWord encode xs ++ as < lexicalListWord encode ys ++ bs ↔
      xs < ys ∨ xs = ys ∧ as < bs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simpa only [lexicalListWord, List.singleton_append, lt_self_iff_false, true_and,
        false_or] using (consBit_lt_iff false false as bs)
    | cons y ys =>
      simp [lexicalListWord, consBit_lt_iff]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp [lexicalListWord, consBit_lt_iff]
    | cons y ys =>
      simp only [lexicalListWord, List.cons_append, consBit_lt_iff, lt_self_iff_false,
        true_and, false_or, List.append_assoc, step, ih ys, List.cons.injEq]
      change x < y ∨ x = y ∧ (xs < ys ∨ xs = ys ∧ as < bs) ↔
        List.Lex (· < ·) (x :: xs) (y :: ys) ∨ (x = y ∧ xs = ys) ∧ as < bs
      rw [List.cons_lex_cons_iff]
      tauto

private theorem lexicalListWord_lt_iff {X : Type*} [LinearOrder X]
    (encode : X → Word)
    (step : ∀ (a b : X) (as bs : Word),
      encode a ++ as < encode b ++ bs ↔ a < b ∨ a = b ∧ as < bs)
    (xs ys : List X) :
    lexicalListWord encode xs < lexicalListWord encode ys ↔ xs < ys := by
  simpa using lexicalListWord_append_lt_iff encode step xs ys [] []

/-- An order-preserving sequence of Boolean fields for comparing table
keys using the existing sequential word comparator. -/
def affineRecordKeyWord {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (T : TableRecord) : Word :=
  lexicalListWord unary T.scope ++
    lexicalListWord (lexicalListWord unary) (T.rows.map (List.map (carrierTokenRank number)))

theorem affineRecordKeyWord_lt_iff {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (P Q : TableRecord) :
    affineRecordKeyWord number P < affineRecordKeyWord number Q ↔
      affineRecordKey number P < affineRecordKey number Q := by
  unfold affineRecordKeyWord affineRecordKey
  rw [lexicalListWord_append_lt_iff unary unary_append_lt_iff,
    lexicalListWord_lt_iff _ (lexicalListWord_append_lt_iff unary unary_append_lt_iff),
    Prod.Lex.toLex_lt_toLex]

private theorem word_compare_lt_iff (xs ys : Word) :
    compare xs ys = .lt ↔ xs < ys := by
  change List.compareLex compare xs ys = .lt ↔ _
  induction xs generalizing ys with
  | nil => cases ys <;> simp [List.compareLex]
  | cons x xs ih =>
    cases ys with
    | nil => simp [List.compareLex]
    | cons y ys =>
      rw [List.compareLex_cons_cons, consBit_lt_iff]
      have hft : compare false true = .lt := rfl
      have htf : compare true false = .gt := rfl
      cases x <;> cases y <;> simp [ih, hft, htf]

theorem affineRecordKeyWord_compare_lt {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (P Q : TableRecord) :
    compare (affineRecordKeyWord number P) (affineRecordKeyWord number Q) = .lt ↔
      affineRecordKey number P < affineRecordKey number Q :=
  (word_compare_lt_iff _ _).trans (affineRecordKeyWord_lt_iff number P Q)

private theorem lexicalListWord_length {X : Type*} (encode : X → Word) (xs : List X) :
    (lexicalListWord encode xs).length = (writeList encode xs).length := by
  have un (n : Nat) : (unary n).length = n + 1 := by simp [unary]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [lexicalListWord, writeList, List.length_cons, List.length_append, List.flatMap_cons,
      un] at ih ⊢
    omega

private theorem writeList_length_of_pointwise_le {X : Type*} {encode decode : X → Word}
    (c : Nat) (h : ∀ a, (encode a).length ≤ c * (decode a).length) (hc : 1 ≤ c) (xs : List X) :
    (writeList encode xs).length ≤ c * (writeList decode xs).length := by
  have un (n : Nat) : (unary n).length ≤ c * (unary n).length := by
    nth_rewrite 1 [← Nat.one_mul (unary n).length]
    exact Nat.mul_le_mul_right _ hc
  unfold writeList
  simp only [List.length_append, Nat.mul_add]
  apply Nat.add_le_add (un xs.length)
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, Nat.mul_add]
    exact Nat.add_le_add (h x) ih

private theorem unary_token_rank_length_le {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (i : Nat) :
    (unary (carrierTokenRank number i)).length ≤
      (Fintype.card A + 1) * (unary i).length := by
  by_cases hi : i < Fintype.card A
  · unfold carrierTokenRank
    rw [dite_eq_left hi]
    simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
    have hvalid := ((Fintype.orderIsoFinOfCardEq A rfl).symm (number.symm ⟨i, hi⟩)).isLt
    have hlen' : 1 ≤ i + 1 := by omega
    have hw' := Nat.mul_le_mul_left (Fintype.card A + 1) hlen'
    change ((Fintype.orderIsoFinOfCardEq A rfl).symm (number.symm ⟨i, hi⟩)).val + 1 ≤ _
    rw [Nat.mul_one] at hw'
    omega
  · rw [carrierTokenRank, dite_eq_right hi]
    nth_rewrite 1 [← Nat.one_mul (unary i).length]
    exact Nat.mul_le_mul_right _ (by omega)

theorem affineRecordKeyWord_length_le {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (T : TableRecord) :
    (affineRecordKeyWord number T).length ≤ (Fintype.card A + 1) * (writeTable T).length := by
  unfold affineRecordKeyWord writeTable
  simp only [List.length_append, lexicalListWord_length, Nat.mul_add]
  apply Nat.add_le_add
  · nth_rewrite 1 [← Nat.one_mul (writeList unary T.scope).length]
    exact Nat.mul_le_mul_right _ (by omega)
  · have hrow (r : List Nat) : (lexicalListWord unary (r.map (carrierTokenRank number))).length ≤
        (Fintype.card A + 1) * (writeList unary r).length := by
      rw [lexicalListWord_length]
      simp only [writeList, List.length_map, List.flatMap_map]
      exact writeList_length_of_pointwise_le _ (unary_token_rank_length_le number) (by omega) r
    have h := writeList_length_of_pointwise_le _ hrow (by omega) T.rows
    simpa only [writeList, List.length_map, List.flatMap_map] using h

end WeakeningKeyEncoding

section EncodedKey

open FrameEncoding
open FrameLocalTablesSpec (rawBound)
open FrameWordScans (polyTime_comp)
open private fields fieldsTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readValues_exact readValueLists_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

variable {A : Type*} [Fintype A] [LinearOrder A]
variable {m : Nat} {w : (Fin m → A) → A}

private theorem scopeBits_append_lt_iff (xs ys : List Nat) :
    xs.flatMap unary < ys.flatMap unary ↔ xs < ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons y ys =>
      change [] < unary y ++ ys.flatMap unary ↔ ([] : List Nat) < y :: ys
      cases y <;> simp [unary, List.replicate_succ]
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons, unary_append_lt_iff, ih]
      exact List.cons_lex_cons_iff.symm

private theorem pairBits_lt_iff (x y u v : Word) :
    separatePair (x, u) < separatePair (y, v) ↔ x < y ∨ x = y ∧ u < v := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [separatePair]
    | cons b bs => simp [separatePair, consBit_lt_iff]
  | cons a as ih =>
    cases y with
    | nil => simp [separatePair, consBit_lt_iff]
    | cons b bs =>
      change true :: a :: separatePair (as, u) < true :: b :: separatePair (bs, v) ↔ _
      simp only [consBit_lt_iff, lt_self_iff_false, true_and, false_or, ih bs, List.cons.injEq]
      tauto

private def rowsKey (number : A ≃ Fin (Fintype.card A)) (rows : List (List Nat)) : Word :=
  lexicalListWord (lexicalListWord unary) (rows.map (List.map (carrierTokenRank number)))

private theorem rowsKey_lt_iff (number : A ≃ Fin (Fintype.card A))
    (rs ts : List (List Nat)) :
    rowsKey number rs < rowsKey number ts ↔
      rs.map (List.map (carrierTokenRank number)) <
        ts.map (List.map (carrierTokenRank number)) :=
  lexicalListWord_lt_iff _ (lexicalListWord_append_lt_iff unary unary_append_lt_iff) _ _

private theorem scopeBits_injective : Function.Injective (fun xs : List Nat => xs.flatMap unary) :=
  fun xs ys h => by
    rcases lt_trichotomy xs ys with hlt | he | hgt
    · exact (ne_of_lt ((scopeBits_append_lt_iff _ _).mpr hlt) h).elim
    · exact he
    · exact (ne_of_gt ((scopeBits_append_lt_iff _ _).mpr hgt) h).elim

private def rowKeyLookup (number : A ≃ Fin (Fintype.card A)) (bound : Nat) (input : Word) : Word :=
  if input.length ≤ bound then
    match FrameEncodingSpec.readCounted (FrameEncodingSpec.readCounted readUnary) input with
    | some (rows, []) => rowsKey number rows
    | _ => []
  else []

private theorem rowKeyLookupTime (number : A ≃ Fin (Fintype.card A)) (bound : Nat) :
    polyTime id id (rowKeyLookup number bound) :=
  polyTime_comp
    (FrameLocalTables.finiteLookupTime bound (rowKeyLookup number bound) (fun input h =>
      by simp [rowKeyLookup, Nat.not_le_of_lt h])) RetainedPair.secondTime

private theorem rowKeyLookup_written (number : A ≃ Fin (Fintype.card A))
    (bound : Nat) (rows : List (List Nat)) (h : (writeList (writeList unary) rows).length ≤ bound) :
    rowKeyLookup number bound (writeList (writeList unary) rows) = rowsKey number rows := by
  rw [rowKeyLookup, ite_eq_left h]
  have hp := (readValueLists_exact rows (writeList (writeList unary) rows) []).mpr (by simp)
  rw [hp]

/-- Sortable records carry their original table word as payload. The key
encodes only scope ordinals and rows converted to carrier order. -/
def sortableTable (number : A ≃ Fin (Fintype.card A)) (k : Nat) (T : TableRecord) : Word :=
  separatePair (separatePair (T.scope.flatMap unary,
    rowKeyLookup number (rawBound (Fintype.card A) k) (writeList (writeList unary) T.rows)),
    writeTable T)

theorem sortableTable_lt_iff (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (P Q : TableRecord)
    (hp : (writeList (writeList unary) P.rows).length ≤ rawBound (Fintype.card A) k)
    (hq : (writeList (writeList unary) Q.rows).length ≤ rawBound (Fintype.card A) k) :
    sortableTable number k P < sortableTable number k Q ↔
      affineRecordKey number P < affineRecordKey number Q := by
  unfold sortableTable
  rw [rowKeyLookup_written _ _ _ hp, rowKeyLookup_written _ _ _ hq]
  let encode : TableRecord → Word := fun T => separatePair (T.scope.flatMap unary, rowsKey number T.rows)
  have hlt (X Y : TableRecord) : encode X < encode Y ↔ affineRecordKey number X < affineRecordKey number Y := by
    simp only [encode, pairBits_lt_iff, scopeBits_append_lt_iff, scopeBits_injective.eq_iff,
      rowsKey_lt_iff, affineRecordKey, Prod.Lex.toLex_lt_toLex]
  have he : Function.Injective encode := by
    intro X Y h
    apply affineRecordKey_injective number
    rcases lt_trichotomy (affineRecordKey number X) (affineRecordKey number Y) with hl | he | hg
    · exact (ne_of_lt ((hlt _ _).mpr hl) h).elim
    · exact he
    · exact (ne_of_gt ((hlt _ _).mpr hg) h).elim
  change separatePair (encode P, writeTable P) < separatePair (encode Q, writeTable Q) ↔ _
  rw [pairBits_lt_iff, hlt, he.eq_iff]
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · exact h
    · exact (lt_irrefl _ h).elim
  · exact Or.inl

private theorem separatePair_injective : Function.Injective separatePair := by
  intro x y h
  have hx : FrameWordScansSpec.readSeparatePair (separatePair x) = some x := by
    rcases x with ⟨a, b⟩
    exact (FrameWordScans.separatePairCodec _ a b).mpr rfl
  have hy : FrameWordScansSpec.readSeparatePair (separatePair y) = some y := by
    rcases y with ⟨a, b⟩
    exact (FrameWordScans.separatePairCodec _ a b).mpr rfl
  rw [h, hy] at hx
  exact (Option.some.inj hx).symm

theorem sortableTable_injective (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    Function.Injective (sortableTable number k) := by
  intro X Y h
  have he := congrArg Prod.snd (separatePair_injective h)
  have hX := readTable_writeTable X []
  have hY := readTable_writeTable Y []
  simp only [List.append_nil] at hX hY
  change writeTable X = writeTable Y at he
  rw [he, hY] at hX
  exact (congrArg Prod.fst (Option.some.inj hX)).symm

theorem sortableTableTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime writeTable (sortableTable number k) (id : TableRecord → TableRecord) := by
  let rowsCodec := writeList (writeList unary)
  let both (T : TableRecord) := (T.scope, T.rows)
  have hscope : polyTime fields id (fun T : TableRecord => T.scope.flatMap unary) :=
    RetainedPair.reencode both (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp (ScopeMask.pairFirst (writeList unary) rowsCodec) ScopeMask.scopePayloadTime)
  have hrows : polyTime fields id (fun T => rowKeyLookup number (rawBound (Fintype.card A) k)
      (rowsCodec T.rows)) :=
    RetainedPair.reencode both (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp (ScopeMask.pairSecond (writeList unary) rowsCodec)
        (RetainedPair.reencode rowsCodec (fun _ => rfl) (fun _ => rfl) (rowKeyLookupTime number _)))
  have hkey := polyTime_comp fieldsTime (RetainedPair.fanout hscope hrows)
  have hself : polyTime (id : Word → Word) id id :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have htable : polyTime writeTable id writeTable :=
    RetainedPair.reencode writeTable (fun _ => rfl) (fun _ => rfl) hself
  exact RetainedPair.reencode (id : TableRecord → TableRecord) (eb := separatePair)
    (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout (eb := separatePair) (ec := (id : Word → Word)) hkey htable)

/-- For bounded tables the row field fits the fixed-control lookup,
independently of the sizes of the global variable ordinals. -/
theorem affineTableRecord_rows_bound (number : A ≃ Fin (Fintype.card A))
    (S : FiniteDecisionSpec.Frame.{_,0} w)
    (T : ExplicitTable S.D) {k : Nat} (hk : T.scope.card ≤ k) :
    (writeList (writeList unary) (affineTableRecord number S T).rows).length ≤
      rawBound (Fintype.card A) k := by
  have hraw := (rawScopeInput_recordOf number S T).2
  have hsize := (FrameLocalTables.localWordBounds number).2 k _ (localScopeTable S T) hk
  rw [← hraw] at hsize
  exact (Nat.le_add_left _ _).trans (by simpa only [List.length_append] using hsize)

end EncodedKey

section MachineBounds

open Turing
open Polynomial (C X)

theorem machineBounds_of_polyTime {run : Word → Word}
    (htime : polyTime id id run) : AffineWeakeningWordsSpec.MachineBounds run := by
  obtain ⟨M, hfinite⟩ := htime
  obtain ⟨writes, hwrites⟩ := FrameWordScans.programStackSize M.tm
  refine ⟨M, hfinite, X + C writes * M.time, ?_⟩
  intro input steps c hsteps hreach p
  have hstart : ((initList M.tm (input.map M.inputAlphabet.symm)).stk p).length ≤ input.length := by
    by_cases hp : p = M.tm.k₀
    · subst p
      simp [initList]
    · simp [initList, hp]
  have h := hwrites hreach p
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  exact h.trans (Nat.add_le_add hstart (Nat.mul_le_mul_left writes hsteps))

end MachineBounds

section RecordAssembly

open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open private readTable_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact readList_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

variable {A : Type*} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

private def rowsFit (k : Nat) (T : TableRecord) : Prop :=
  (writeList (writeList unary) T.rows).length ≤ FrameLocalTablesSpec.rawBound (Fintype.card A) k

theorem orderedSortable_eq (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (xs : List TableRecord) (hxs : ∀ T ∈ xs, rowsFit (A := A) k T) :
    (orderRecordsCount id (xs.map (sortableTable number k))).1 =
      ((orderRecordsCount (affineRecordKey number) xs).1).map (sortableTable number k) := by
  let key := affineRecordKey number
  let encode := sortableTable number k
  let output := (orderRecordsCount key xs).1
  have hinj := sortableTable_injective number k
  have hmem (T : TableRecord) : T ∈ output ↔ T ∈ xs :=
    mem_orderRecordsCount key (affineRecordKey_injective number) T xs
  change (orderRecordsCount id (xs.map encode)).1 = output.map encode
  apply List.SortedLT.eq_of_mem_iff
  · exact (orderRecordsCount_sorted id Function.injective_id (xs.map encode)).sortedLT
  · apply (List.pairwise_map.mpr ?_).sortedLT
    refine List.Pairwise.imp_of_mem ?_ (orderRecordsCount_sorted key
      (affineRecordKey_injective number) xs)
    intro P Q hP hQ hpq
    exact (sortableTable_lt_iff number k P Q (hxs P ((hmem P).mp hP))
      (hxs Q ((hmem Q).mp hQ))).mpr hpq
  intro item
  rw [mem_orderRecordsCount id Function.injective_id]
  simp only [List.mem_map]
  exact exists_congr (fun T => and_congr_left_iff.mpr (fun _ => (hmem T).symm))

/-- Read and decorate one table without changing the following records. -/
def readSortable (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (_store input : Word) : Option (Word × Word) :=
  (readTable input).map fun (T, tail) => (sortableTable number k T, tail)

theorem readSortableTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime separatePair optionalPair (fun p : Word × Word => readSortable number k p.1 p.2) := by
  let decode : Word × Word → Option (TableRecord × Word) := fun p => readTable p.2
  let inputCodec (p : TableRecord × Word) := separatePair (writeTable p.1, p.2)
  let outputCodec (p : TableRecord × Word) := separatePair (sortableTable number k p.1, p.2)
  let tagged {X : Type} (f : X → Word) (p : Option X) := (p.map fun x => true :: f x).getD []
  have hread : polyTime separatePair (tagged inputCodec) decode := by
    have h := polyTime_comp RetainedPair.secondTime TablePrefix.splitTime
    refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
    intro p
    simp only [decode, TablePrefix.split, Function.comp_apply, id_eq]
    cases readTable p.2 with
    | none => rfl
    | some p => cases p; rfl
  have hpack : polyTime inputCodec outputCodec (id : TableRecord × Word → TableRecord × Word) :=
    RetainedPair.reencode (id : TableRecord × Word → TableRecord × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapLeftEncoded (sortableTableTime number k))
  have h := polyTime_comp hread (RetainedPair.mapOptionalTime hpack)
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  simp only [decode, readSortable, Function.comp_apply, id_eq]
  cases readTable p.2 with
  | none => rfl
  | some p => cases p; rfl

private theorem sortableTable_length (number : A ≃ Fin (Fintype.card A)) (k : Nat) (T : TableRecord) :
    (sortableTable number k T).length ≤ (2 * Fintype.card A + 8) * ((writeTable T).length + 1) := by
  let d := Fintype.card A
  have hr : (rowKeyLookup number (FrameLocalTablesSpec.rawBound d k)
      (writeList (writeList unary) T.rows)).length ≤ (d + 1) *
        (writeList (writeList unary) T.rows).length := by
    by_cases h : rowsFit (A := A) k T
    · rw [rowKeyLookup_written _ _ _ h]
      have hrow (r : List Nat) :
          (lexicalListWord unary (r.map (carrierTokenRank number))).length ≤
            (d + 1) * (writeList unary r).length := by
        rw [lexicalListWord_length]
        simp only [writeList, List.length_map, List.flatMap_map]
        exact writeList_length_of_pointwise_le _ (unary_token_rank_length_le number) (by omega) r
      have hb := writeList_length_of_pointwise_le _ hrow (by omega) T.rows
      unfold rowsKey
      rw [lexicalListWord_length]
      simpa only [writeList, List.length_map, List.flatMap_map] using hb
    · change ¬ ((writeList (writeList unary) T.rows).length ≤ FrameLocalTablesSpec.rawBound d k) at h
      simp [rowKeyLookup, h]
  change (separatePair (separatePair (T.scope.flatMap unary,
    rowKeyLookup number (FrameLocalTablesSpec.rawBound d k) (writeList (writeList unary) T.rows)),
    writeTable T)).length ≤ (2 * d + 8) * ((writeTable T).length + 1)
  rw [separatePair_length, separatePair_length]
  have hw : (writeTable T).length = (writeList unary T.scope).length +
      (writeList (writeList unary) T.rows).length := by simp [writeTable]
  have hs : (T.scope.flatMap unary).length ≤ (writeList unary T.scope).length := by
    simp [writeList]
  rw [hw]
  simp only [Nat.mul_add, Nat.mul_one]
  have a := Nat.mul_le_mul_right (writeList unary T.scope).length (show 5 ≤ 2 * d + 8 by omega)
  have b := Nat.mul_le_mul_right (writeList (writeList unary) T.rows).length
    (show 2 * (d + 1) + 1 ≤ 2 * d + 8 by omega)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at b
  have hr2 := Nat.mul_le_mul_left 2 hr
  omega

theorem collectSortableTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime optionalPair optionalPair (TableScan.collect (readSortable number k)) := by
  refine TableScan.collectTypedTime _ (2 * Fintype.card A + 8) ?_
    (TableScan.stepStateTime _ (readSortableTime number k))
  intro store input report tail h
  unfold readSortable at h
  obtain ⟨⟨T, rest⟩, hr, hd⟩ := Option.map_eq_some_iff.mp h
  change (sortableTable number k T, rest) = (report, tail) at hd
  injection hd with he ht
  subst report
  subst tail
  have hlen := congrArg List.length (readTable_exact.mp hr)
  simp only [List.length_append] at hlen
  exact ⟨by omega, (sortableTable_length number k T).trans
    (Nat.mul_le_mul_left _ (by omega))⟩

theorem collectSortable_written (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (store : Word) (xs : List TableRecord) :
    TableScan.collect (readSortable number k) (some (store, writeList writeTable xs)) =
      some (store, recordStream (xs.map (sortableTable number k))) := by
  have harray (tail : Word) :
      readList (readSortable number k store) xs.length (xs.flatMap writeTable ++ tail) =
        some (xs.map (sortableTable number k), tail) := by
    induction xs with
    | nil => rfl
    | cons T xs ih =>
      simp [readList, readSortable, List.append_assoc, readTable_writeTable, ih]
  unfold TableScan.collect writeList
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [show readUnary (unary xs.length ++ xs.flatMap writeTable) =
    some (xs.length, xs.flatMap writeTable) from readUnary_exact.mpr rfl]
  have he : readList (readSortable number k store) xs.length (xs.flatMap writeTable) =
      some (xs.map (sortableTable number k), []) := by simpa only [List.append_nil] using harray []
  simp [he]

end RecordAssembly

section ChildrenMachine

open FrameEncodingSpec (TableRecord recordOf writeList writeTable readCounted readTable)
open FrameLocalTablesSpec (RawTable rawBound rawWord)
open FrameEncoding
open FrameWordScansSpec (writeCounted)
open FrameWordScans (recordStream)
open TimeModelSpec (Word unary readUnary optionalPair separatePair polyTime pairWords)
open private lookupArgumentTime stagedTable_ordered stagedTable
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private constantTime presentTime taggedEncoding
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

universe childU

variable {A : Type childU} [Fintype A] [LinearOrder A] {m : Nat}

/-- The child mask is indexed by positions in the original scope; its row word
already has the order appropriate after the scope is filtered. -/
private def childMask (r : Nat) (T : TableRecord) : Word × Word :=
  (unary r ++ List.ofFn (fun i : Fin r => decide (i.val ∈ T.scope)),
    writeList (writeList unary) T.rows)

private noncomputable def childMaskAt (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k j : Nat) (input : Word) : Option (Word × Word) :=
  if input.length ≤ rawBound (Fintype.card A) k then do
    let (r, _) ← readUnary input
    let (children, []) ← readCounted readTable (localWeakeningLookup number w k input) | none
    let T ← children[j]?
    some (childMask r T)
  else none

private theorem childMaskAtTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k j : Nat) :
    polyTime (id : Word → Word) optionalPair (childMaskAt number w k j) := by
  have h : FrameLocalTablesSpec.RetainingTime (optionalPair ∘ childMaskAt number w k j) :=
    FrameLocalTables.finiteLookupTime (rawBound (Fintype.card A) k) _ (by
      intro input h
      simp [childMaskAt, Nat.not_le_of_lt h, TimeModelSpec.optionalPair])
  exact RetainedPair.reencode (id : Word → Word) (eb := id) (fun _ => rfl) (fun _ => rfl)
    (FrameWordScans.polyTime_comp h RetainedPair.secondTime)

private def childFields (p : List Nat × Option (Word × Word)) : Word × Word × Word :=
  (p.1.flatMap unary, (p.2.map Prod.fst).getD [], (p.2.map Prod.snd).getD [])

private def childMaskInput (p : List Nat × Option (Word × Word)) : Word :=
  separatePair (writeList unary p.1, optionalPair p.2)

private theorem childFieldsTime : polyTime childMaskInput ScopeMask.encodeFields childFields := by
  have hs := FrameWordScans.polyTime_comp
    (ScopeMask.pairFirst (writeList unary) optionalPair) ScopeMask.scopePayloadTime
  have hp := ScopeMask.pairSecond (writeList unary) optionalPair
  have hf : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)))
  have hr : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional RetainedPair.secondTime)
  have h := RetainedPair.fanout hs
    (RetainedPair.fanout (FrameWordScans.polyTime_comp hp hf) (FrameWordScans.polyTime_comp hp hr))
  exact RetainedPair.reencode (id : List Nat × Option (Word × Word) → _)
    (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h

private def attachChild (k : Nat) (p : List Nat × Option (Word × Word)) : Word :=
  RetainedPair.selectPayload
    (((ScopeMask.attach k (ScopeMask.joinFields (childFields p))).map
      (fun q => q.1 ++ q.2)).getD [],
      if p.2.isSome then [true] else [])

/-- A present candidate reuses the checked scope-mask scan. Empty slots
are discarded by the optional tag, independently of the original scope. -/
private noncomputable def childTableAt (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k j : Nat) (p : List Nat × Word) : Word :=
  attachChild k (p.1, childMaskAt number w k j p.2)

private theorem childTableAtTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k j : Nat) :
    polyTime TableReplyParts.lookupInput id (childTableAt number w k j) := by
  have hs := ScopeMask.pairFirst (writeList unary) (id : Word → Word)
  have ha := ScopeMask.pairSecond (writeList unary) (id : Word → Word)
  have hmask : polyTime TableReplyParts.lookupInput childMaskInput
      (fun p : List Nat × Word => (p.1, childMaskAt number w k j p.2)) :=
    RetainedPair.reencode (id : List Nat × Word → List Nat × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout hs (FrameWordScans.polyTime_comp ha (childMaskAtTime number w k j)))
  have hout : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map (fun q => q.1 ++ q.2)).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional RetainedPair.concatTime)
  have hbody := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp childFieldsTime (ScopeMask.attachFieldsTime k)) hout
  have hpresent : polyTime optionalPair id
      (fun p : Option (Word × Word) => if p.isSome then [true] else []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (presentTime separatePair)
  have htag := FrameWordScans.polyTime_comp (ScopeMask.pairSecond (writeList unary) optionalPair)
    hpresent
  have hattach : polyTime childMaskInput id (attachChild k) :=
    FrameWordScans.polyTime_comp (RetainedPair.fanout hbody htag) RetainedPair.selectPayloadTime
  exact FrameWordScans.polyTime_comp hmask hattach

private theorem childStreamTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (indices : List Nat) :
    polyTime TableReplyParts.lookupInput id
      (fun p => recordStream (indices.map (fun j => childTableAt number w k j p))) := by
  induction indices with
  | nil =>
    exact RetainedPair.reencode TableReplyParts.lookupInput (fun _ => rfl) (fun _ => rfl)
      (constantTime [])
  | cons j indices ih =>
    have h := FrameWordScans.polyTime_comp (childTableAtTime number w k j)
      RetainedPair.frameReportTime
    have hc : polyTime TableReplyParts.lookupInput id
        (fun p => pairWords (childTableAt number w k j p) [] ++
          recordStream (indices.map (fun i => childTableAt number w k i p))) :=
      FrameWordScans.polyTime_comp (RetainedPair.fanout h ih) RetainedPair.concatTime
    exact hc

/-- Every local candidate fits in one slot of the fixed finite dictionary.
Empty slots are removed before the encoded list is returned. -/
def weakeningChildCount (d k : Nat) : Nat := 2 ^ ((max 1 d) ^ k)

private noncomputable def childLookupTag (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) : Word :=
  if (localWeakeningLookup number w k input).isEmpty then [] else [true]

private theorem childLookupTagTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    polyTime (id : Word → Word) id (childLookupTag number w k) :=
  FrameWordScans.polyTime_comp
    (FrameLocalTables.finiteLookupTime (rawBound (Fintype.card A) k) (childLookupTag number w k) (by
      intro input h
      simp [childLookupTag, localWeakeningLookup, Nat.not_le_of_lt h]))
    RetainedPair.secondTime

private noncomputable def childListWord (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (p : List Nat × Word) : Word :=
  RetainedPair.selectPayload
    (CountedRecords.dropEmpty (recordStream ((List.range (weakeningChildCount (Fintype.card A) k)).map
      (fun j => childTableAt number w k j p))), childLookupTag number w k p.2)

/-- Input has the indexed domain store followed by the selected table.
Output is a success-tagged counted list of children in global coordinates.
A bad gather or rejected local lookup can be detected before consuming this list. -/
noncomputable def weakeningChildrenWord (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (p : Word × TableRecord) : Word :=
  childListWord number w k
    (p.2.scope, stagedTable
      (IndexedDomains.gatherOrdered k (p.2.scope, p.1), writeList (writeList unary) p.2.rows))

theorem weakeningChildrenWordTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    polyTime RecordNormalization.inspectArgument id (weakeningChildrenWord number w k) := by
  have hstream : polyTime TableReplyParts.lookupInput id
      (fun p => CountedRecords.dropEmpty (recordStream
        ((List.range (weakeningChildCount (Fintype.card A) k)).map
          (fun j => childTableAt number w k j p)))) :=
    FrameWordScans.polyTime_comp (g := CountedRecords.dropEmpty)
      (childStreamTime number w k (List.range (weakeningChildCount (Fintype.card A) k)))
      CountedRecords.dropEmptyTime
  have hgate : polyTime TableReplyParts.lookupInput id
      (fun p => childLookupTag number w k p.2) := FrameWordScans.polyTime_comp
    (ScopeMask.pairSecond (writeList unary) (id : Word → Word)) (childLookupTagTime number w k)
  have h : polyTime TableReplyParts.lookupInput id (childListWord number w k) :=
    FrameWordScans.polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) hstream hgate) RetainedPair.selectPayloadTime
  exact FrameWordScans.polyTime_comp (lookupArgumentTime k) h

private theorem mapM_childPositions (ids positions : List Nat)
    (hrange : ∀ i ∈ positions, i < ids.length) :
    (positions.mapM (fun i => ids[i]?)) = some (positions.map (fun i => ids[i]?.getD 0)) := by
  induction positions with
  | nil => rfl
  | cons i positions ih =>
    have hi := hrange i (List.mem_cons_self ..)
    have htail : ∀ j ∈ positions, j < ids.length := fun j h => hrange j (List.mem_cons_of_mem _ h)
    simp [List.mapM_cons, List.getElem?_eq_getElem hi, ih htail]

private theorem selected_childPositions (ids positions : List Nat)
    (hsorted : positions.Pairwise (· < ·)) (hrange : ∀ i ∈ positions, i < ids.length) :
    ScopeMask.selected ids (List.ofFn (fun i : Fin ids.length => decide (i.val ∈ positions))) =
      positions.map (fun i => ids[i]?.getD 0) := by
  let indexed := (List.range ids.length).filter (fun i => decide (i ∈ positions))
  have heq : indexed = positions := by
    apply List.SortedLT.eq_of_mem_iff (List.pairwise_lt_range.filter _).sortedLT hsorted.sortedLT
    intro i
    simp [and_iff_right_of_imp (hrange i)]
  have hz :
      ids.zip (List.ofFn (fun i : Fin ids.length => decide (i.val ∈ positions))) =
        (List.range ids.length).map (fun i => (ids[i]?.getD 0, decide (i ∈ positions))) := by
    apply List.ext_getElem
    · simp
    · intro i hl hr
      have hi : i < ids.length := by simpa using hr
      simp [List.getElem_zip, List.getElem_ofFn, List.getElem?_eq_getElem hi]
  rw [ScopeMask.selected, hz, List.filterMap_map]
  conv_rhs => rw [← heq]
  simp only [Function.comp_apply, decide_eq_true_eq]
  unfold indexed
  generalize List.range ids.length = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases h : i ∈ positions <;> simp [h, ih]

private theorem childTableAt_exact (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k j : Nat) (ids : List Nat) (raw : Word) (children : List TableRecord)
    (hraw : raw.length ≤ rawBound (Fintype.card A) k)
    (hr : ∃ tail, readUnary raw = some (ids.length, tail)) (hk : ids.length ≤ k)
    (hchildren : localWeakeningLookup number w k raw = writeList writeTable children)
    (hgood : ∀ T ∈ children, T.scope.Pairwise (· < ·) ∧ ∀ i ∈ T.scope, i < ids.length) :
    childTableAt number w k j (ids, raw) =
      ((children[j]?.bind (relabelWeakeningRecord ids)).map writeTable).getD [] := by
  obtain ⟨tail, hr⟩ := hr
  have hparse : readCounted readTable (writeList writeTable children) = some (children, []) := by
    have h := readCounted_writeList readTable_writeTable children []
    rwa [List.append_nil] at h
  unfold childTableAt childMaskAt
  simp only [hraw, ite_true, hr, hchildren, hparse, Option.bind_eq_bind, Option.bind_some]
  cases hc : children[j]? with
  | none => simp [attachChild, RetainedPair.selectPayload]
  | some T =>
    have hmem : T ∈ children := List.mem_of_getElem? hc
    have hsel := selected_childPositions ids T.scope (hgood T hmem).1 (hgood T hmem).2
    have hmap := mapM_childPositions ids T.scope (hgood T hmem).2
    have hm : ids.length = (List.ofFn fun i : Fin ids.length => decide (i.val ∈ T.scope)).length := by
      simp
    have ha := ScopeMask.attach_exact k ids _ (writeList (writeList unary) T.rows) hm hk
    rw [← hm] at ha
    simp only [attachChild, childFields, childMask, ScopeMask.joinFields, Option.bind_some,
      Option.map_some, Option.getD_some, Option.isSome_some, ite_true, RetainedPair.selectPayload,
      List.head?_cons]
    rw [ha, hsel]
    simp [relabelWeakeningRecord, hmap, writeTable]

private theorem writeTable_nonempty (T : TableRecord) : writeTable T ≠ [] := by
  simp [writeTable, writeList, TimeModelSpec.unary]

private theorem filterChildSlots (children : List TableRecord) (ids : List Nat)
    (slots : Nat) (hslots : children.length ≤ slots) :
    ((List.range slots).map
      (fun j => ((children[j]?.bind (relabelWeakeningRecord ids)).map writeTable).getD [])).filter
        (fun word => !word.isEmpty) =
      (children.filterMap (relabelWeakeningRecord ids)).map writeTable := by
  induction slots generalizing children with
  | zero =>
    have hnil : children = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hnil]
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.filter_cons]
    cases children with
    | nil =>
      simp [Function.comp_def]
    | cons T ts =>
      have hlen : ts.length ≤ n := by simpa using hslots
      have h := ih ts hlen
      simp only [List.getElem?_cons_zero, Function.comp_def, List.getElem?_cons_succ,
        Option.bind_some, List.filterMap_cons]
      rw [h]
      cases H : relabelWeakeningRecord ids T with
      | none => simp
      | some Q => simp [writeTable_nonempty Q]

private theorem childListWord_exact (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (ids : List Nat) (raw : Word) (children : List TableRecord)
    (hraw : raw.length ≤ rawBound (Fintype.card A) k)
    (hr : ∃ tail, readUnary raw = some (ids.length, tail)) (hk : ids.length ≤ k)
    (hchildren : localWeakeningLookup number w k raw = writeList writeTable children)
    (hgood : ∀ T ∈ children, T.scope.Pairwise (· < ·) ∧ ∀ i ∈ T.scope, i < ids.length)
    (hslots : children.length ≤ weakeningChildCount (Fintype.card A) k) :
    childListWord number w k (ids, raw) =
      true :: writeCounted ((children.filterMap (relabelWeakeningRecord ids)).map writeTable) := by
  have hnonempty : (writeList writeTable children).isEmpty = false := by
    simp [writeList, TimeModelSpec.unary]
  unfold childListWord childLookupTag
  simp only [hchildren, hnonempty, Bool.false_eq_true, ite_false, RetainedPair.selectPayload,
    List.head?_cons, ite_true, CountedRecords.dropEmpty_recordStream]
  congr 1
  congr 1
  rw [← filterChildSlots children ids _ hslots]
  congr 1
  apply List.map_congr_left
  intro j _
  exact childTableAt_exact number w k j ids raw children hraw hr hk hchildren hgood

open FiniteDecisionSpec
open private tableRecord tableRecord_scope_sorted
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_append from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables

private theorem localWeakeningScopes (number : A ≃ Fin (Fintype.card A))
    {r : Nat} {w : (Fin m → A) → A} (T : RawTable A r)
    (closed : ∀ i, Frame.operationClosed (w := w) (T.domains i)) :
    ∀ P ∈ localWeakeningRecords number T closed, P.scope.Pairwise (· < ·) ∧
      ∀ i ∈ P.scope, i < r := by
  intro P hP
  unfold localWeakeningRecords at hP
  obtain ⟨Q, _, rfl⟩ := List.mem_map.mp hP
  refine ⟨Q.scope.sortedLT_sort.pairwise.map Fin.val (fun _ _ h => h), ?_⟩
  intro i hi
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
  exact j.isLt

/-- On a typed occurrence the gathered dictionary scopes are relabelled to
the same variable ordinals as the frame codec. The order of child generation
is preserved under that relabelling. -/
theorem weakeningChildrenWord_recordOf (number : A ≃ Fin (Fintype.card A))
    {w : (Fin m → A) → A} (S : Frame.{childU,0} w) (P : ExplicitTable S.D)
    {k : Nat} (hk : P.scope.card ≤ k) :
    ∃ children : List TableRecord,
      weakeningChildrenWord number w k
          (writeCounted ((recordOf number S).domains.map (writeList unary)), affineTableRecord number S P) =
        true :: writeCounted (children.map writeTable) ∧
      (∀ record, record ∈ children ↔ ∃ Q ∈ ExplicitCSPTablesSpec.weakenings S.operations P,
        affineTableRecord number S Q = record) := by
  let T := localScopeTable S P
  let localTables := localWeakeningRecords number T (coordinateDomains_closed S P)
  let ids := (affineTableRecord number S P).scope
  refine ⟨localTables.filterMap (relabelWeakeningRecord ids), ?_, mem_relabelWeakeningRecords number S P⟩
  have hlen : ids.length = P.scope.card := by
    simp [ids, affineTableRecord]
  have hsorted : ids.Pairwise (· < ·) :=
    tableRecord_scope_sorted number S P
  have hraw := rawScopeInput_recordOf number S P
  have hinput :
      IndexedDomains.tableInput (writeCounted ((recordOf number S).domains.map (writeList unary)))
        ids (writeList (writeList unary) (affineTableRecord number S P).rows) = some (rawWord number T) := by
    rw [IndexedDomains.tableInput_exact]
    change Option.map _ ((affineTableRecord number S P).scope.mapM _) = _
    rw [hraw.1]
    exact congrArg some hraw.2
  unfold weakeningChildrenWord
  rw [stagedTable_ordered]
  rw [ite_eq_left (by exact ⟨hlen.trans_le hk, hsorted⟩), hinput]
  simp only [Option.getD_some]
  refine childListWord_exact number w k ids (rawWord number T) localTables
    ((FrameLocalTables.localWordBounds number).2 k _ T hk) ?_ (hlen.trans_le hk)
    (localWeakeningLookup_written number w T hk (coordinateDomains_closed S P)) ?_ ?_
  · rw [hlen]
    refine ⟨(List.ofFn T.domains).flatMap (FrameLocalTablesSpec.domainWord number) ++
      FrameLocalTablesSpec.rowsWord number (FrameLocalTablesSpec.orderedRows T.table), ?_⟩
    simp [rawWord, FrameLocalTablesSpec.counted, List.append_assoc, readUnary_append]
  · simpa only [hlen] using localWeakeningScopes number T (coordinateDomains_closed S P)
  · exact localWeakeningRecords_length_le number T hk (coordinateDomains_closed S P)

end ChildrenMachine

section InputMachine

open TimeModelSpec (Word unary readUnary separatePair optionalPair polyTime)
open FrameEncodingSpec (TableRecord FrameRecord writeTable readTable recordOf)
open FiniteDecisionSpec (Frame arityBounded)
open FrameEncoding
open FrameWordScansSpec (writeCounted readSeparatePair)
open private readTable_exact domainReply_written prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private stream_roundTrip from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

namespace Input

private def readRaw (_store : Word) (input : Word) : Option (Word × Word) :=
  TablePrefix.split input

private theorem readRawTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readRaw p.1 p.2) :=
  FrameWordScans.polyTime_comp RetainedPair.secondTime TablePrefix.splitTime

private theorem readRawBound (store input report tail : Word)
    (h : readRaw store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
  unfold readRaw TablePrefix.split at h
  obtain ⟨⟨T, rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  rw [readTable_exact.mp hr, List.length_append]
  omega

private theorem collectRawTime (test : Word → Bool)
    (ht : polyTime id optionalPair (DomainHeader.paired test)) :
    polyTime id optionalPair
      (TableScan.collectRecord test (fun _ T => some (writeTable T))) := by
  have h := FrameWordScans.polyTime_comp ht
    (TableScan.collectTypedTime readRaw 1 readRawBound (TableScan.stepStateTime readRaw readRawTime))
  apply RetainedPair.reencode (id : Word → Word) (eb := optionalPair)
    (fun _ => rfl) ?_ h
  intro input
  have he (ds : List (List Nat)) (bits : Word) :
      readRaw (DomainHeader.encode ds) bits =
        (readTable bits).bind (fun (T, tail) =>
          ((some (writeTable T) : Option Word).map fun word => (word, tail))) := by
    cases h : readTable bits <;> simp [readRaw, TablePrefix.split, h]
  exact congrArg optionalPair (TableScan.collect_frameRecord test (fun _ T => some (writeTable T))
    readRaw he input).symm

private theorem emit_exact (records : List Word) :
    FrameWordScansSpec.emit (FrameWordScans.recordStream records) =
      FrameWordScansSpec.reply (some (writeCounted records)) := by
  unfold FrameWordScansSpec.emit
  rw [stream_roundTrip records _ (recordStream_length_ge records)]
  rfl

private def prepareTables (p : Word × Word) : Word × Word :=
  (p.1, (IndexedDomains.readReply (FrameWordScansSpec.emit p.2)).getD [])

private theorem prepareTablesTime : polyTime separatePair separatePair prepareTables := by
  have h := RetainedPair.mapRight false (RetainedPair.forget FrameWordScans.emitTime)
  have h := FrameWordScans.polyTime_comp h
    (RetainedPair.mapRight true
      (RetainedPair.reencode (id : Word → Word) (eb := id)
        (fun _ => rfl) (fun _ => rfl) (FrameWordScans.polyTime_comp
          RetainedPair.duplicateTime RetainedPair.secondTime)))
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
    (fun _ => rfl) ?_ h
  intro p
  change separatePair (p.1, (IndexedDomains.readReply (FrameWordScansSpec.emit p.2)).getD []) = _
  cases h : FrameWordScansSpec.emit p.2 with
  | nil => simp [h, RetainedPair.nextArgument, IndexedDomains.readReply]
  | cons b rest => cases b <;> simp [h, RetainedPair.nextArgument, IndexedDomains.readReply]

private theorem prepareTables_exact (store : Word) (records : List Word) :
    prepareTables (store, FrameWordScans.recordStream records) = (store, writeCounted records) := by
  simp [prepareTables, emit_exact]

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

noncomputable def rawTables (input : Word) : Option (Word × Word) :=
  (TableScan.collectRecord (DomainHeader.positiveTest number w)
    (fun _ T => some (writeTable T)) input).map prepareTables

private theorem mapTime {α β : Type} {f : α → β} {ea : α → Word} {eb : β → Word}
    (hf : polyTime ea eb f) :
    polyTime (fun p : Option α => FrameEncodingSpec.frameReply (p.map ea))
      (fun p : Option β => FrameEncodingSpec.frameReply (p.map eb)) (Option.map f) :=
  RetainedPair.reencode (id : Option α → Option α)
    (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
    (RetainedPair.mapOptionalTime hf)

theorem rawTablesTime : polyTime id optionalPair (rawTables number w) :=
  FrameWordScans.polyTime_comp
    (collectRawTime (DomainHeader.positiveTest number w) (DomainHeader.positivePairTime number w))
    (RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (mapTime prepareTablesTime))

private def successFlag (width : Nat) (bits : Word) : Word :=
  if bits.length ≤ width ∧ bits ≠ [] then [true] else []

private theorem successFlagTime (width : Nat) : polyTime id id (successFlag width) := by
  have h : FrameLocalTablesSpec.RetainingTime (successFlag width) :=
    FrameLocalTables.finiteLookupTime width _ (fun input h => by
      simp [successFlag, Nat.not_le_of_gt h])
  exact FrameWordScans.polyTime_comp h RetainedPair.secondTime

private noncomputable def frameFlag (input : Word) : Word :=
  successFlag (ControlSummary.width (Fintype.card A) k) (ControlSummary.frame number w k input)

private theorem frameFlagTime : polyTime id id (frameFlag number w k) := by
  have h : polyTime id id (ControlSummary.frame number w k) :=
    RetainedPair.reencode (id : Word → Word) (eb := id) (f := ControlSummary.inspectWord number w k)
      (fun _ => rfl) (fun t => (ControlSummary.inspectWord_eq number w k t).symm)
      (ControlSummary.inspectWordTime number w k)
  exact FrameWordScans.polyTime_comp h (successFlagTime _)

private theorem frameFlag_eq (input : Word) :
    frameFlag number w k input = if (FrameEncodingSpec.parseFrame number w k input).isSome then [true] else [] := by
  unfold frameFlag successFlag
  have hl := ControlSummary.frame_length number w k input
  unfold ControlSummary.frame at hl ⊢
  cases h : FrameEncodingSpec.parseFrame number w k input <;> simp_all

/-- Validate the input and retain the raw ordered table list. -/
noncomputable def prepareFrame (input : Word) : Option (Word × Word) :=
  if (FrameEncodingSpec.parseFrame number w k input).isSome then rawTables number w input else none

theorem prepareFrameTime : polyTime id optionalPair (prepareFrame number w k) := by
  have h := FrameWordScans.polyTime_comp
    (RetainedPair.fanout (rawTablesTime number w) (frameFlagTime number w k))
    RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : Word → Word) (eb := id) (fun _ => rfl) ?_ h
  intro input
  simp [prepareFrame, frameFlag_eq, RetainedPair.selectPayload, Function.comp_apply]
  cases (FrameEncodingSpec.parseFrame number w k input).isSome <;> rfl

private theorem someMapTables (ts : List TableRecord) :
    (ts.mapM fun T => (some (writeTable T) : Option Word)) = some (ts.map writeTable) := by
  induction ts with
  | nil => rfl
  | cons T ts ih => rw [List.mapM_cons, ih]; rfl

private theorem rawTables_record (R : FrameRecord)
    (h : R.domains.all (fun ds => DomainHeader.positiveTest number w
      (FrameEncodingSpec.writeList unary ds)) = true) :
    rawTables number w (FrameEncodingSpec.writeRecord R) =
      some (DomainHeader.encode R.domains, writeCounted (R.tables.map writeTable)) := by
  unfold rawTables TableScan.collectRecord
  rw [FrameEncoding.recordRoundTrip.1]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left h]
  simp [someMapTables, prepareTables_exact]

theorem prepareFrame_exact (S : Frame.{u,0} w) (hS : arityBounded k S)
    (hD : ∀ x, (S.domains x).Nonempty) :
    prepareFrame number w k (FrameEncodingSpec.frameWord number S) =
      some (DomainHeader.encode (recordOf number S).domains,
        writeCounted ((recordOf number S).tables.map writeTable)) := by
  obtain ⟨T, hparse, _, _⟩ := FrameEncoding.frameRoundTrip number k S hS
  unfold prepareFrame
  rw [hparse]
  change rawTables number w (FrameEncodingSpec.writeRecord (recordOf number S)) = _
  apply rawTables_record
  rw [List.all_eq_true]
  intro ds hds
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hds
  rw [DomainHeader.positiveTest_written]
  have hcl : DomainHeader.closedTest number w
      (FrameEncodingSpec.writeList unary ((S.values x).map fun a => (number a.val).val)) = true := by
    change (FrameLocalTablesSpec.domainReply number w _ == [true, true]) = true
    rw [domainReply_written]
    rfl
  have hne : (S.values x).length ≠ 0 := by
    unfold Frame.values
    rw [Finset.length_sort, Finset.card_univ]
    let : Nonempty (S.D x) := ⟨⟨(hD x).choose, (hD x).choose_spec⟩⟩
    exact Fintype.card_ne_zero
  rw [hcl]
  have hnon : ((S.values x).map (fun a => (number a.val).val)).isEmpty = false := by
    cases hs : S.values x with
    | nil => exact (hne (by rw [hs]; rfl)).elim
    | cons a as => rfl
  rw [hnon]
  rfl



/-- The entire ordinal field is exactly one unary identifier. -/
def validOrdinal (ord : Word) : Bool :=
  match readUnary ord with
  | some (_, []) => true
  | _ => false

private def ordinalFlag (ord : Word) : Word :=
  if validOrdinal ord then [true] else []

private theorem ordinalFlagTime : polyTime id id ordinalFlag := by
  have hprefix : polyTime (id : Word → Word) id (fun ord => unary 0 ++ ord) := by
    exact prependTime (unary 0)
  have hcmp := RetainedPair.forget FrameWordScans.compareIdentifiersTime
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprefix hcmp)
      (successFlagTime 3))
  intro ord
  unfold ordinalFlag successFlag FrameWordScansSpec.compareIdentifiers validOrdinal
  simp only [Function.comp_apply, id_eq]
  have hfirst : readUnary (unary 0 ++ ord) = some (0, ord) := readUnary_exact.mpr rfl
  simp only [hfirst, Option.bind_eq_bind, Option.bind_some]
  cases h' : readUnary ord with
  | none => simp [FrameWordScansSpec.reply]
  | some p =>
    obtain ⟨i, tail⟩ := p
    cases tail <;> cases hcmp' : compare 0 i <;>
      simp [hcmp', FrameWordScansSpec.reply, FrameWordScansSpec.orderCode]

def indexedEncoding : Word × (Word × Word) → Word :=
  fun p => separatePair (p.1, separatePair p.2)

private def indexedArg (p : Word × (Word × Word)) : Word × Word :=
  (p.1, p.2.2)

private theorem indexedArgTime : polyTime indexedEncoding separatePair indexedArg := by
  exact RetainedPair.reencode (id : Word × (Word × Word) → Word × (Word × Word))
    (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.mapRightEncoded false (ea := separatePair) (eb := id) separatePair (fun x => some x) (fun _ => rfl)
      RetainedPair.secondTime)

private def chooseIndexed (p : Word × (Word × Word)) : Option (Word × Word) :=
  if validOrdinal p.1 then
    (IndexedDomains.readReply (IndexedDomains.lookup (indexedArg p))).map
      (fun T => (indexedEncoding p, T))
  else none

private theorem chooseIndexedTime : polyTime indexedEncoding optionalPair chooseIndexed := by
  have hi : polyTime indexedEncoding id indexedEncoding :=
    RetainedPair.reencode indexedEncoding (fun _ => rfl) (fun _ => rfl)
      (FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
  have hs : polyTime indexedEncoding id
      (fun p => IndexedDomains.lookup (indexedArg p)) :=
    FrameWordScans.polyTime_comp (f := indexedArg) (g := IndexedDomains.lookup) indexedArgTime IndexedDomains.lookupTime
  have hc := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hi hs
  have hpromote : polyTime
      (fun p : Word × Option Word => separatePair (p.1, FrameEncodingSpec.frameReply (p.2.map id)))
      optionalPair
      (fun p => p.2.map fun T => (p.1, id T)) :=
    RetainedPair.promoteEncodedTime id
  have hcanon (p : Word × (Word × Word)) :
      IndexedDomains.lookup (indexedArg p) =
        FrameEncodingSpec.frameReply (IndexedDomains.readReply (IndexedDomains.lookup (indexedArg p))) := by
    unfold IndexedDomains.lookup FrameWordScansSpec.access
    cases (do
      let (i, rest) ← readUnary ((indexedArg p).1 ++ (indexedArg p).2)
      let records ← FrameWordScansSpec.readWhole rest
      records[i]?) <;> rfl
  have hstage : polyTime indexedEncoding
      (fun p : Word × Option Word => separatePair
        (p.1, FrameEncodingSpec.frameReply (p.2.map id)))
      (fun p => (indexedEncoding p, IndexedDomains.readReply (IndexedDomains.lookup (indexedArg p)))) :=
    RetainedPair.reencode (id : Word × (Word × Word) → Word × (Word × Word))
      (fun _ => rfl) (fun p => by
        change separatePair (indexedEncoding p, FrameEncodingSpec.frameReply
          ((IndexedDomains.readReply (IndexedDomains.lookup (indexedArg p))).map id)) =
            separatePair (indexedEncoding p, IndexedDomains.lookup (indexedArg p))
        simp only [Option.map_id_fun, id_eq, ← hcanon p]) hc
  have hchosen := FrameWordScans.polyTime_comp hstage hpromote
  have hv : polyTime indexedEncoding id (fun p => ordinalFlag p.1) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairFirst id separatePair) ordinalFlagTime
  have ht := FrameWordScans.polyTime_comp (RetainedPair.fanout hchosen hv) RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : Word × (Word × Word) → Word × (Word × Word))
    (eb := id) (fun _ => rfl) ?_ ht
  intro p
  by_cases h : validOrdinal p.1 <;>
    simp [chooseIndexed, ordinalFlag, RetainedPair.selectPayload, Function.comp_apply, h, optionalPair]
  rfl

/-- Select one occurrence while preserving the original ordinal, domain
store, and counted table list. -/
noncomputable def prepareIndexed (p : Word × Word) : Option (Word × Word) :=
  (prepareFrame number w k p.1).bind (fun frame => chooseIndexed (p.2, frame))

theorem prepareIndexedTime : polyTime separatePair optionalPair (prepareIndexed number w k) := by
  have hmap : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, prepareFrame number w k p.2)) := by
    exact RetainedPair.reencode (id : Word × Word → Word × Word)
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id (fun x => some x) (fun _ => rfl) (prepareFrameTime number w k))
  have hstage := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp
    RetainedPair.swapTime hmap) RetainedPair.promoteOptionalTime
  let optIndexed (p : Option (Word × (Word × Word))) :=
    FrameEncodingSpec.frameReply (p.map indexedEncoding)
  have hready : polyTime separatePair optIndexed
      (fun p : Word × Word => (prepareFrame number w k p.1).map (fun f => (p.2, f))) := by
    apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ hstage
    rintro ⟨input, ord⟩
    simp only [id_eq, Function.comp_apply]
    cases prepareFrame number w k input <;> rfl
  have hconsume : polyTime optIndexed optionalPair
      (fun p : Option (Word × (Word × Word)) => p.bind chooseIndexed) := by
    apply RetainedPair.reencode (id : Option (Word × (Word × Word)) → Option (Word × (Word × Word)))
      (eb := id) (fun p => by cases p <;> rfl) ?_ (RetainedPair.runOptional chooseIndexedTime)
    intro p
    cases p <;> rfl
  have ht := FrameWordScans.polyTime_comp hready hconsume
  apply RetainedPair.reencode (id : Word × Word → Word × Word)
    (fun _ => rfl) (fun p => ?_) ht
  simp only [prepareIndexed, id_eq, Function.comp_apply]
  cases prepareFrame number w k p.1 <;> rfl

theorem prepareIndexed_exact (S : Frame.{u,0} w) (hS : arityBounded k S)
    (hD : ∀ x, (S.domains x).Nonempty) (j : Nat) :
    prepareIndexed number w k (FrameEncodingSpec.frameWord number S, unary j) =
      (((recordOf number S).tables.map writeTable)[j]?).map
        (fun T => (indexedEncoding (unary j, DomainHeader.encode (recordOf number S).domains,
          writeCounted ((recordOf number S).tables.map writeTable)), T)) := by
  simp [prepareIndexed, prepareFrame_exact number w k S hS hD, chooseIndexed,
    validOrdinal, readUnary_exact.mpr (show unary j = unary j ++ [] from by simp),
    indexedArg, IndexedDomains.lookup_exact]


private theorem rawTables_success_shape (R : FrameRecord) (out : Word × Word)
    (h : rawTables number w (FrameEncodingSpec.writeRecord R) = some out) :
    out = (DomainHeader.encode R.domains, writeCounted (R.tables.map writeTable)) := by
  by_cases hpositive : R.domains.all (fun ds => DomainHeader.positiveTest number w
      (FrameEncodingSpec.writeList unary ds)) = true
  · rw [rawTables_record number w R hpositive] at h
    exact (Option.some.inj h).symm
  · unfold rawTables TableScan.collectRecord at h
    rw [FrameEncoding.recordRoundTrip.1] at h
    simp only [Option.bind_eq_bind, Option.bind_some, ite_eq_right hpositive, Option.map_none] at h
    contradiction

/-- A successful preparation certifies full frame syntax, the complete
unary ordinal field, and an occurrence selected within the current list. -/
theorem prepareIndexed_valid (p : Word × Word) (out : Word × Word)
    (h : prepareIndexed number w k p = some out) :
    ∃ (j : Nat) (S : Frame w), readUnary p.2 = some (j, []) ∧
      FrameEncodingSpec.parseFrame number w k p.1 = some S ∧ j < S.tables.length := by
  unfold prepareIndexed at h
  obtain ⟨ds, hf, hi⟩ := Option.bind_eq_some_iff.mp h
  unfold prepareFrame at hf
  cases hparse : FrameEncodingSpec.parseFrame number w k p.1 with
  | none => simp [hparse] at hf
  | some S =>
    simp only [hparse, Option.isSome_some, ite_true] at hf
    have hword : FrameEncodingSpec.frameWord number S = p.1 :=
      (FrameEncoding.parseExact number k p.1 S hparse).1
    rw [← hword] at hf
    have hds := rawTables_success_shape number w (recordOf number S) ds hf
    rw [hds] at hi
    unfold chooseIndexed at hi
    by_cases hord : validOrdinal p.2 = true
    · rw [ite_eq_left hord] at hi
      unfold validOrdinal at hord
      cases hu : readUnary p.2 with
      | none => simp [hu] at hord
      | some q =>
        obtain ⟨j, tail⟩ := q
        cases tail with
        | cons bit tail => simp [hu] at hord
        | nil =>
          refine ⟨j, S, rfl, rfl, ?_⟩
          have e : p.2 = unary j := by simpa using readUnary_exact.mp hu
          rw [e] at hi
          simp only [indexedArg, IndexedDomains.lookup_exact, IndexedDomains.readReply_reply] at hi
          by_contra! hb
          have hj : (((recordOf number S).tables.map writeTable)[j]?) = none :=
            List.getElem?_eq_none_iff.mpr (by simpa [recordOf] using hb)
          simp [hj] at hi
    · rw [ite_eq_right hord] at hi
      contradiction

section SeparatePairParsing

open FrameWordScansSpec (Instruction Config Runs ExactRuns compile machine clears clearEntry
  transfer_runs discard_runs clear_runs unaryNext)
open private duplicate_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open Polynomial (C X)
open Turing
open Function (update)

private inductive PairPort
  | input | saved | cursor | left | scratch | output
  deriving DecidableEq, Fintype

private inductive PairLabel
  | start | restore | tag | bit | pushFalse | pushTrue | finishLeft
  | clearCursor (ok : Bool) | clearLeft (ok : Bool) | clearScratch (ok : Bool)
  | finish (ok : Bool) | mark | stop
  deriving Fintype

private def pairCode : PairLabel → Instruction PairPort PairLabel
  | .start => .duplicate .input .saved .scratch (by decide) (by decide) (by decide) .restore
  | .restore => .transfer .scratch .cursor (by decide) .tag
  | .tag => .pop .cursor (unaryNext .bit .finishLeft (.clearCursor false))
  | .bit => .pop .cursor (unaryNext .pushTrue .pushFalse (.clearCursor false))
  | .pushFalse => .push .scratch false .tag
  | .pushTrue => .push .scratch true .tag
  | .finishLeft => .transfer .scratch .left (by decide) (.clearCursor true)
  | .clearCursor ok => .discard .cursor (.clearLeft ok)
  | .clearLeft ok => .discard .left (.clearScratch ok)
  | .clearScratch ok => .discard .scratch (.finish ok)
  | .finish true => .transfer .saved .output (by decide) .mark
  | .finish false => .discard .saved .stop
  | .mark => .push .output true .stop
  | .stop => .stop

private def pairStock (input saved cursor left scratch output : Word) : PairPort → Word
  | .input => input
  | .saved => saved
  | .cursor => cursor
  | .left => left
  | .scratch => scratch
  | .output => output

private theorem pairHalt (input saved cursor left scratch : Word) (ok : Bool) (reg : Option Bool)
    (hinput : input = []) :
    Runs pairCode
      ⟨some (.clearCursor ok), reg, pairStock input saved cursor left scratch []⟩
      ⟨none, none, pairStock [] [] [] [] [] (if ok then true :: saved.reverse else [])⟩
      (3 * (cursor.length + left.length + scratch.length + 2) + saved.length + 3) := by
  subst input
  let stock := pairStock [] saved cursor left scratch []
  have h₁ := discard_runs pairCode (.clearCursor ok) (.clearLeft ok) .cursor rfl stock reg
  have hmem₁ : update stock PairPort.cursor [] = pairStock [] saved [] left scratch [] := by
    funext p
    cases p <;> rfl
  rw [hmem₁] at h₁
  have h₂ := discard_runs pairCode (.clearLeft ok) (.clearScratch ok) .left rfl
      (pairStock [] saved [] left scratch []) none
  have hmem₂ : update (pairStock [] saved [] left scratch []) PairPort.left [] =
      pairStock [] saved [] [] scratch [] := by
    funext p
    cases p <;> rfl
  rw [hmem₂] at h₂
  have h₃ := discard_runs pairCode (.clearScratch ok) (.finish ok) .scratch rfl
      (pairStock [] saved [] [] scratch []) none
  have hmem₃ : update (pairStock [] saved [] [] scratch []) PairPort.scratch [] =
      pairStock [] saved [] [] [] [] := by
    funext p
    cases p <;> rfl
  rw [hmem₃] at h₃
  have hh := (h₁.append h₂).append h₃
  cases ok
  · have hd := discard_runs pairCode (.finish false) .stop .saved rfl
        (pairStock [] saved [] [] [] []) none
    have hmem : update (pairStock [] saved [] [] [] []) PairPort.saved [] =
        pairStock [] [] [] [] [] [] := by
      funext p
      cases p <;> rfl
    rw [hmem] at hd
    have hq : ExactRuns pairCode ⟨some .stop, none, pairStock [] [] [] [] [] []⟩
        ⟨none, none, pairStock [] [] [] [] [] []⟩ 1 := ExactRuns.one rfl
    exact ((hh.append hd).append hq).bounded (by dsimp [stock, pairStock]; omega)
  · have ht := transfer_runs pairCode (.finish true) .mark .saved .output (by decide) rfl
        (pairStock [] saved [] [] [] []) none
    have hmem : update (update (pairStock [] saved [] [] [] []) PairPort.saved [])
        PairPort.output ((pairStock [] saved [] [] [] [] .saved).reverse ++
          pairStock [] saved [] [] [] [] .output) =
        pairStock [] [] [] [] [] saved.reverse := by
      funext p
      cases p <;> simp [pairStock]
    rw [hmem] at ht
    have hq : ExactRuns pairCode ⟨some .mark, none, pairStock [] [] [] [] [] saved.reverse⟩
        ⟨some .stop, none, pairStock [] [] [] [] [] (true :: saved.reverse)⟩ 1 := by
      apply ExactRuns.one
      have hm : update (pairStock [] [] [] [] [] saved.reverse) PairPort.output
          (true :: saved.reverse) = pairStock [] [] [] [] [] (true :: saved.reverse) := by
        funext p
        cases p <;> rfl
      simp [compile, pairCode, pairStock, TM2.step, TM2.stepAux, hm]
    have hstop : ExactRuns pairCode ⟨some .stop, none, pairStock [] [] [] [] [] (true :: saved.reverse)⟩
        ⟨none, none, pairStock [] [] [] [] [] (true :: saved.reverse)⟩ 1 := ExactRuns.one rfl
    exact (((hh.append ht).append hq).append hstop).bounded (by dsimp [stock, pairStock]; omega)

private def checkedPair (input : Word) : Word :=
  if (readSeparatePair input).isSome then true :: input else []

private theorem checkedPairTime : polyTime id id checkedPair := by
  apply FrameWordScansSpec.words_polyTime_of_runs pairCode .input .output .start (C 60 * X + C 80)
  intro input
  let stock := pairStock input [] [] [] [] []
  let stocks := pairStock [] input.reverse [] [] [] []
  have hi : initList (machine pairCode .input .output .start) input =
      (⟨some .start, none, stock⟩ : Config PairPort PairLabel) := by
    unfold initList
    congr 1
    funext p
    cases p <;> rfl
  have ho : ∀ v : Word, haltList (machine pairCode .input .output .start) v =
      (⟨none, none, pairStock [] [] [] [] [] v⟩ : Config PairPort PairLabel) := by
    intro v
    unfold haltList
    congr 1
    funext p
    cases p <;> rfl
  rw [hi, ho]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hcopy := duplicate_runs pairCode .start .restore .input .saved .scratch
    (by decide) (by decide) (by decide) rfl stock none
  have hcopyMem :
      update (update (update stock PairPort.input []) PairPort.saved
        ((stock PairPort.input).reverse ++ stock PairPort.saved)) PairPort.scratch
        ((stock PairPort.input).reverse ++ stock PairPort.scratch) =
      pairStock [] input.reverse [] [] input.reverse [] := by
    funext p
    cases p <;> simp [stock, pairStock]
  rw [hcopyMem] at hcopy
  have hmove := transfer_runs pairCode .restore .tag .scratch .cursor (by decide) rfl
      (pairStock [] input.reverse [] [] input.reverse []) none
  have hmoveMem :
      update (update (pairStock [] input.reverse [] [] input.reverse [])
        PairPort.scratch []) PairPort.cursor input =
      pairStock [] input.reverse input [] [] [] := by
    funext p
    cases p <;> rfl
  rw [show (pairStock [] input.reverse [] [] input.reverse [] .scratch).reverse ++
      pairStock [] input.reverse [] [] input.reverse [] .cursor = input by simp [pairStock],
    hmoveMem] at hmove
  have hscan := FrameWordScans.separatePairDecodeTime pairCode
    PairPort.cursor PairPort.left PairPort.scratch (by decide) (by decide) (by decide)
    PairLabel.tag PairLabel.bit PairLabel.pushFalse PairLabel.pushTrue PairLabel.finishLeft
    (PairLabel.clearCursor true) (PairLabel.clearCursor false) rfl rfl rfl rfl rfl stocks none input rfl
  have hstart :
      update stocks PairPort.cursor input = pairStock [] input.reverse input [] [] [] := by
    funext p
    cases p <;> rfl
  rw [hstart] at hscan
  cases h : readSeparatePair input with
  | none =>
    rw [h] at hscan
    obtain ⟨⟨lbl, reg, mem⟩, hl, hkeep, hr⟩ := hscan
    change lbl = some (.clearCursor false) at hl
    subst lbl
    have eqmem : mem = pairStock [] input.reverse (mem .cursor) [] (mem .scratch) [] := by
      funext p
      cases p <;> first | rfl | exact hkeep _ (by decide) (by decide)
    have hs := hr.stackLength_le
    have hcur := hs PairPort.cursor
    have hscr := hs PairPort.scratch
    change (mem PairPort.cursor).length ≤ input.length + 2 * (4 * (input.length + 1)) at hcur
    change (mem PairPort.scratch).length ≤ ([] : Word).length + 2 * (4 * (input.length + 1)) at hscr
    have hf := pairHalt [] input.reverse (mem .cursor) [] (mem .scratch) false reg rfl
    have hr' : Runs pairCode
        ⟨some .tag, none, pairStock [] input.reverse input [] [] []⟩
        ⟨some (.clearCursor false), reg, pairStock [] input.reverse (mem .cursor) [] (mem .scratch) []⟩
        (4 * (input.length + 1)) := by
      have hc : (⟨some (.clearCursor false), reg, mem⟩ : Config PairPort PairLabel) =
          ⟨some (.clearCursor false), reg, pairStock [] input.reverse (mem .cursor) [] (mem .scratch) []⟩ := by
        congr 1
      exact hc ▸ hr
    have hall := ((hcopy.append hmove).bounded le_rfl).append (hr'.append hf)
    simpa [checkedPair, h] using hall.mono (by
      dsimp [stock, pairStock] at *; simp [List.length_reverse] at hscr ⊢; omega)
  | some p =>
    obtain ⟨left, cursor⟩ := p
    rw [h] at hscan
    have hmem :
        update (update stocks PairPort.cursor cursor) PairPort.left
          (left ++ stocks PairPort.left) = pairStock [] input.reverse cursor left [] [] := by
      funext p
      cases p <;> simp [stocks, pairStock]
    simp only [hmem] at hscan
    have hlen := TopicsUA.CSP.separatePair_length left cursor
    change (TimeModelSpec.separatePair (left, cursor)).length = _ at hlen
    rw [← (FrameWordScans.separatePairCodec _ _ _).mp h] at hlen
    have hf := pairHalt [] input.reverse cursor left [] true none rfl
    have hall := ((hcopy.append hmove).bounded le_rfl).append (hscan.append hf)
    simpa [checkedPair, h] using hall.mono (by dsimp [stock, pairStock]; simp; omega)

/-- The outer wire accepts arbitrary bits and rejects an incomplete pair
before invoking the typed frame and ordinal routines. -/
theorem readSeparatePairTime : polyTime id optionalPair readSeparatePair := by
  apply RetainedPair.reencode (id : Word → Word) (ea := id) (eb := id)
    (f := checkedPair) (fun _ => rfl) ?_ checkedPairTime
  intro input
  cases h : readSeparatePair input with
  | none => simp [TimeModelSpec.optionalPair, checkedPair, h]
  | some p =>
    obtain ⟨left, right⟩ := p
    change TimeModelSpec.optionalPair (some (left, right)) = checkedPair input
    unfold checkedPair
    simp only [h, Option.isSome_some, ite_true, TimeModelSpec.optionalPair]
    rw [← (FrameWordScans.separatePairCodec _ _ _).mp h]

end SeparatePairParsing


section OccurrenceDeletion

open TimeModelSpec (pairWords unpairWords readList)
open private encStateSize from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def readMarked (_store : Word) (input : Word) : Option (Word × Word) :=
  unpairWords input

private theorem readMarkedTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readMarked p.1 p.2) :=
  FrameWordScans.polyTime_comp RetainedPair.secondTime TopicsUA.CSP.unpairWords_polyTime

private theorem readMarkedBound (store input report tail : Word)
    (h : readMarked store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
  change unpairWords input = some (report, tail) at h
  rw [(FrameWordScans.codec.2.2 _ _ _).mp h]
  unfold TimeModelSpec.pairWords
  simp only [List.length_append]
  omega

private theorem countedPayloadTime :
    polyTime writeCounted id FrameWordScans.recordStream := by
  have hid : polyTime (id : Word → Word) id id :=
    FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hsize (n : Nat) (bits : Word) (i : Nat) (_ : i ≤ n) :
      (id^[i] bits).length ≤ (Polynomial.X : Polynomial Nat).eval
        (CountedWordLoop.encode (n,bits)).length := by
    simp [CountedWordLoop.encode, CountedWordLoop.encodeWith]
  exact RetainedPair.reencode (fun xs : List Word => (xs.length, FrameWordScans.recordStream xs))
    (fun _ => rfl) (fun _ => by simp) (CountedWordLoop.iterateTime hid Polynomial.X hsize)

def eraseInput (p : Nat × Word × List Word) : Word :=
  indexedEncoding (unary p.1, p.2.1, writeCounted p.2.2)

private def prepareErase (p : Nat × Word × List Word) : Nat × TableScan.ScanState :=
  (p.1, some (p.2.1, [], FrameWordScans.recordStream p.2.2))

private theorem prepareEraseTime :
    polyTime eraseInput (CountedWordLoop.encodeWith TableScan.encodeState) prepareErase := by
  let inter (p : Nat × Word × Word) := indexedEncoding (unary p.1, p.2)
  have hstream : polyTime eraseInput inter
      (fun p : Nat × Word × List Word => (p.1, p.2.1, FrameWordScans.recordStream p.2.2)) := by
    let h := RetainedPair.mapRightEncoded false
      (fun p : Word × List Word => separatePair (p.1, writeCounted p.2))
      (fun p => some p) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false writeCounted (fun x => some x) (fun _ => rfl) countedPayloadTime)
    exact RetainedPair.reencode (fun p : Nat × Word × List Word => (unary p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) h
  have hempty : polyTime (id : Word → Word) id (fun w => separatePair ([], w)) := by
    exact prependTime [false]
  have hpair : polyTime separatePair id
      (fun p : Word × Word => TableScan.encodeState (some (p.1, [], p.2))) := by
    have htag : polyTime separatePair id (fun p : Word × Word => true :: separatePair p) :=
      RetainedPair.reencode (separatePair : Word × Word → Word)
        (fun _ => rfl) (fun _ => rfl) (prependTime [true])
    have h := FrameWordScans.polyTime_comp (RetainedPair.mapRight false hempty) htag
    exact RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h
  have hstate : polyTime inter separatePair
      (fun p : Nat × Word × Word => (unary p.1, TableScan.encodeState (some (p.2.1, [], p.2.2)))) :=
    RetainedPair.reencode (fun p : Nat × Word × Word => (unary p.1, p.2))
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false separatePair (fun q => some q) (fun _ => rfl) hpair)
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hstream hstate)
    RetainedPair.concatTime
  exact RetainedPair.reencode (id : Nat × Word × List Word → Nat × Word × List Word)
    (eb := id) (fun _ => rfl) (fun _ => rfl) h

private def scanErase (p : Nat × Word × List Word) : TableScan.ScanState :=
  (TableScan.stepState readMarked)^[p.1] (prepareErase p).2

private theorem scanEraseTime :
    polyTime eraseInput TableScan.encodeState scanErase := by
  obtain ⟨space, hspace⟩ := encStateSize readMarked 1 readMarkedBound
  have hstep := TableScan.stepStateTime readMarked readMarkedTime
  exact FrameWordScans.polyTime_comp prepareEraseTime
    (CountedWordLoop.iterateEncodedTime hstep space hspace)

private theorem recordStream_append (xs ys : List Word) :
    FrameWordScans.recordStream (xs ++ ys) =
      FrameWordScans.recordStream xs ++ FrameWordScans.recordStream ys := by
  simp [FrameWordScans.recordStream]

private theorem readMarked_cons (store x : Word) (xs : List Word) :
    readMarked store (FrameWordScans.recordStream (x :: xs)) =
      some (x, FrameWordScans.recordStream xs) := by
  apply (FrameWordScans.codec.2.2 _ _ _).mpr
  simp [FrameWordScans.recordStream, TimeModelSpec.pairWords, List.append_assoc]

private theorem iterate_scanErase (j : Nat) (store acc : Word) (rs : List Word) :
    (TableScan.stepState readMarked)^[j] (some (store, acc, FrameWordScans.recordStream rs)) =
      if j ≤ rs.length then
        some (store, acc ++ FrameWordScans.recordStream (rs.take j),
          FrameWordScans.recordStream (rs.drop j))
      else none := by
  induction j generalizing acc rs with
  | zero => simp [FrameWordScans.recordStream]
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases rs with
    | nil =>
      simp only [TableScan.stepState, Option.bind_eq_bind, Option.bind_some]
      have h : readMarked store (FrameWordScans.recordStream []) = none := rfl
      simp [h, Function.iterate_fixed (show TableScan.stepState readMarked none = none from rfl)]
    | cons x xs =>
      simp only [TableScan.stepState, Option.bind_eq_bind, Option.bind_some, readMarked_cons]
      rw [ih]
      simp [FrameWordScans.recordStream, List.take_succ_cons, List.append_assoc]

private theorem scanErase_exact (j : Nat) (store : Word) (rs : List Word) :
    scanErase (j, store, rs) =
      if j ≤ rs.length then
        some (store, FrameWordScans.recordStream (rs.take j), FrameWordScans.recordStream (rs.drop j))
      else none := by
  simpa [scanErase, prepareErase] using iterate_scanErase j store [] rs


private def joinedErase (p : Word × Word) : Option (Word × Word) :=
  (unpairWords p.2).map fun (selected, rest) => (p.1 ++ rest, selected)

private theorem joinedEraseTime : polyTime separatePair optionalPair joinedErase := by
  have hread : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, unpairWords p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id (fun q => some q) (fun _ => rfl)
        TopicsUA.CSP.unpairWords_polyTime)
  let swap (p : Word × Word) := (p.2, p.1)
  have hswap : polyTime optionalPair optionalPair (Option.map swap) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime RetainedPair.swapTime)
  have hswapRight : polyTime RetainedPair.spliceEncoding RetainedPair.spliceEncoding
      (fun p : Word × Option (Word × Word) => (p.1, p.2.map swap)) :=
    RetainedPair.reencode (id : Word × Option (Word × Word) → Word × Option (Word × Word))
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false optionalPair (fun q => some q) (fun _ => rfl) hswap)
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hread hswapRight)
    RetainedPair.spliceTime
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  change optionalPair ((unpairWords p.2).map (fun (selected, rest) =>
    (p.1 ++ rest, selected))) = optionalPair (((unpairWords p.2).map swap).map
      (fun (mid, tail) => (p.1 ++ mid, tail)))
  cases unpairWords p.2 with
  | none => rfl
  | some q => cases q; rfl

private def rawRemaining (input : Word) : Word :=
  (IndexedDomains.readReply (CountedRecords.flatten
    ((IndexedDomains.readReply (FrameWordScansSpec.emit input)).getD []))).getD []

private theorem rawRemainingTime : polyTime id id rawRemaining := by
  have hflatten := RetainedPair.bind FrameWordScans.emitTime CountedRecords.flattenTime
  have houtput : polyTime id id
      (fun w => CountedRecords.flatten ((IndexedDomains.readReply (FrameWordScansSpec.emit w)).getD [])) := by
    apply RetainedPair.forget
    apply RetainedPair.reencode (id : Word → Word) (eb := id) (fun _ => rfl) ?_ hflatten
    intro input
    change separatePair (input, CountedRecords.flatten
      ((IndexedDomains.readReply (FrameWordScansSpec.emit input)).getD [])) =
      separatePair (input, ((RetainedPair.nextArgument true (FrameWordScansSpec.emit input)).map
        CountedRecords.flatten).getD [])
    cases h : FrameWordScansSpec.emit input with
    | nil => rfl
    | cons b rest => cases b <;> rfl
  have hself : polyTime (id : Word → Word) id id :=
    FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hstrip : polyTime id id (fun x => (IndexedDomains.readReply x).getD []) := by
    have h := RetainedPair.bind (RetainedPair.retain hself) hself
    apply RetainedPair.forget
    apply RetainedPair.reencode (id : Word → Word) (eb := id) (fun _ => rfl) ?_ h
    intro input
    change separatePair (input, (IndexedDomains.readReply input).getD []) = _
    cases input with
    | nil => rfl
    | cons b rest => cases b <;> rfl
  exact FrameWordScans.polyTime_comp houtput hstrip

private theorem rawRemaining_exact (rs : List Word) :
    rawRemaining (FrameWordScans.recordStream rs) = FrameEncodingSpec.writeList id rs := by
  unfold rawRemaining
  rw [emit_exact, IndexedDomains.readReply_reply]
  simp only [Option.getD_some, CountedRecords.flatten_writeCounted, FrameEncodingSpec.writeList,
    List.flatMap_id]
  rfl

private def recordsFinish (p : Word × Word) : Option (Word × Word) :=
  (joinedErase p).map fun (rem, selected) => (selected, rawRemaining rem)

private theorem recordsFinishTime : polyTime separatePair optionalPair recordsFinish := by
  have hR : polyTime separatePair separatePair (fun q : Word × Word => (q.2, rawRemaining q.1)) :=
    FrameWordScans.polyTime_comp (RetainedPair.mapLeft rawRemainingTime) RetainedPair.swapTime
  have hopt : polyTime optionalPair optionalPair
      (Option.map (fun q : Word × Word => (q.2, rawRemaining q.1))) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime hR)
  exact FrameWordScans.polyTime_comp joinedEraseTime hopt

def eraseResultEncoding (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

def optionalEraseResult (p : Option (Word × Word × Word)) : Word :=
  FrameEncodingSpec.frameReply (p.map eraseResultEncoding)

private def finishErase (input : TableScan.ScanState) : Option (Word × Word × Word) :=
  input.bind fun (store, written, suffix) =>
    (recordsFinish (written, suffix)).map fun (selected, rem) => (store, selected, rem)

private theorem finishEraseTime : polyTime TableScan.encodeState optionalEraseResult finishErase := by
  have hmap : polyTime eraseResultEncoding RetainedPair.spliceEncoding
      (fun p : Word × Word × Word => (p.1, recordsFinish p.2)) :=
    RetainedPair.reencode (id : Word × Word × Word → Word × Word × Word)
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false separatePair (fun p => some p) (fun _ => rfl)
        recordsFinishTime)
  have hkeep := FrameWordScans.polyTime_comp hmap RetainedPair.promoteOptionalTime
  apply RetainedPair.reencode (id : TableScan.ScanState → TableScan.ScanState)
    (eb := id) (fun p => by cases p <;> rfl) ?_ (RetainedPair.runOptional hkeep)
  intro p
  cases p with
  | none => rfl
  | some q =>
    rcases q with ⟨store, written, suffix⟩
    change optionalEraseResult ((recordsFinish (written, suffix)).map (fun (selected, rem) =>
      (store, selected, rem))) = optionalPair ((recordsFinish (written, suffix)).map
      (fun value => (store, separatePair value)))
    cases recordsFinish (written, suffix) <;> rfl

def eraseAt (p : Nat × Word × List Word) : Option (Word × Word × Word) :=
  finishErase (scanErase p)

theorem eraseAtTime : polyTime eraseInput optionalEraseResult eraseAt :=
  FrameWordScans.polyTime_comp scanEraseTime finishEraseTime

private theorem take_drop_eraseIdx (rs : List Word) (j : Nat) :
    rs.take j ++ (rs.drop j).drop 1 = rs.eraseIdx j := by
  induction j generalizing rs with
  | zero => cases rs <;> rfl
  | succ j ih =>
    cases rs with
    | nil => simp
    | cons x xs =>
      rw [List.take_succ_cons, List.drop_succ_cons, List.cons_append, List.eraseIdx_cons_succ,
        ih]

theorem eraseAt_exact (store : Word) (rs : List Word) (j : Nat) :
    eraseAt (j, store, rs) = rs[j]?.map fun selected =>
      (store, selected, FrameEncodingSpec.writeList id (rs.eraseIdx j)) := by
  unfold eraseAt
  rw [scanErase_exact]
  by_cases h : j ≤ rs.length
  · rw [ite_eq_left h]
    cases he : rs.drop j with
    | nil =>
      have hget : rs[j]? = none := by
        have heq : (rs.drop j)[0]? = none := by simp [he]
        simpa only [List.getElem?_drop, Nat.add_zero] using heq
      simp [hget, finishErase, recordsFinish, joinedErase, FrameWordScans.recordStream,
        TimeModelSpec.unpairWords, TimeModelSpec.readUnary]
    | cons x xs =>
      have hget : rs[j]? = some x := by
        have heq : (rs.drop j)[0]? = some x := by simp [he]
        simpa only [List.getElem?_drop, Nat.add_zero] using heq
      have hjoin : (unpairWords (FrameWordScans.recordStream (x :: xs))) =
          some (x, FrameWordScans.recordStream xs) := readMarked_cons store x xs
      have he' : rs.take j ++ xs = rs.eraseIdx j := by
        simpa [he] using take_drop_eraseIdx rs j
      simp [hget, finishErase, recordsFinish, joinedErase, hjoin,
        ← recordStream_append, rawRemaining_exact, he']
  · rw [ite_eq_right h]
    have hget : rs[j]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    simp [finishErase, hget]


private theorem rawTables_counted (input store bits : Word)
    (h : rawTables number w input = some (store, bits)) :
    ∃ rs : List Word, bits = writeCounted rs := by
  unfold rawTables TableScan.collectRecord at h
  cases hR : FrameEncodingSpec.readRecord input with
  | none => simp [hR] at h
  | some R =>
    simp only [hR, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp only [someMapTables, Option.bind_some, Option.map_some, prepareTables_exact] at h
      exact ⟨R.tables.map writeTable, (Prod.mk.inj (Option.some.inj h)).2.symm⟩
    · simp at h

private theorem prepareFrame_counted (input store bits : Word)
    (h : prepareFrame number w k input = some (store, bits)) :
    ∃ rs : List Word, bits = writeCounted rs := by
  unfold prepareFrame at h
  split at h
  · exact rawTables_counted number w input store bits h
  · contradiction

private theorem validOrdinal_read {ord : Word} (h : validOrdinal ord = true) :
    ∃ i : Nat, readUnary ord = some (i, []) := by
  unfold validOrdinal at h
  cases hr : readUnary ord with
  | none => simp [hr] at h
  | some q =>
    rcases q with ⟨j, tail⟩
    cases tail
    · exact ⟨j, rfl⟩
    · simp [hr] at h

private theorem chooseIndexed_view (p : Word × (Word × Word)) (payload sel : Word)
    (h : chooseIndexed p = some (payload, sel)) :
    payload = indexedEncoding p ∧ validOrdinal p.1 = true := by
  unfold chooseIndexed at h
  split at h
  · rename_i hv
    obtain ⟨x, _, he⟩ := Option.map_eq_some_iff.mp h
    exact ⟨(Prod.mk.inj he).1.symm, hv⟩
  · contradiction

private theorem prepareIndexed_wire (p : Word × Word) (payload selected : Word)
    (h : prepareIndexed number w k p = some (payload, selected)) :
    ∃ (j : Nat) (store : Word) (rs : List Word), payload = eraseInput (j, store, rs) := by
  unfold prepareIndexed at h
  obtain ⟨⟨store, bits⟩, hF, hP⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hp, hv⟩ := chooseIndexed_view _ payload selected hP
  obtain ⟨j, hj⟩ := validOrdinal_read hv
  obtain ⟨rs, hrs⟩ := prepareFrame_counted number w k p.1 store bits hF
  have hord := readUnary_exact.mp hj
  simp only [List.append_nil] at hord
  exact ⟨j, store, rs, by simpa [eraseInput, hrs, hord] using hp⟩

private def viewErase (input : Word) : Option (Nat × Word × List Word) := do
  let (ord, fields) ← readSeparatePair input
  let (store, counted) ← readSeparatePair fields
  let (j, []) ← readUnary ord | none
  let rs ← FrameWordScansSpec.readWhole counted
  some (j, store, rs)

private theorem viewErase_exact (q : Nat × Word × List Word) :
    viewErase (eraseInput q) = some q := by
  rcases q with ⟨j, store, rs⟩
  have hc : FrameWordScansSpec.readWhole (writeCounted rs) = some rs := by
    have hr : FrameWordScansSpec.readCounted (writeCounted rs) = some (rs, []) := by
      simpa only [List.append_nil] using FrameWordScans.codec.1 rs []
    simp [FrameWordScansSpec.readWhole, hr]
  have hu : readUnary (unary j) = some (j, []) := readUnary_exact.mpr (by simp)
  simp [viewErase, eraseInput, indexedEncoding, hc, hu,
    (FrameWordScans.separatePairCodec _ _ _).mpr rfl]

private noncomputable def readyErase (p : Word × Word) : Option ((Nat × Word × List Word) × Word) := do
  let (payload, sel) ← prepareIndexed number w k p
  let q ← viewErase payload
  some (q, sel)

private def readyEraseEncoding (o : Option ((Nat × Word × List Word) × Word)) : Word :=
  FrameEncodingSpec.frameReply (o.map fun (q, sel) => separatePair (eraseInput q, sel))

private theorem readyEraseTime : polyTime separatePair readyEraseEncoding (readyErase number w k) := by
  apply RetainedPair.reencode (id : Word × Word → Word × Word)
    (fun _ => rfl) ?_ (prepareIndexedTime number w k)
  intro p
  unfold readyErase
  cases hi : prepareIndexed number w k p with
  | none => simp [readyEraseEncoding, hi, id_eq, TimeModelSpec.optionalPair, FrameEncodingSpec.frameReply]
  | some selectedData =>
    rcases selectedData with ⟨payload, sel⟩
    obtain ⟨j, store, rs, he⟩ := prepareIndexed_wire number w k p payload sel hi
    simp [he, hi, readyEraseEncoding, viewErase_exact, TimeModelSpec.optionalPair,
      FrameEncodingSpec.frameReply]

/-- Parse and validate the frame, select the original occurrence, and return
the domain dictionary, selected raw table, and remaining raw counted list. -/
noncomputable def prepareReplacement (p : Word × Word) : Option (Word × Word × Word) :=
  (readyErase number w k p).bind fun (q, _) => eraseAt q

theorem prepareReplacementTime :
    polyTime separatePair optionalEraseResult (prepareReplacement number w k) := by
  let ready (p : (Nat × Word × List Word) × Word) := separatePair (eraseInput p.1, p.2)
  have hbody : polyTime ready optionalEraseResult (fun p : (Nat × Word × List Word) × Word => eraseAt p.1) :=
    FrameWordScans.polyTime_comp (f := Prod.fst) (g := eraseAt) (ScopeMask.pairFirst eraseInput id) eraseAtTime
  have hopt : polyTime readyEraseEncoding optionalEraseResult
      (fun o : Option ((Nat × Word × List Word) × Word) => o.bind fun (q, _) => eraseAt q) := by
    apply RetainedPair.reencode (id : Option ((Nat × Word × List Word) × Word) →
      Option ((Nat × Word × List Word) × Word)) (eb := id)
      (fun o => by cases o <;> rfl) ?_ (RetainedPair.runOptional hbody)
    intro o
    cases o with
    | none => rfl
    | some p => rcases p with ⟨q, sel⟩; rfl
  exact FrameWordScans.polyTime_comp (readyEraseTime number w k) hopt

theorem prepareReplacement_exact (S : Frame.{u,0} w) (hS : arityBounded k S)
    (hD : ∀ x, (S.domains x).Nonempty) (j : Nat) :
    prepareReplacement number w k (FrameEncodingSpec.frameWord number S, unary j) =
      ((recordOf number S).tables.map writeTable)[j]?.map
        (fun sel => (DomainHeader.encode (recordOf number S).domains, sel,
          FrameEncodingSpec.writeList id (((recordOf number S).tables.map writeTable).eraseIdx j))) := by
  unfold prepareReplacement readyErase
  rw [prepareIndexed_exact number w k S hS hD]
  let rs := (recordOf number S).tables.map writeTable
  let store := DomainHeader.encode (recordOf number S).domains
  change ((rs[j]?.map (fun T => (eraseInput (j, store, rs), T))).bind
    (fun (payload, sel) => (viewErase payload).bind (fun q => some (q, sel)))).bind
      (fun (q, _) => eraseAt q) = (rs[j]?).map
        (fun sel => (store, sel, FrameEncodingSpec.writeList id (rs.eraseIdx j)))
  cases h : rs[j]? with
  | none => rfl
  | some sel =>
    simp only [Option.map_some, Option.bind_some, viewErase_exact, eraseAt_exact, h]


/-- Successful selection and deletion imply that the supplied occurrence
ordinal consumed its entire field and was within the canonical frame. -/
theorem prepareReplacement_valid (p : Word × Word) (out : Word × Word × Word)
    (h : prepareReplacement number w k p = some out) :
    ∃ (j : Nat) (S : Frame w), readUnary p.2 = some (j, []) ∧
      FrameEncodingSpec.parseFrame number w k p.1 = some S ∧ j < S.tables.length := by
  unfold prepareReplacement readyErase at h
  cases hi : prepareIndexed number w k p with
  | none => simp [hi] at h
  | some data => exact prepareIndexed_valid number w k p data hi

end OccurrenceDeletion

end Input

end InputMachine


section ChildrenAdapter

open FrameEncoding
open FrameEncodingSpec (TableRecord readTable writeTable frameReply)
open TimeModelSpec (Word separatePair optionalPair polyTime)
open private prependTime taggedEncoding from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

private def wholeTable (input : Word) : Option TableRecord := do
  let (T, []) ← readTable input | none
  some T

private def tableAndTail (p : TableRecord × Word) : Word :=
  separatePair (writeTable p.1, p.2)

private def emptyTailFlag (tail : Word) : Word :=
  if tail.isEmpty then [true] else []

private theorem emptyTailFlagTime : polyTime (id : Word → Word) id emptyTailFlag := by
  have h : FrameLocalTablesSpec.RetainingTime emptyTailFlag :=
    FrameLocalTables.finiteLookupTime 0 _ (by intro tail h; cases tail <;> simp_all [emptyTailFlag])
  exact FrameWordScans.polyTime_comp h RetainedPair.secondTime

private theorem wholeTableTime : polyTime id (taggedEncoding writeTable) wholeTable := by
  have hsplit : polyTime id (taggedEncoding tableAndTail) readTable := by
    refine RetainedPair.reencode (id : Word → Word) (eb := optionalPair)
      (f := TablePrefix.split) (fun _ => rfl) ?_ TablePrefix.splitTime
    intro input
    cases h : readTable input with
    | none => simp [TablePrefix.split, h, taggedEncoding, TimeModelSpec.optionalPair]
    | some p =>
      rcases p with ⟨T, tail⟩
      simp [TablePrefix.split, h, taggedEncoding, tableAndTail, TimeModelSpec.optionalPair]
  have htable : polyTime tableAndTail writeTable (Prod.fst : TableRecord × Word → TableRecord) :=
    ScopeMask.pairFirst writeTable id
  have htail : polyTime tableAndTail id (Prod.snd : TableRecord × Word → Word) :=
    ScopeMask.pairSecond writeTable id
  have hprefix : polyTime writeTable id (fun T : TableRecord => true :: writeTable T) :=
    RetainedPair.reencode writeTable (eb := id) (fun _ => rfl) (fun _ => rfl) (prependTime [true])
  have hgate : polyTime tableAndTail id (fun p => emptyTailFlag p.2) :=
    FrameWordScans.polyTime_comp htail emptyTailFlagTime
  have htag : polyTime tableAndTail id (fun p => true :: writeTable p.1) :=
    FrameWordScans.polyTime_comp (g := fun T : TableRecord => true :: writeTable T) htable hprefix
  have hr : polyTime tableAndTail id (fun p =>
      RetainedPair.selectPayload (true :: writeTable p.1, emptyTailFlag p.2)) :=
    FrameWordScans.polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) htag hgate)
      RetainedPair.selectPayloadTime
  have h := FrameWordScans.polyTime_comp hsplit (RetainedPair.runOptional hr)
  refine RetainedPair.reencode (id : Word → Word) (eb := id) (fun _ => rfl) ?_ h
  intro input
  cases hread : readTable input with
  | none => simp [wholeTable, taggedEncoding, hread]
  | some p =>
    rcases p with ⟨T, tail⟩
    cases tail <;>
      simp [wholeTable, taggedEncoding, hread, RetainedPair.selectPayload,
        emptyTailFlag]

/-- Parse the complete selected table word before accessing its indexed
domains and enumerating the local children. -/
noncomputable def weakeningChildrenFromTable {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (p : Word × Word) : Word :=
  ((wholeTable p.2).map (fun T => weakeningChildrenWord number w k (p.1, T))).getD []

theorem weakeningChildrenFromTableTime {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime separatePair id (weakeningChildrenFromTable number w k) := by
  have hparsed : polyTime separatePair
      (fun p : Word × Option TableRecord => separatePair (p.1, taggedEncoding writeTable p.2))
      (fun p : Word × Word => (p.1, wholeTable p.2)) := by
    exact RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl) (RetainedPair.mapRightEncoded false id some (fun _ => rfl) wholeTableTime)
  have hpromote : polyTime
      (fun p : Word × Option TableRecord => separatePair (p.1, taggedEncoding writeTable p.2))
      (taggedEncoding RecordNormalization.inspectArgument)
      (fun p => p.2.map fun T => (p.1, T)) := by
    refine RetainedPair.reencode (id : Word × Option TableRecord → Word × Option TableRecord)
      (fun p => ?_) (fun p => ?_) (RetainedPair.promoteEncodedTime writeTable)
    · rcases p with ⟨_, _ | _⟩ <;> rfl
    · rcases p with ⟨_, _ | _⟩ <;> rfl
  have hrun := RetainedPair.runOptional (eb := id) (weakeningChildrenWordTime number w k)
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hparsed hpromote) hrun
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (eb := id)
    (fun _ => rfl) ?_ h
  intro p
  simp [weakeningChildrenFromTable, Function.comp_def]

theorem weakeningChildrenFromTable_writeTable {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (store : Word) (T : TableRecord) :
    weakeningChildrenFromTable number w k (store, writeTable T) =
      weakeningChildrenWord number w k (store, T) := by
  have h := readTable_writeTable T []
  rw [List.append_nil] at h
  simp [weakeningChildrenFromTable, wholeTable, h]

theorem weakeningChildrenFromTable_reject {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (store input : Word) (hbad : (readTable input).map Prod.snd ≠ some []) :
    weakeningChildrenFromTable number w k (store, input) = [] := by
  cases h : readTable input with
  | none => simp [weakeningChildrenFromTable, wholeTable, h]
  | some p =>
    obtain ⟨T, tail⟩ := p
    cases tail with
    | nil => exact (hbad (by simp [h])).elim
    | cons bit tail => simp [weakeningChildrenFromTable, wholeTable, h]

/-- Convert the opaque child transport into the ordinary counted table body.
A rejecting table input still yields the empty word. -/
noncomputable def weakeningChildrenBody {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (p : Word × Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten
    (QueryDispatch.strip (weakeningChildrenFromTable number w k p)))

theorem weakeningChildrenBodyTime {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat) :
    polyTime separatePair id (weakeningChildrenBody number w k) :=
  FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp (g := CountedRecords.flatten)
      (FrameWordScans.polyTime_comp (weakeningChildrenFromTableTime number w k) QueryDispatch.stripTime)
      CountedRecords.flattenTime)
    QueryDispatch.stripTime

theorem weakeningChildrenBody_of_reply {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)
    (p : Word × Word) (children : List TableRecord)
    (h : weakeningChildrenFromTable number w k p = true ::
      FrameWordScansSpec.writeCounted (children.map writeTable)) :
    weakeningChildrenBody number w k p = FrameEncodingSpec.writeList writeTable children := by
  unfold weakeningChildrenBody
  rw [h]
  change QueryDispatch.strip (CountedRecords.flatten
    (FrameWordScansSpec.writeCounted (children.map writeTable))) = _
  rw [CountedRecords.flatten_writeCounted]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, FrameEncodingSpec.writeList,
    List.flatMap_def]

end ChildrenAdapter


section SortWords

open TimeModelSpec (Word unary readUnary polyTime separatePair)
open FrameWordScansSpec FrameWordScans Turing
open Function (update)
open Polynomial (C X)
open private RetainStack RetainLabel CountedWorkLabel retainWork
  countedWorkTime countedWorkCode retainingCode
  recordStream_cons_ne_nil cons_recordStream recordStream_cons_length recordStream_length_ge
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private duplicate_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Insert one word in lexicographic order, suppressing an equal word. -/
def insertKeyWord (x : Word) : List Word → List Word
  | [] => [x]
  | y :: ys =>
    match compare x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: insertKeyWord x ys

private theorem mem_insertKeyWord (x y : Word) (xs : List Word) :
    y ∈ insertKeyWord x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertKeyWord]
  | cons z xs ih =>
    cases hc : compare x z with
    | lt => simp [insertKeyWord, hc]
    | eq =>
      have e := Std.compare_eq_iff_eq.mp hc
      subst z
      simp [insertKeyWord]
    | gt => simp only [insertKeyWord, hc, List.mem_cons, ih]; tauto

private theorem keyWordCompareLt (x y : Word) :
    compare x y = .lt ↔ x < y := by
  change List.compareLex compare x y = .lt ↔ _
  induction x generalizing y with
  | nil => cases y <;> simp [List.compareLex]
  | cons x xs ih =>
    cases y with
    | nil => simp [List.compareLex]
    | cons y ys =>
      change List.compareLex compare (x :: xs) (y :: ys) = .lt ↔ List.Lex (· < ·) (x :: xs) (y :: ys)
      rw [List.compareLex_cons_cons, List.cons_lex_cons_iff]
      cases x <;> cases y <;> simp [ih, show compare false true = .lt by rfl,
        show compare true false = .gt by rfl]

private theorem keyWordCompareGt (x y : Word) :
    compare x y = .gt ↔ y < x := by
  rw [← keyWordCompareLt]
  rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := y) (b := x)]
  cases compare x y <;> decide

private theorem insertKeyWord_sorted (x : Word) (xs : List Word)
    (hs : xs.Pairwise (· < ·)) : (insertKeyWord x xs).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [insertKeyWord]
  | cons y ys ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hs
    cases hc : compare x y with
    | lt =>
      have hxy := (keyWordCompareLt x y).mp hc
      rw [insertKeyWord, hc]
      exact List.pairwise_cons.mpr ⟨fun z hz => (List.mem_cons.mp hz).elim
        (fun e => e.symm ▸ hxy) (fun h => hxy.trans (hhead z h)), hs⟩
    | eq => simpa only [insertKeyWord, hc] using hs
    | gt =>
      rw [insertKeyWord, hc]
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_, ih htail⟩
      rcases (mem_insertKeyWord x z ys).mp hz with he | hz
      · exact he.symm ▸ (keyWordCompareGt x y).mp hc
      · exact hhead z hz

private theorem insertKeyWord_streamLength (x : Word) (xs : List Word) :
    (recordStream (insertKeyWord x xs)).length ≤
      (TimeModelSpec.pairWords x []).length + (recordStream xs).length := by
  induction xs with
  | nil => simp [insertKeyWord, recordStream]
  | cons y ys ih =>
    cases h : compare x y <;> simp only [insertKeyWord, h, recordStream_cons_length]
    · omega
    · omega
    · omega

private def keyWordDelta (x : Word) : List Word → Nat
  | [] => 1
  | y :: ys =>
    match compare x y with
    | .lt => 1
    | .eq => 0
    | .gt => keyWordDelta x ys

private theorem insertKeyWord_length (x : Word) (xs : List Word) :
    (insertKeyWord x xs).length = xs.length + keyWordDelta x xs := by
  induction xs with
  | nil => simp [insertKeyWord, keyWordDelta]
  | cons y ys ih =>
    cases h : compare x y <;> simp [insertKeyWord, keyWordDelta, h, ih, Nat.add_right_comm]

/-- Sort and deduplicate length-delimited opaque records by their word order. -/
def sortKeyWords (xs : List Word) (start : List Word := []) : List Word :=
  xs.foldl (fun sorted x => insertKeyWord x sorted) start

theorem sortKeyWords_sorted (xs : List Word) (start : List Word)
    (hs : start.Pairwise (· < ·)) : (sortKeyWords xs start).Pairwise (· < ·) := by
  induction xs generalizing start with
  | nil => exact hs
  | cons x xs ih => exact ih _ (insertKeyWord_sorted _ _ hs)

theorem mem_sortKeyWords (x : Word) (xs start : List Word) :
    x ∈ sortKeyWords xs start ↔ x ∈ xs ∨ x ∈ start := by
  induction xs generalizing start with
  | nil => simp [sortKeyWords]
  | cons y ys ih =>
    change x ∈ sortKeyWords ys (insertKeyWord y start) ↔ _
    rw [ih, mem_insertKeyWord]
    simp only [List.mem_cons]
    tauto

def sortKeyWordReply (input : Word) : Word :=
  reply ((readWhole input).map (fun xs => writeCounted (sortKeyWords xs)))

theorem sortKeyWordReply_written (xs : List Word) :
    sortKeyWordReply (writeCounted xs) = true :: writeCounted (sortKeyWords xs) := by
  have h := codec.1 xs []
  rw [List.append_nil] at h
  simp [sortKeyWordReply, readWhole, h, reply]

private inductive SortLabel where
  | outer | outerRestore (b : Bool) | outerFinish
  | scan (inner : Bool) (phase : Fin 8)
  | inner | innerRestore (b : Bool)
  | dupX | revX | prefixX | dupY | revY | prefixY
  | compare | compareRight (b : Option Bool)
  | clearX (o : Ordering) | clearY (o : Ordering)
  | appendX (more : Bool) | appendX' (more : Bool) | tick (more : Bool)
  | discardX | appendY (more : Bool) | appendY' (more : Bool)
  | copyTail | restoreSorted
  deriving Fintype

private def sortCode {L : Type} (l : SortLabel → L) (finish reject : L) :
    SortLabel → Instruction RetainStack L
  | .outer => .pop RetainStack.source (fun b => b.elim (l .outerFinish) (fun bit => l (.outerRestore bit)))
  | .outerRestore bit => .push RetainStack.source bit (l (.scan false 0))
  | .outerFinish => .transfer RetainStack.search RetainStack.accumulator (by decide) finish
  | .scan inner phase =>
    let scanInput := if inner then RetainStack.search else RetainStack.source
    let target := if inner then RetainStack.comparison else RetainStack.candidate
    match phase.val with
    | 0 => .pop scanInput (unaryNext (l (.scan inner 1)) (l (.scan inner 3)) reject)
    | 1 => .push RetainStack.length true (l (.scan inner 2))
    | 2 => .push target true (l (.scan inner 0))
    | 3 => .push target false (l (.scan inner 4))
    | 4 => .pop RetainStack.length (fun b => if b.isSome then l (.scan inner 5)
      else if inner then l .dupX else l .inner)
    | 5 => .pop scanInput (unaryNext (l (.scan inner 7)) (l (.scan inner 6)) reject)
    | 6 => .push target false (l (.scan inner 4))
    | _ => .push target true (l (.scan inner 4))
  | .inner => .pop RetainStack.search (fun b => b.elim (l (.appendX false)) (fun bit => l (.innerRestore bit)))
  | .innerRestore bit => .push RetainStack.search bit (l (.scan true 0))
  | .dupX => .duplicate RetainStack.candidate RetainStack.trial RetainStack.a (by decide) (by decide) (by decide) (l .revX)
  | .revX => .transfer RetainStack.a RetainStack.candidate (by decide) (l .prefixX)
  | .prefixX => .pop RetainStack.trial (unaryNext (l .prefixX) (l .dupY) reject)
  | .dupY => .duplicate RetainStack.comparison RetainStack.searchLength RetainStack.a (by decide) (by decide) (by decide) (l .revY)
  | .revY => .transfer RetainStack.a RetainStack.comparison (by decide) (l .prefixY)
  | .prefixY => .pop RetainStack.searchLength (unaryNext (l .prefixY) (l .compare) reject)
  | .compare => .pop RetainStack.trial (fun b => l (.compareRight b))
  | .compareRight b => .pop RetainStack.searchLength (compareNext (l .compare) (fun o => l (.clearX o)) b)
  | .clearX o => .discard RetainStack.trial (l (.clearY o))
  | .clearY o => .discard RetainStack.searchLength (match o with
      | .lt => l (.appendX true)
      | .eq => l .discardX
      | .gt => l (.appendY false))
  | .appendX more => .transfer RetainStack.candidate RetainStack.a (by decide) (l (.appendX' more))
  | .appendX' more => .transfer RetainStack.a RetainStack.accumulator (by decide) (l (.tick more))
  | .tick more => .push RetainStack.count true (if more then l (.appendY true) else l .restoreSorted)
  | .discardX => .discard RetainStack.candidate (l (.appendY true))
  | .appendY more => .transfer RetainStack.comparison RetainStack.a (by decide) (l (.appendY' more))
  | .appendY' more => .transfer RetainStack.a RetainStack.accumulator (by decide) (if more then l .copyTail else l .inner)
  | .copyTail => .transfer RetainStack.search RetainStack.accumulator (by decide) (l .restoreSorted)
  | .restoreSorted => .transfer RetainStack.accumulator RetainStack.search (by decide) (l .outer)

section
variable {L : Type} (code : L → Instruction RetainStack L)
  (l : SortLabel → L) (finish reject : L)
  (hc : ∀ p, code (l p) = sortCode l finish reject p)
include hc

private def sorterStock (input source sorted rev count cand item : Word) : RetainStack → Word
  | RetainStack.original => input
  | RetainStack.source => source
  | RetainStack.search => sorted
  | RetainStack.accumulator => rev
  | RetainStack.count => count
  | RetainStack.candidate => cand
  | RetainStack.comparison => item
  | _ => []

private abbrev mark (x : Word) : Word := TimeModelSpec.pairWords x []
private abbrev sortConfig (q : L) (r : Option Bool) (s : RetainStack → Word) :
    Config RetainStack L := ⟨some q, r, s⟩

private theorem outerScan (input rev count sorted x : Word) (xs : List Word) (r : Option Bool) :
    Runs code (sortConfig (l .outer) r (sorterStock input (recordStream (x :: xs)) sorted rev count [] []))
      (sortConfig (l .inner) none (sorterStock input (recordStream xs) sorted rev count (mark x).reverse []))
      (3 * (mark x).length + 2) := by
  let stream := recordStream (x :: xs)
  let stock := fun w => sorterStock input w sorted rev count [] []
  obtain ⟨b, rest, e⟩ := List.exists_cons_of_ne_nil (recordStream_cons_ne_nil x xs)
  have hprobe : Runs code (sortConfig (l .outer) r (stock stream))
      (sortConfig (l (.outerRestore b)) (some b) (stock rest)) 1 := by
    apply Runs.one
    simp [sortConfig, sortCode, hc, compile, stock, sorterStock, stream, e]
    funext p
    cases p <;> rfl
  have hrestore : Runs code (sortConfig (l (.outerRestore b)) (some b) (stock rest))
      (sortConfig (l (.scan false 0)) (some b) (stock stream)) 1 := by
    apply Runs.one
    simp [sortConfig, sortCode, hc, compile, stock, sorterStock, stream, e]
    funext p
    cases p <;> rfl
  have h := scanMarkedRecord code RetainStack.source RetainStack.length RetainStack.candidate (by decide) (by decide) (by decide)
    (l (.scan false 0)) (l (.scan false 1)) (l (.scan false 2)) (l (.scan false 3))
    (l (.scan false 4)) (l (.scan false 5)) (l (.scan false 6)) (l (.scan false 7))
    (l .inner) reject (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _)
    (stock stream) (some b) stream rfl
  have hdecode : TimeModelSpec.unpairWords stream = some (x, recordStream xs) :=
    (codec.2.2 _ _ _).2 (cons_recordStream x xs)
  rw [hdecode] at h
  have hi : update (stock stream) RetainStack.source stream = stock stream :=
    Function.update_eq_self _ _
  have ho : update (update (stock stream) RetainStack.source (recordStream xs)) RetainStack.candidate
      ((mark x).reverse ++ stock stream RetainStack.candidate) =
      sorterStock input (recordStream xs) sorted rev count (mark x).reverse [] := by
    funext p
    cases p <;> simp [stock, sorterStock, Function.update]
  have hlen : stream.length - (recordStream xs).length = (mark x).length := by
    simp [stream, recordStream_cons_length]
  dsimp only at h
  rw [hi, ho, hlen] at h
  exact ((hprobe.append hrestore).append h).mono (by omega)

private theorem innerScan (input source rev count x y : Word) (ys : List Word) (r : Option Bool) :
    Runs code (sortConfig (l .inner) r
      (sorterStock input source (recordStream (y :: ys)) rev count (mark x).reverse []))
      (sortConfig (l .dupX) none
        (sorterStock input source (recordStream ys) rev count (mark x).reverse (mark y).reverse))
      (3 * (mark y).length + 2) := by
  let stream := recordStream (y :: ys)
  let stock := fun w => sorterStock input source w rev count (mark x).reverse []
  obtain ⟨b, rest, e⟩ := List.exists_cons_of_ne_nil (recordStream_cons_ne_nil y ys)
  have hprobe : Runs code (sortConfig (l .inner) r (stock stream))
      (sortConfig (l (.innerRestore b)) (some b) (stock rest)) 1 := by
    apply Runs.one
    simp [sortConfig, sortCode, hc, compile, stock, sorterStock, stream, e]
    funext p
    cases p <;> rfl
  have hrestore : Runs code (sortConfig (l (.innerRestore b)) (some b) (stock rest))
      (sortConfig (l (.scan true 0)) (some b) (stock stream)) 1 := by
    apply Runs.one
    simp [sortConfig, sortCode, hc, compile, stock, sorterStock, stream, e]
    funext p
    cases p <;> rfl
  have h := scanMarkedRecord code RetainStack.search RetainStack.length RetainStack.comparison (by decide) (by decide) (by decide)
    (l (.scan true 0)) (l (.scan true 1)) (l (.scan true 2)) (l (.scan true 3))
    (l (.scan true 4)) (l (.scan true 5)) (l (.scan true 6)) (l (.scan true 7))
    (l .dupX) reject (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _) (hc _)
    (stock stream) (some b) stream rfl
  have hdecode : TimeModelSpec.unpairWords stream = some (y, recordStream ys) :=
    (codec.2.2 _ _ _).2 (cons_recordStream y ys)
  rw [hdecode] at h
  have hi : update (stock stream) RetainStack.search stream = stock stream :=
    Function.update_eq_self _ _
  have ho : update (update (stock stream) RetainStack.search (recordStream ys)) RetainStack.comparison
      ((mark y).reverse ++ stock stream RetainStack.comparison) =
      sorterStock input source (recordStream ys) rev count (mark x).reverse (mark y).reverse := by
    funext p
    cases p <;> simp [stock, sorterStock, Function.update]
  have hlen : stream.length - (recordStream ys).length = (mark y).length := by
    simp [stream, recordStream_cons_length]
  dsimp only at h
  rw [hi, ho, hlen] at h
  exact ((hprobe.append hrestore).append h).mono (by omega)

omit hc in
private theorem copyStripped (begin restore skip done : L) (src dst tmp : RetainStack)
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (hb : code begin = .duplicate src dst tmp hsd hst hdt restore)
    (hr : code restore = .transfer tmp src hst.symm skip)
    (hk : code skip = .pop dst (unaryNext skip done reject))
    (stock : RetainStack → Word) (x : Word) (r : Option Bool)
    (sx : stock src = (mark x).reverse) (dz : stock dst = []) (tz : stock tmp = []) :
    Runs code (sortConfig begin r stock) (sortConfig done (some false) (update stock dst x))
      (3 * ((mark x).length + 1)) := by
  let raw := mark x
  let read := update (update (update stock src []) dst raw) tmp raw
  have h₁ := duplicate_runs code begin restore src dst tmp hsd hst hdt hb stock r
  have h₁' : ExactRuns code (sortConfig begin r stock) (sortConfig restore none read) (raw.length + 1) := by
    simpa only [sortConfig, sx, raw, dz, tz, List.reverse_reverse, List.append_nil, List.length_reverse,
      read] using h₁
  have h₂ := transfer_runs code restore skip tmp src hst.symm hr read none
  have heq : update (update read tmp []) src ((read tmp).reverse ++ read src) =
      update stock dst raw := by
    funext j
    rcases eq_or_ne j dst with rfl | hd
    · simp [read, Function.update_of_ne hsd.symm, Function.update_of_ne hdt]
    rcases eq_or_ne j src with rfl | hs
    · simp [read, Function.update_of_ne hsd, Function.update_of_ne hst, sx, raw]
    rcases eq_or_ne j tmp with rfl | ht
    · simp [read, Function.update_of_ne hdt.symm, Function.update_of_ne hst.symm, tz]
    · simp [read, Function.update_of_ne hd, Function.update_of_ne hs, Function.update_of_ne ht]
  rw [heq] at h₂
  have h₂' : ExactRuns code (sortConfig restore none read)
      (sortConfig skip none (update stock dst raw)) (raw.length + 1) := by simpa [read] using h₂
  have hp : readUnary raw = some (x.length, x) := by
    simpa only [raw, TimeModelSpec.pairWords, TimeModelSpec.unary, List.append_nil] using
      readUnary_encode x.length x
  have h₃ := skipUnary_runs code dst skip done reject hk stock none raw
  rw [hp] at h₃
  have hsize : x.length ≤ raw.length := by simp [raw, TimeModelSpec.pairWords]
  change x.length ≤ (mark x).length at hsize
  dsimp only [raw] at h₁' h₂'
  exact ((h₁'.append h₂').append h₃).bounded (by omega)

private def sortBranch (l : SortLabel → L) : Ordering → L
  | .lt => l (.appendX true)
  | .eq => l .discardX
  | .gt => l (.appendY false)

private theorem sortCompare (input source rest rev count x y : Word) :
    let stock := sorterStock input source rest rev count (mark x).reverse (mark y).reverse
    Runs code (sortConfig (l .dupX) none stock)
      (sortConfig (sortBranch l (compare x y)) none stock)
      (20 * ((mark x).length + (mark y).length + 1)) := by
  intro stock
  have h₁ := copyStripped code reject (l .dupX) (l .revX) (l .prefixX) (l .dupY)
    RetainStack.candidate RetainStack.trial RetainStack.a (by decide) (by decide) (by decide) (hc _) (hc _) (hc _) stock x none
    rfl rfl rfl
  have h₂ := copyStripped code reject (l .dupY) (l .revY) (l .prefixY) (l .compare)
    RetainStack.comparison RetainStack.searchLength RetainStack.a (by decide) (by decide) (by decide) (hc _) (hc _) (hc _)
    (update stock RetainStack.trial x) y (some false) rfl rfl rfl
  obtain ⟨xr, yr, r, cmp⟩ := compare_runs code RetainStack.trial RetainStack.searchLength (by decide)
    (l .compare) (fun b => l (.compareRight b)) (fun o => l (.clearX o)) (hc _) (fun b => hc _)
    stock (some false) x y
  let mem := fun a b => update (update stock RetainStack.trial a) RetainStack.searchLength b
  change Runs code (sortConfig (l .compare) (some false) (mem x y))
    (sortConfig (l (.clearX (compare x y))) r (mem xr yr)) _ at cmp
  have hc₁ := discard_runs code (l (.clearX (compare x y))) (l (.clearY (compare x y)))
    RetainStack.trial (hc _) (mem xr yr) r
  have he₁ : update (mem xr yr) RetainStack.trial [] = update stock RetainStack.searchLength yr := by
    funext p
    cases p <;> rfl
  have hl₁ : (mem xr yr) RetainStack.trial = xr := rfl
  rw [he₁, hl₁] at hc₁
  have hc₂ := discard_runs code (l (.clearY (compare x y))) (sortBranch l (compare x y))
    RetainStack.searchLength (hc _) (update stock RetainStack.searchLength yr) none
  have he₂ : update (update stock RetainStack.searchLength yr) RetainStack.searchLength [] = stock := by
    funext p
    cases p <;> rfl
  rw [he₂, Function.update_self] at hc₂
  have bx := FrameWordScansSpec.Runs.stackLength_le cmp RetainStack.trial
  have by' := FrameWordScansSpec.Runs.stackLength_le cmp RetainStack.searchLength
  change xr.length ≤ x.length + 2 * (2 * (x.length + 1)) at bx
  change yr.length ≤ y.length + 2 * (2 * (x.length + 1)) at by'
  have bm₁ : x.length ≤ (mark x).length := by simp [mark, TimeModelSpec.pairWords]
  have bm₂ : y.length ≤ (mark y).length := by simp [mark, TimeModelSpec.pairWords]
  exact ((((h₁.append h₂).append cmp).append (hc₁.bounded le_rfl)).append
    (hc₂.bounded le_rfl)).mono (by omega)

omit hc in
private theorem pushRecord (begin middle done : L) (src : RetainStack)
    (hne₁ : src ≠ RetainStack.a) (hne₂ : src ≠ RetainStack.accumulator)
    (hb : code begin = .transfer src RetainStack.a hne₁ middle)
    (hm : code middle = .transfer RetainStack.a RetainStack.accumulator (by decide) done)
    (stock : RetainStack → Word) (r : Option Bool) (az : stock RetainStack.a = []) :
    Runs code (sortConfig begin r stock)
      (sortConfig done none (update (update stock src []) RetainStack.accumulator (stock src ++ stock RetainStack.accumulator)))
      (2 * ((stock src).length + 1)) := by
  let next := update (update stock src []) RetainStack.a (stock src).reverse
  have h₁ := transfer_runs code begin middle src RetainStack.a hne₁ hb stock r
  have h₁' : ExactRuns code (sortConfig begin r stock) (sortConfig middle none next)
      ((stock src).length + 1) := by simpa [az, next] using h₁
  have h₂ := transfer_runs code middle done RetainStack.a RetainStack.accumulator (by decide) hm next none
  have e : update (update next RetainStack.a []) RetainStack.accumulator ((next RetainStack.a).reverse ++ next RetainStack.accumulator) =
      update (update stock src []) RetainStack.accumulator (stock src ++ stock RetainStack.accumulator) := by
    simp [next, Function.update_idem, Function.update_of_ne, hne₂.symm]
    funext p
    rcases eq_or_ne p RetainStack.accumulator with rfl | hp
    · simp
    rcases eq_or_ne p RetainStack.a with rfl | ha
    · simp [Function.update_of_ne hne₁.symm, az]
    · simp [Function.update_of_ne hp, Function.update_of_ne ha]
  rw [e] at h₂
  have h₂' : ExactRuns code (sortConfig middle none next)
      (sortConfig done none
        (update (update stock src []) RetainStack.accumulator (stock src ++ stock RetainStack.accumulator)))
      ((stock src).length + 1) := by simpa [next] using h₂
  exact (h₁'.append h₂').bounded (by omega)

private theorem sortPushX (input source search rev x y : Word) (n : Nat) (more : Bool)
    (r : Option Bool) :
    Runs code (sortConfig (l (.appendX more)) r
      (sorterStock input source search rev (List.replicate n true) (mark x).reverse y))
      (sortConfig (if more then l (.appendY true) else l .restoreSorted) none
        (sorterStock input source search ((mark x).reverse ++ rev) (List.replicate (n+1) true) [] y))
      (2 * (mark x).length + 3) := by
  let count := List.replicate n true
  let ready := sorterStock input source search rev count (mark x).reverse y
  let after := sorterStock input source search ((mark x).reverse ++ rev) count [] y
  have h := pushRecord code (l (.appendX more)) (l (.appendX' more)) (l (.tick more))
    RetainStack.candidate (by decide) (by decide) (hc _) (hc _) ready r rfl
  have e : update (update ready RetainStack.candidate []) RetainStack.accumulator
      (ready RetainStack.candidate ++ ready RetainStack.accumulator) = after := by
    funext p
    cases p <;> rfl
  rw [e] at h
  have h' : Runs code (sortConfig (l (.appendX more)) r ready)
      (sortConfig (l (.tick more)) none after) (2 * ((mark x).length + 1)) := by
    simpa [ready, sorterStock] using h
  have next : Runs code (sortConfig (l (.tick more)) none after)
      (sortConfig (if more then l (.appendY true) else l .restoreSorted) none
        (sorterStock input source search ((mark x).reverse ++ rev) (List.replicate (n+1) true) [] y)) 1 := by
    apply Runs.one
    simp [sortConfig, compile, hc, sortCode, after, sorterStock, count, List.replicate_succ]
    funext p
    cases p <;> rfl
  exact (h'.append next).mono (by omega)

private theorem sortPushY (input source search rev count x y : Word) (more : Bool) :
    Runs code (sortConfig (l (.appendY more)) none
      (sorterStock input source search rev count x (mark y).reverse))
      (sortConfig (if more then l .copyTail else l .inner) none
        (sorterStock input source search ((mark y).reverse ++ rev) count x []))
      (2 * (mark y).length + 2) := by
  let ready := sorterStock input source search rev count x (mark y).reverse
  have h := pushRecord code (l (.appendY more)) (l (.appendY' more))
    (if more then l .copyTail else l .inner) RetainStack.comparison (by decide) (by decide) (hc _) (hc _)
    ready none rfl
  have e : update (update ready RetainStack.comparison []) RetainStack.accumulator (ready RetainStack.comparison ++ ready RetainStack.accumulator) =
      sorterStock input source search ((mark y).reverse ++ rev) count x [] := by
    funext p
    cases p <;> rfl
  rw [e] at h
  simpa [ready, sorterStock, Nat.mul_add] using h

private theorem sortRestore (input source rev count : Word) :
    Runs code (sortConfig (l .restoreSorted) none (sorterStock input source [] rev count [] []))
      (sortConfig (l .outer) none (sorterStock input source rev.reverse [] count [] []))
      (rev.length + 1) := by
  let stk := sorterStock input source [] rev count [] []
  have h := transfer_runs code (l .restoreSorted) (l .outer) RetainStack.accumulator RetainStack.search (by decide)
    (hc _) stk none
  have e : update (update stk RetainStack.accumulator []) RetainStack.search ((stk RetainStack.accumulator).reverse ++ stk RetainStack.search) =
      sorterStock input source rev.reverse [] count [] [] := by
    simp only [stk, sorterStock, List.append_nil]
    funext p
    cases p <;> rfl
  rw [e] at h
  exact h.bounded le_rfl

private theorem sortCopyTail (input source search rev count : Word) :
    Runs code (sortConfig (l .copyTail) none (sorterStock input source search rev count [] []))
      (sortConfig (l .outer) none (sorterStock input source (rev.reverse ++ search) [] count [] []))
      (rev.length + 2 * search.length + 2) := by
  let stk := sorterStock input source search rev count [] []
  have h := transfer_runs code (l .copyTail) (l .restoreSorted) RetainStack.search RetainStack.accumulator (by decide)
    (hc _) stk none
  have e : update (update stk RetainStack.search []) RetainStack.accumulator ((stk RetainStack.search).reverse ++ stk RetainStack.accumulator) =
      sorterStock input source [] (search.reverse ++ rev) count [] [] := by
    funext p
    cases p <;> rfl
  rw [e] at h
  have hr := sortRestore code l finish reject hc input source (search.reverse ++ rev) count
  have hr' := (h.bounded le_rfl).append hr
  simp only [List.reverse_append, List.reverse_reverse, List.length_append, List.length_reverse] at hr'
  exact hr'.mono (by change search.length + 1 + (search.length + rev.length + 1) ≤ _; omega)

private theorem sortInsertion (budget : Nat) (input source rev x : Word) (ys : List Word)
    (n : Nat) (r : Option Bool)
    (hb : (mark x).length + (recordStream ys).length + rev.length ≤ budget) :
    Runs code (sortConfig (l .inner) r
      (sorterStock input source (recordStream ys) rev (List.replicate n true) (mark x).reverse []))
      (sortConfig (l .outer) none (sorterStock input source
        (rev.reverse ++ recordStream (insertKeyWord x ys)) []
        (List.replicate (n + keyWordDelta x ys) true) [] []))
      ((ys.length + 1) * (100 * (budget + 1))) := by
  induction ys generalizing rev r with
  | nil =>
    let count := List.replicate n true
    let stock := sorterStock input source [] rev count (mark x).reverse []
    have h : Runs code (sortConfig (l .inner) r stock)
        (sortConfig (l (.appendX false)) none stock) 1 := by
      apply Runs.one
      simp [sortConfig, compile, hc, sortCode, stock, sorterStock]
    have hx := sortPushX code l finish reject hc input source [] rev x [] n false none
    have hr := sortRestore code l finish reject hc input source ((mark x).reverse ++ rev)
      (List.replicate (n + 1) true)
    have hf := (h.append hx).append hr
    have bound : 1 + (2 * (mark x).length + 3) + (((mark x).reverse ++ rev).length + 1) ≤
        100 * (budget + 1) := by simp only [List.length_append, List.length_reverse]; omega
    simpa only [stock, count, List.length_nil, Nat.zero_add, Nat.one_mul, insertKeyWord, keyWordDelta,
      recordStream, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.reverse_append,
      List.reverse_reverse] using hf.mono bound
  | cons y ys ih =>
    let count := List.replicate n true
    let tail := recordStream ys
    let rx := (mark x).reverse
    let ry := (mark y).reverse
    have hlen : (recordStream (y :: ys)).length = (mark y).length + tail.length :=
      recordStream_cons_length y ys
    rw [hlen] at hb
    have initial := innerScan code l finish reject hc input source rev count x y ys r
    have cmp := sortCompare code l finish reject hc input source tail rev count x y
    have first := initial.append cmp
    have hs : recordStream (y :: ys) = mark y ++ tail := by simp [recordStream, tail]
    rw [List.length_cons, Nat.succ_mul]
    cases h : compare x y with
    | lt =>
      simp only [h, sortBranch] at first
      have hx := sortPushX code l finish reject hc input source tail rev x ry n true none
      have hy := sortPushY code l finish reject hc input source tail (rx ++ rev)
        (List.replicate (n+1) true) [] y true
      have hz := sortCopyTail code l finish reject hc input source tail (ry ++ (rx ++ rev))
        (List.replicate (n+1) true)
      have full := ((first.append hx).append hy).append hz
      have elapsed : 3 * (mark y).length + 2 + 20 * ((mark x).length + (mark y).length + 1) +
          (2 * (mark x).length + 3) + (2 * (mark y).length + 2) +
          ((ry ++ (rx ++ rev)).length + 2 * tail.length + 2) ≤ 100 * (budget + 1) := by
        simp only [rx, ry, List.length_append, List.length_reverse]
        omega
      have more : 100 * (budget + 1) ≤
          (ys.length + 1) * (100 * (budget + 1)) + 100 * (budget + 1) := Nat.le_add_left _ _
      simp only [rx, ry, insertKeyWord, keyWordDelta, h, recordStream, List.flatMap_cons,
        List.reverse_append, List.reverse_reverse, List.append_assoc, tail] at full ⊢
      exact full.mono (elapsed.trans more)
    | eq =>
      simp only [h, sortBranch] at first
      let ready := sorterStock input source tail rev count rx ry
      have hd := discard_runs code (l .discardX) (l (.appendY true)) RetainStack.candidate
        (hc _) ready none
      have he : update ready RetainStack.candidate [] =
          sorterStock input source tail rev count [] ry := by
        funext p
        cases p <;> rfl
      rw [he] at hd
      have hd' : Runs code (sortConfig (l .discardX) none ready)
          (sortConfig (l (.appendY true)) none (sorterStock input source tail rev count [] ry))
          ((mark x).length + 1) := hd.bounded (by simp [ready, sorterStock, rx])
      have hy := sortPushY code l finish reject hc input source tail rev count [] y true
      have hz := sortCopyTail code l finish reject hc input source tail (ry ++ rev) count
      have full := ((first.append hd').append hy).append hz
      have elapsed : 3 * (mark y).length + 2 + 20 * ((mark x).length + (mark y).length + 1) +
          ((mark x).length + 1) + (2 * (mark y).length + 2) +
          ((ry ++ rev).length + 2 * tail.length + 2) ≤ 100 * (budget + 1) := by
        simp only [ry, List.length_append, List.length_reverse]
        omega
      have more : 100 * (budget + 1) ≤
          (ys.length + 1) * (100 * (budget + 1)) + 100 * (budget + 1) := Nat.le_add_left _ _
      simp only [ry, insertKeyWord, keyWordDelta, h, recordStream, List.flatMap_cons,
        List.reverse_append, List.reverse_reverse, List.append_assoc, Nat.add_zero, tail] at full ⊢
      exact full.mono (elapsed.trans more)
    | gt =>
      simp only [h, sortBranch] at first
      have hy := sortPushY code l finish reject hc input source tail rev count rx y false
      have hb' : (mark x).length + (recordStream ys).length + (ry ++ rev).length ≤ budget := by
        simp only [ry, List.length_append, List.length_reverse, ← show tail = recordStream ys from rfl]
        omega
      have next :=  ih (ry ++ rev) none hb'
      have hstep := first.append hy
      have elapsed : 3 * (mark y).length + 2 + 20 * ((mark x).length + (mark y).length + 1) +
          (2 * (mark y).length + 2) ≤ 100 * (budget + 1) := by omega
      have full := (hstep.mono elapsed).append next
      rw [Nat.add_comm (ys.length.succ * _)]
      simp only [ry, insertKeyWord, keyWordDelta, h, recordStream, List.flatMap_cons,
        List.reverse_append, List.reverse_reverse, List.append_assoc] at full ⊢
      exact full

private theorem sortTraversal (budget : Nat) (input : Word) (xs sorted : List Word) (r : Option Bool)
    (hb : (recordStream xs).length + (recordStream sorted).length ≤ budget) :
    Runs code (sortConfig (l .outer) r (sorterStock input (recordStream xs) (recordStream sorted)
      [] (List.replicate sorted.length true) [] []))
      (sortConfig finish none (retainWork input [] (recordStream (sortKeyWords xs sorted)).reverse
        (List.replicate (sortKeyWords xs sorted).length true)))
      (xs.length * ((budget + 2) * (100 * (budget + 1))) + (budget + 2)) := by
  induction xs generalizing sorted r with
  | nil =>
    let count := List.replicate sorted.length true
    let stk := sorterStock input [] (recordStream sorted) [] count [] []
    have h : Runs code (sortConfig (l .outer) r stk) (sortConfig (l .outerFinish) none stk) 1 := by
      apply Runs.one
      simp [sortConfig, compile, hc, sortCode, stk, sorterStock]
    have h' := transfer_runs code (l .outerFinish) finish RetainStack.search RetainStack.accumulator
      (by decide) (hc _) stk none
    have he : update (update stk RetainStack.search []) RetainStack.accumulator
        ((stk RetainStack.search).reverse ++ stk RetainStack.accumulator) =
        retainWork input [] (recordStream sorted).reverse count := by
      simp only [stk, sorterStock, List.append_nil]
      funext p
      cases p <;> rfl
    rw [he] at h'
    have hf := h.append (h'.bounded le_rfl)
    change 0 + (recordStream sorted).length ≤ budget at hb
    exact hf.mono (by change 1 + ((recordStream sorted).length + 1) ≤ 0 * _ + _; omega)
  | cons x xs ih =>
    rw [recordStream_cons_length] at hb
    change (mark x).length + (recordStream xs).length + (recordStream sorted).length ≤ budget at hb
    have h₁ := outerScan code l finish reject hc input [] (List.replicate sorted.length true)
      (recordStream sorted) x xs r
    have h₂ := sortInsertion code l finish reject hc budget input (recordStream xs) [] x sorted
      sorted.length none (by simp only [List.length_nil, Nat.add_zero]; omega)
    simp only [List.reverse_nil, List.nil_append, ← insertKeyWord_length] at h₂
    have hfirst := h₁.append h₂
    have hnew := insertKeyWord_streamLength x sorted
    change (recordStream (insertKeyWord x sorted)).length ≤
      (mark x).length + (recordStream sorted).length at hnew
    have h₃ := ih (insertKeyWord x sorted) none (by omega)
    have hnum : sorted.length ≤ budget :=
      (recordStream_length_ge sorted).trans (by omega)
    have hmul := Nat.mul_le_mul_right (100 * (budget + 1)) (show sorted.length + 1 ≤ budget + 1 by omega)
    have hbound : 3 * (mark x).length + 2 + (sorted.length + 1) * (100 * (budget + 1)) ≤
        (budget + 2) * (100 * (budget + 1)) := by
      rw [Nat.succ_mul (budget + 1)]
      omega
    have full := (hfirst.mono hbound).append h₃
    have elapsed : (x :: xs).length * ((budget + 2) * (100 * (budget + 1))) + (budget + 2) =
        (budget + 2) * (100 * (budget + 1)) +
          (xs.length * ((budget + 2) * (100 * (budget + 1))) + (budget + 2)) := by
      rw [List.length_cons, Nat.succ_mul]
      omega
    rw [elapsed]
    exact full

end

/-- The marked sorter runs on every bit word, rejecting malformed list
encodings and emitting the canonically sorted, deduplicated list on success. -/
theorem sortKeyWordTime : FrameWordScansSpec.RetainingTime sortKeyWordReply := by
  change FrameWordScansSpec.RetainingTime (fun input => reply ((readWhole input).map (writeCounted ∘ fun xs => sortKeyWords xs)))
  simp only [← Option.map_map]
  apply countedWorkTime .outer sortCode (fun xs => sortKeyWords xs) (C 100 * (X + 2)^3 + (X + 2))
  intro input xs
  let n := (recordStream xs).length
  let code := retainingCode CountedWorkLabel.validate (countedWorkCode .outer sortCode)
  have h := sortTraversal code (fun q => RetainLabel.body (CountedWorkLabel.work q)) RetainLabel.finish RetainLabel.rejectSource
    (fun _ => rfl) n input xs [] (some false) (by simp [n, recordStream])
  have hn : xs.length ≤ n := recordStream_length_ge xs
  have htime : xs.length * ((n + 2) * (100 * (n + 1))) + (n + 2) ≤
      100 * (n + 2) ^ 3 + (n + 2) := by
    rw [← show (n + 2) * ((n + 2) * (100 * (n + 2))) = 100 * (n + 2)^3 by
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl]
    exact Nat.add_le_add_right (Nat.mul_le_mul (hn.trans (by omega))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)))) _
  have he : sorterStock input (recordStream xs) (recordStream []) []
      (List.replicate ([] : List Word).length true) [] [] =
      retainWork input (recordStream xs) [] [] := by
    funext p
    cases p <;> rfl
  rw [he] at h
  simpa only [code, n, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat] using h.mono htime


open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

private theorem readStream_records (xs : List Word) (fuel : Nat) (h : xs.length ≤ fuel) :
    readStream fuel (recordStream xs) = some xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    cases fuel with
    | zero => simp at h
    | succ n =>
      have hn : xs.length ≤ n := by simpa using h
      let input := recordStream (x :: xs)
      obtain ⟨bit, tail, hb⟩ := List.exists_cons_of_ne_nil (recordStream_cons_ne_nil x xs)
      have hp : TimeModelSpec.unpairWords input = some (x, recordStream xs) :=
        (codec.2.2 _ _ _).2 (cons_recordStream x xs)
      change input = bit :: tail at hb
      change readStream (n + 1) input = some (x :: xs)
      rw [hb] at hp ⊢
      simp [readStream, hp, ih n hn]

/-- Sort the records emitted by a checked sequential table scan. -/
def sortKeyStreamReply (input : Word) : Word :=
  ((readStream input.length input).map (sortKeyWordReply ∘ writeCounted)).getD []

theorem sortKeyStreamTime : polyTime id id sortKeyStreamReply := by
  open FrameEncoding in
  have h : polyTime id reply (fun w : Word => (readStream w.length w).map writeCounted) :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.forget FrameWordScans.emitTime)
  open FrameEncoding in
  have h' : polyTime reply id (fun p : Option Word => (p.map sortKeyWordReply).getD []) := by
    refine RetainedPair.reencode (id : Option Word → Option Word) ?_ (fun _ => rfl)
      (RetainedPair.runOptional (RetainedPair.forget sortKeyWordTime))
    rintro (_ | p) <;> rfl
  open FrameEncoding in
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ (polyTime_comp h h')
  intro w
  cases hread : readStream w.length w <;> simp [sortKeyStreamReply, hread, Function.comp_apply]

theorem sortKeyStreamReply_written (xs : List Word) :
    sortKeyStreamReply (recordStream xs) = true :: writeCounted (sortKeyWords xs) := by
  unfold sortKeyStreamReply
  rw [readStream_records _ _ (recordStream_length_ge xs)]
  exact sortKeyWordReply_written xs

end SortWords

section Payloads

open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (readSeparatePair writeCounted)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private stream_roundTrip from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

theorem emit_recordStream (xs : List Word) :
    FrameWordScansSpec.emit (recordStream xs) = true :: writeCounted xs := by
  unfold FrameWordScansSpec.emit
  rw [stream_roundTrip xs _ (recordStream_length_ge xs)]
  rfl

private def payloadOf (record : Word) : Word :=
  ((readSeparatePair record).map Prod.snd).getD []

/-- Each sorted record still contains its original table word in the right field. -/
def readPayload (_store input : Word) : Option (Word × Word) :=
  (unpairWords input).map fun (record, tail) => (payloadOf record, tail)

theorem readPayloadTime
    (hpair : polyTime id optionalPair readSeparatePair) :
    polyTime separatePair optionalPair (fun p : Word × Word => readPayload p.1 p.2) := by
  have hproj : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
  have hp : polyTime id id payloadOf := polyTime_comp hpair hproj
  have hread := polyTime_comp RetainedPair.secondTime TopicsUA.CSP.unpairWords_polyTime
  have hmap : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (payloadOf p.1, p.2)) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime (RetainedPair.mapLeftEncoded hp))
  exact polyTime_comp hread hmap

private theorem payloadOf_length_le (record : Word) : (payloadOf record).length ≤ record.length := by
  unfold payloadOf
  cases h : readSeparatePair record with
  | none => simp
  | some p =>
    rcases p with ⟨key, data⟩
    rw [(FrameWordScans.separatePairCodec _ _ _).mp h, separatePair_length]
    simp

private theorem payload_bound (_store input report tail : Word)
    (hr : readPayload _store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 * (_store.length + input.length + 1) := by
  unfold readPayload at hr
  obtain ⟨⟨bits, rest⟩, hs, ht⟩ := Option.map_eq_some_iff.mp hr
  change (payloadOf bits, rest) = (report, tail) at ht
  injection ht with hd hl
  subst report
  subst tail
  have hb := congrArg List.length ((FrameWordScans.codec.2.2 _ _ _).mp hs)
  simp only [TimeModelSpec.pairWords, List.length_append, List.length_replicate, List.length_singleton] at hb
  have hp := payloadOf_length_le bits
  exact ⟨by omega, by omega⟩

theorem collectPayloadsTime (hpair : polyTime id optionalPair readSeparatePair) :
    polyTime optionalPair optionalPair (TableScan.collect readPayload) :=
  TableScan.collectTypedTime readPayload 1 payload_bound
    (TableScan.stepStateTime readPayload (readPayloadTime hpair))

theorem collectPayloads_written (store : Word) (xs : List (Word × Word)) :
    TableScan.collect readPayload (some (store, writeCounted (xs.map separatePair))) =
      some (store, recordStream (xs.map Prod.snd)) := by
  have hr (tail : Word) :
      readList (readPayload store) xs.length (recordStream (xs.map separatePair) ++ tail) =
        some (xs.map Prod.snd, tail) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨key, payload⟩ := x
      let rest := recordStream (xs.map separatePair) ++ tail
      let bits := separatePair (key, payload)
      have hp : unpairWords (recordStream (bits :: xs.map separatePair) ++ tail) =
          some (bits, rest) := by
        apply (FrameWordScans.codec.2.2 _ _ _).mpr
        simp [recordStream, TimeModelSpec.pairWords, List.append_assoc, rest]
      have hpair : payloadOf bits = payload := by
        have e := (FrameWordScans.separatePairCodec bits key payload).mpr rfl
        simp [payloadOf, e]
      have hhead : readPayload store (recordStream (bits :: xs.map separatePair) ++ tail) =
          some (payload, rest) := by
        unfold readPayload
        rw [hp]
        simp [hpair]
      change ((readPayload store (recordStream (bits :: xs.map separatePair) ++ tail)).bind
        fun head => (readList (readPayload store) xs.length head.2).bind
          fun next => some (head.1 :: next.1, next.2)) = _
      rw [hhead]
      have ht : readList (readPayload store) xs.length rest = some (xs.map Prod.snd, tail) := ih
      simp [ht]
  unfold TableScan.collect writeCounted
  change (do
    let (n, unread) ← readUnary (unary (xs.map separatePair).length ++ recordStream (xs.map separatePair))
    let (reports, []) ← readList (readPayload store) n unread | none
    some (store, recordStream reports)) = _
  have hu : readUnary (unary (xs.map separatePair).length ++ recordStream (xs.map separatePair)) =
      some ((xs.map separatePair).length, recordStream (xs.map separatePair)) := readUnary_exact.mpr rfl
  have hs := hr []
  rw [List.append_nil] at hs
  rw [hu]
  simp [hs]

end Payloads


section ReplacementOrder

open FiniteDecisionSpec ExplicitCSPTablesSpec Affine.LearningSpec

variable {A : Type*} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem sortKeyWords_sortable (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (xs : List TableRecord) (hxs : ∀ T ∈ xs, rowsFit (A := A) k T) :
    sortKeyWords (xs.map (sortableTable number k)) =
      ((orderRecordsCount (affineRecordKey number) xs).1).map (sortableTable number k) := by
  rw [← orderedSortable_eq number k xs hxs]
  apply List.SortedLT.eq_of_mem_iff
  · exact (sortKeyWords_sorted _ [] (by simp)).sortedLT
  · exact (orderRecordsCount_sorted id Function.injective_id _).sortedLT
  intro key
  rw [mem_sortKeyWords, mem_orderRecordsCount id Function.injective_id]
  simp

theorem replacement_rowsFit (number : A ≃ Fin (Fintype.card A)) {k : Nat}
    (S : Frame.{_,0} w) (j : Fin S.tables.length) (hS : arityBounded k S)
    (children : List TableRecord)
    (hchildren : ∀ R, R ∈ children ↔
      ∃ P ∈ weakenings S.operations S.tables[j], affineTableRecord number S P = R) :
    ∀ T ∈ (recordOf number S).tables.eraseIdx j.val ++ children, rowsFit (A := A) k T := by
  intro T ht
  rcases List.mem_append.mp ht with hout | hchild
  · have hm := List.mem_of_mem_eraseIdx hout
    change T ∈ S.tables.map (affineTableRecord number S) at hm
    obtain ⟨P, hp, rfl⟩ := List.mem_map.mp hm
    exact affineTableRecord_rows_bound number S P (hS P hp)
  · obtain ⟨P, hp, rfl⟩ := (hchildren T).mp hchild
    obtain ⟨_, _, hsub, _, _⟩ :=
      (ExplicitCSPTables.weakening_cylinder S.operations S.tables[j] P).mp hp
    exact affineTableRecord_rows_bound number S P <|
      (Finset.card_le_card hsub).trans (hS _ (List.getElem_mem j.isLt))

theorem replacement_sortKeyWords (number : A ≃ Fin (Fintype.card A)) {k : Nat}
    (S : Frame.{_,0} w) (j : Fin S.tables.length) (hS : arityBounded k S)
    (children : List TableRecord)
    (hchildren : ∀ R, R ∈ children ↔
      ∃ P ∈ weakenings S.operations S.tables[j], affineTableRecord number S P = R) :
    sortKeyWords (((recordOf number S).tables.eraseIdx j.val ++ children).map
      (sortableTable number k)) =
      (recordOf number {S with tables :=
        (replaceExplicit S.operations (occurrenceOrder (U := S.domains)) S.tables j) }).tables.map
        (sortableTable number k) := by
  rw [sortKeyWords_sortable number k _
    (replacement_rowsFit number S j hS children hchildren)]
  exact congrArg (List.map (sortableTable number k))
    (replaceRecordsCount_recordOf number S j children hchildren)

end ReplacementOrder

section ReplacementStage

open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (writeCounted)
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

variable {A : Type*} [Fintype A] [LinearOrder A] {m : Nat}

private def collected (reader : Word → Word → Option (Word × Word)) (input : Word) : Word :=
  ((TableScan.collect reader (some ([], input))).map Prod.snd).getD []

private theorem collectedTime {reader : Word → Word → Option (Word × Word)}
    (h : polyTime optionalPair optionalPair (TableScan.collect reader)) :
    polyTime id id (collected reader) := by
  have hstart : polyTime (id : Word → Word) optionalPair (fun input => some ([], input)) :=
    RetainedPair.reencode (id : Word → Word) (ea := id) (eb := id)
      (f := fun input => [true, false] ++ input)
      (fun _ => rfl) (fun _ => rfl) (prependTime [true, false])
  have hfinish : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
  exact polyTime_comp (polyTime_comp hstart h) hfinish

private def rawTableStream (input : Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (QueryDispatch.strip (FrameWordScansSpec.emit input)))

private theorem rawTableStreamTime : polyTime id id rawTableStream := by
  have h1 : polyTime id id (QueryDispatch.strip ∘ FrameWordScansSpec.emit) :=
    polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime
  have h2 : polyTime id id
      (CountedRecords.flatten ∘ QueryDispatch.strip ∘ FrameWordScansSpec.emit) :=
    polyTime_comp h1 CountedRecords.flattenTime
  exact polyTime_comp h2 QueryDispatch.stripTime

private theorem rawTableStream_written (xs : List TableRecord) :
    rawTableStream (recordStream (xs.map writeTable)) = writeList writeTable xs := by
  rw [rawTableStream, emit_recordStream]
  change QueryDispatch.strip (CountedRecords.flatten (writeCounted (xs.map writeTable))) = _
  rw [CountedRecords.flatten_writeCounted]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, writeList, List.flatMap_def]

/-- Read, decorate and sort both lists with a single ordered accumulator.
The original payload is copied back after the key comparisons. -/
def sortedReplacementBody (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (p : Word × Word) : Word :=
  let retained := collected (readSortable number k) p.1
  let children := collected (readSortable number k) p.2
  let sorted := sortKeyStreamReply (retained ++ children)
  rawTableStream (collected readPayload (QueryDispatch.strip sorted))

theorem sortedReplacementBodyTime (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    polyTime separatePair id (sortedReplacementBody number k) :=
  polyTime_comp
    (polyTime_comp
      (polyTime_comp
        (polyTime_comp
          (polyTime_comp (RetainedPair.mapPair (collectedTime (collectSortableTime number k))
            (collectedTime (collectSortableTime number k))) RetainedPair.concatTime)
          sortKeyStreamTime)
        QueryDispatch.stripTime)
      (collectedTime (collectPayloadsTime Input.readSeparatePairTime)))
    rawTableStreamTime

private theorem recordStream_append (left right : List Word) :
    recordStream (left ++ right) = recordStream left ++ recordStream right := by
  simp [recordStream]

theorem sortedReplacementBody_written (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (left right result : List TableRecord)
    (hsort : sortKeyWords ((left ++ right).map (sortableTable number k)) =
      result.map (sortableTable number k)) :
    sortedReplacementBody number k (writeList writeTable left, writeList writeTable right) =
      writeList writeTable result := by
  unfold sortedReplacementBody collected
  rw [collectSortable_written, collectSortable_written]
  simp only [Option.map_some, Option.getD_some]
  rw [← recordStream_append, ← List.map_append, sortKeyStreamReply_written, hsort]
  change rawTableStream (((TableScan.collect readPayload
    (some ([], writeCounted (result.map (sortableTable number k))))).map Prod.snd).getD []) = _
  let packets := result.map fun T =>
    (separatePair (T.scope.flatMap unary,
      rowKeyLookup number (FrameLocalTablesSpec.rawBound (Fintype.card A) k)
        (writeList (writeList unary) T.rows)), writeTable T)
  have hp : result.map (sortableTable number k) = packets.map separatePair := by
    simp [packets, sortableTable, List.map_map, Function.comp_def]
  have hr : packets.map Prod.snd = result.map writeTable := by
    simp [packets, List.map_map, Function.comp_def]
  rw [hp, collectPayloads_written, hr]
  exact rawTableStream_written result

/-- Domain summary, raw selected occurrence, and raw retained table list. -/
def stageEncoding (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

noncomputable def replacementStage (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (p : Word × Word × Word) : Word :=
  let children := weakeningChildrenBody number w k (DomainHeader.dropCounts p.1, p.2.1)
  DomainHeader.rawDomains p.1 ++ sortedReplacementBody number k (p.2.2, children)

theorem replacementStageTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    polyTime stageEncoding id (replacementStage number w k) := by
  have hsummary : polyTime stageEncoding id (fun p : Word × Word × Word => p.1) :=
    ScopeMask.pairFirst (id : Word → Word) separatePair
  have htables : polyTime stageEncoding separatePair (fun p : Word × Word × Word => p.2) :=
    ScopeMask.pairSecond (id : Word → Word) separatePair
  have hselected := polyTime_comp htables (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hretained := polyTime_comp htables RetainedPair.secondTime
  have hchildren := polyTime_comp
    (RetainedPair.fanout (polyTime_comp hsummary DomainHeader.dropCountsTime) hselected)
    (weakeningChildrenBodyTime number w k)
  have hbody := polyTime_comp (RetainedPair.fanout hretained hchildren) (sortedReplacementBodyTime number k)
  exact polyTime_comp (RetainedPair.fanout (polyTime_comp hsummary DomainHeader.rawDomainsTime) hbody)
    RetainedPair.concatTime

end ReplacementStage

section ReplacementRoutine

open FrameEncoding
open FrameWordScans (polyTime_comp)
open FrameWordScansSpec (readSeparatePair writeCounted)
open FiniteDecisionSpec (Frame arityBounded occurrenceOrder)

universe finalU

variable {A : Type finalU} [Fintype A] [LinearOrder A] {m : Nat}

theorem replacementStage_recordOf (number : A ≃ Fin (Fintype.card A))
    {w : (Fin m → A) → A} {k : Nat} (S : Frame.{finalU,0} w)
    (j : Fin S.tables.length) (hS : arityBounded k S) :
    replacementStage number w k
      (DomainHeader.encode (recordOf number S).domains,
        writeTable (affineTableRecord number S S.tables[j]),
        writeList writeTable ((recordOf number S).tables.eraseIdx j.val)) =
      AffineWeakeningWordsSpec.successWord number S j := by
  obtain ⟨children, hc, hm⟩ := weakeningChildrenWord_recordOf number S S.tables[j]
    (hS _ (List.getElem_mem j.isLt))
  have hraw :
      weakeningChildrenFromTable number w k
        (DomainHeader.dropCounts (DomainHeader.encode (recordOf number S).domains),
          writeTable (affineTableRecord number S S.tables[j])) =
            true :: writeCounted (children.map writeTable) := by
    rw [DomainHeader.dropCounts_encode, weakeningChildrenFromTable_writeTable]
    exact hc
  unfold replacementStage
  dsimp only
  rw [DomainHeader.rawDomains_encode, weakeningChildrenBody_of_reply _ _ _ _ _ hraw,
    sortedReplacementBody_written _ _ _ _ _ (replacement_sortKeyWords number S j hS children hm)]
  rfl

/-- Total raw-word replacement routine. Failure is the empty reply, while
success contains the complete canonical frame preceded by a true bit. -/
noncomputable def replacementReply (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word) : Word :=
  (((readSeparatePair input).bind (Input.prepareReplacement number w k)).map
    (replacementStage number w k)).getD []

theorem replacementReplyTime (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) :
    polyTime id id (replacementReply number w k) := by
  have hprepare := Input.prepareReplacementTime number w k
  have h1 : polyTime optionalPair Input.optionalEraseResult
      (fun p : Option (Word × Word) => p.bind (Input.prepareReplacement number w k)) := by
    refine RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (eb := id) (fun p => by cases p <;> rfl) ?_ (RetainedPair.runOptional hprepare)
    intro p
    cases p <;> rfl
  have h2 : polyTime Input.optionalEraseResult id
      (fun p : Option (Word × Word × Word) => (p.map (replacementStage number w k)).getD []) := by
    refine RetainedPair.reencode (id : Option (Word × Word × Word) → Option (Word × Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (replacementStageTime number w k))
  exact polyTime_comp (polyTime_comp Input.readSeparatePairTime h1) h2

theorem replacementReply_recordOf (number : A ≃ Fin (Fintype.card A))
    {w : (Fin m → A) → A} {k : Nat} (S : Frame.{finalU,0} w)
    (j : Fin S.tables.length) (hS : arityBounded k S)
    (hD : ∀ x, (S.domains x).Nonempty) :
    replacementReply number w k (AffineWeakeningWordsSpec.inputWord number S j.val) =
      AffineWeakeningWordsSpec.successWord number S j := by
  have hpair :
      readSeparatePair (AffineWeakeningWordsSpec.inputWord number S j.val) =
        some (FrameEncodingSpec.frameWord number S, unary j.val) :=
    (FrameWordScans.separatePairCodec _ _ _).mpr rfl
  have hj : ((recordOf number S).tables.map writeTable)[j.val]? =
      some (writeTable (affineTableRecord number S S.tables[j])) := by
    change ((S.tables.map (affineTableRecord number S)).map writeTable)[j.val]? = _
    rw [List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_map]
    rfl
  unfold replacementReply
  rw [hpair]
  simp only [Option.bind_some]
  rw [Input.prepareReplacement_exact number w k S hS hD, hj]
  simp only [Option.map_some, Option.getD_some]
  simpa only [List.eraseIdx_map, writeList, List.length_map, List.flatMap_map, Function.comp_def,
    id_eq] using replacementStage_recordOf number S j hS

theorem replacementReply_reject (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (k : Nat) (input : Word)
    (hinvalid : ¬ AffineWeakeningWordsSpec.validInput number w k input) :
    replacementReply number w k input = FrameEncodingSpec.frameReply none := by
  unfold replacementReply
  cases hp : readSeparatePair input with
  | none => rfl
  | some p =>
    simp only [Option.bind_some]
    cases hv : Input.prepareReplacement number w k p with
    | none => rfl
    | some data =>
      exfalso
      obtain ⟨j, S, hj, hs, hi⟩ := Input.prepareReplacement_valid number w k p data hv
      exact hinvalid ⟨p.1, p.2, j, S, by simpa only [Prod.eta] using hp, hj, hs, hi⟩

/-- The encoded replacement agrees with the learning reference; the bound
covers parsing, all table edits, and every intermediate machine stack. -/
theorem replacementTime : AffineWeakeningWordsSpec.ReplacementTime.{finalU} := by
  intro A _ _ m w k number
  refine ⟨replacementReply number w k, ⟨?_, replacementReply_reject number w k⟩,
    machineBounds_of_polyTime (replacementReplyTime number w k)⟩
  intro S j hS hD
  exact replacementReply_recordOf number S j hS hD

end ReplacementRoutine

end TopicsUA.CSP.Runtime.AffineWeakeningWords
