import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ClassPinPreparationWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinScopeReachWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinRepinTableWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinLabelSweepWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.IrreducibilityQueries
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.ClassPinPreparationWords

open ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncodingSpec (FrameRecord TableRecord readCounted readRecord recordOf writeList writeRecord)
open TimeModelSpec (Word unary readUnary pairWords unpairWords)

universe u

section Codec

open private readUnary_encode readUnary_exact readIndex_exact readList_exact readTuple_exact
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readSlots_exact {d : Nat} {slots : LabelSlots d} {input tail : Word} :
    readSlots d input = some (slots, tail) ↔ input = writeSlots slots ++ tail := by
  have h := readTuple_exact (read := TimeModelSpec.readIndex (d + 1))
    (write := fun i => unary i.val) (fun {_ _ _} => readIndex_exact) slots input tail
  simpa [readSlots, writeSlots, List.flatMap, List.map_ofFn, Function.comp_def] using h

@[simp] theorem readPin_writePin {d : Nat} (p : PinIndex d) (tail : Word) :
    readPin d (writePin p ++ tail) = some (p, tail) := by
  rcases p with ⟨⟨source, slots⟩, tested, value⟩
  have h : readSlots d (writeSlots slots ++ (unary tested ++ (unary value ++ tail))) =
      some (slots, unary tested ++ (unary value ++ tail)) :=
    readSlots_exact.mpr rfl
  simp [writePin, List.append_assoc, readPin, readUnary_encode, h]

private theorem readLabel_exact {d : Nat} {label : Option (LabelSlots d)} {input tail : Word} :
    readLabel d input = some (label, tail) ↔ input = writeLabel label ++ tail := by
  cases input with
  | nil => cases label <;> simp [readLabel, writeLabel]
  | cons b input =>
    cases b <;> cases label <;>
      simp [readLabel, writeLabel, Option.map_eq_some_iff, readSlots_exact]

@[simp] theorem readCounted_writeList {X : Type} {read : Word → Option (X × Word)}
    {write : X → Word}
    (inverse : ∀ {input x tail}, read input = some (x, tail) ↔ input = write x ++ tail)
    (xs : List X) (tail : Word) :
    readCounted read (writeList write xs ++ tail) = some (xs, tail) := by
  simp only [readCounted, writeList, List.append_assoc, readUnary_encode]
  exact (readList_exact inverse xs _ _).mpr rfl

@[simp] theorem readPrepared_writePrepared (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {d : Nat} (r : PreparedRecord d) : readPrepared d (writePrepared r) = some r := by
  simp [readPrepared, writePrepared, writePositionList, List.append_assoc, readLabel_exact,
    readUnary_exact, roundTrip.1]

open private readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readPin_exact {d : Nat} {input tail : Word} {p : PinIndex d}
    (h : readPin d input = some (p, tail)) : input = writePin p ++ tail := by
  cases h₁ : readUnary input with
  | none => simp [readPin, h₁] at h
  | some first =>
    rcases first with ⟨x, w₁⟩
    cases h₂ : readSlots d w₁ with
    | none => simp [readPin, h₁, h₂] at h
    | some second =>
      rcases second with ⟨label, w₂⟩
      cases h₃ : readUnary w₂ with
      | none => simp [readPin, h₁, h₂, h₃] at h
      | some third =>
        rcases third with ⟨y, w₃⟩
        cases h₄ : readUnary w₃ with
        | none => simp [readPin, h₁, h₂, h₃, h₄] at h
        | some fourth =>
          rcases fourth with ⟨a, w₄⟩
          simp [readPin, h₁, h₂, h₃, h₄] at h
          rcases h with ⟨rfl, rfl⟩
          rw [readUnary_exact.mp h₁, readSlots_exact.mp h₂, readUnary_exact.mp h₃, readUnary_exact.mp h₄]
          simp [writePin, List.append_assoc]

private theorem readCounted_exact {X : Type} {input tail : Word} {read : Word → Option (X × Word)}
    {write : X → Word}
    (inverse : ∀ {input x tail}, read input = some (x, tail) ↔ input = write x ++ tail)
    {xs : List X} (h : readCounted read input = some (xs, tail)) : input = writeList write xs ++ tail := by
  cases h₁ : readUnary input with
  | none => simp [readCounted, h₁] at h
  | some val =>
    rcases val with ⟨count, rest⟩
    have h₂ : TimeModelSpec.readList read count rest = some (xs, tail) := by
      simpa [readCounted, h₁] using h
    have hlen := readList_length read h₂
    subst count
    rw [readUnary_exact.mp h₁, (readList_exact inverse xs _ _).mp h₂]
    simp [writeList, List.append_assoc]

theorem readPrepared_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {d : Nat} {input : Word} {saved : PreparedRecord d}
    (h : readPrepared d input = some saved) : input = writePrepared saved := by
  cases h₁ : readPin d input with
  | none => simp [readPrepared, h₁] at h
  | some first =>
    rcases first with ⟨p, w₁⟩
    cases h₂ : readCounted (readLabel d) w₁ with
    | none => simp [readPrepared, h₁, h₂] at h
    | some second =>
      rcases second with ⟨labels, w₂⟩
      cases h₃ : readCounted readUnary w₂ with
      | none => simp [readPrepared, h₁, h₂, h₃] at h
      | some third =>
        rcases third with ⟨retained, w₃⟩
        cases h₄ : readRecord w₃ with
        | none => simp [readPrepared, h₁, h₂, h₃, h₄] at h
        | some R =>
          simp [readPrepared, h₁, h₂, h₃, h₄] at h
          subst saved
          rw [readPin_exact h₁, readCounted_exact (fun {_ _ _} => readLabel_exact (d := d)) h₂,
            readCounted_exact (fun {_ _ _} => readUnary_exact) h₃, ← roundTrip.2 _ _ h₄]
          simp [writePrepared, writePositionList, List.append_assoc]

end Codec

section Key

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)

omit [Fintype A] [LinearOrder A] in
private theorem varIndex_injective : Function.Injective S.vars.idxOf := by
  intro x y h
  exact (List.idxOf_inj (show x ∈ S.vars by simp [Frame.vars])).mp h

omit [LinearOrder A] in
private theorem valueIndex_injective : Function.Injective (fun a : A => (number a).val) :=
  fun _ _ eq => number.injective (Fin.ext eq)

private theorem keyTable_injective {U : Finset S.Variable} :
    Function.Injective (keyTable number S (U := U)) := by
  intro P Q equal
  rw [keyTable, keyTable, TableRecord.mk.injEq] at equal
  apply tableKey_injective
  apply congrArg toLex
  apply Prod.ext
  · exact (List.map_injective_iff.mpr ((varIndex_injective S).comp Subtype.val_injective)) equal.1
  · exact (List.map_injective_iff.mpr (List.map_injective_iff.mpr
      (valueIndex_injective number))) equal.2

theorem queryRecord_injective : Function.Injective (queryRecord number S) := by
  rintro ⟨U, P, caps⟩ ⟨V, Q, cuts⟩ equal
  have hU : U = V := by
    have h := congrArg FrameRecord.domains equal
    simp only [queryRecord, List.cons.injEq] at h
    have sorted := (List.map_injective_iff.mpr (varIndex_injective S)) h.1
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset sorted
  subst V
  have htable := congrArg FrameRecord.tables equal
  change P.map (keyTable number S) = Q.map (keyTable number S) at htable
  have hP := (List.map_injective_iff.mpr (keyTable_injective number S)) htable
  subst Q
  have hm := congrArg FrameRecord.domains equal
  simp only [queryRecord, List.cons.injEq, true_and] at hm
  have hcaps : caps = cuts := by
    funext x
    have h := List.map_inj_left.mp hm x ((Finset.mem_sort _).mpr (Finset.mem_univ _))
    have sorting := (List.map_injective_iff.mpr
      ((valueIndex_injective number).comp Subtype.val_injective)) h
    simpa only [Finset.sort_toFinset] using congrArg List.toFinset sorting
  subst cuts
  rfl

theorem query_key_eq (roundTrip : FrameEncodingSpec.RecordRoundTrip) (q r : Query S.D) :
    (writeRecord (queryRecord number S q) == writeRecord (queryRecord number S r)) =
      FiniteDecisionSpec.Query.same S q r := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  have unique : Function.Injective (fun p => writeRecord (queryRecord number S p)) := by
    intro p p' equal
    have eq := congrArg readRecord equal
    simp only [roundTrip.1, Option.some.injEq] at eq
    exact queryRecord_injective number S eq
  rw [unique.eq_iff]
  rcases q with ⟨U, tables, caps⟩
  rcases r with ⟨V, tables', caps'⟩
  unfold FiniteDecisionSpec.Query.same
  split
  · rename_i eq
    change U = V at eq
    subst V
    simp
  · rename_i ne
    change U ≠ V at ne
    simp [ne]

end Key

section OrderedPins

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

/-- Decode a domain by scanning the fixed carrier against its stored tokens. -/
def tokenDomain (number : A ≃ Fin (Fintype.card A)) (tokens : List Nat) : Finset A :=
  Finset.univ.filter (fun a => (number a).val ∈ tokens)

private theorem tokenDomain_values {w : (Fin m → A) → A} (S : Frame.{u,0} w)
    (number : A ≃ Fin (Fintype.card A)) (x : S.Variable) :
    tokenDomain number ((S.values x).map (fun a => (number a.val).val)) = S.domains x := by
  ext a
  simp only [tokenDomain, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
  refine ⟨?_, fun ha => ⟨⟨a, ha⟩, Finset.mem_sort _ |>.mpr (Finset.mem_univ _), rfl⟩⟩
  rintro ⟨b, _, h⟩
  rw [← valueIndex_injective number h]
  exact b.property

/-- This lookup is over subsets of the fixed carrier. The entries use the
carrier's order even when its encoding numbers use a different order. -/
def seedLookup (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (U : Finset A) : List (LabelSlots (Fintype.card A)) :=
  if h : Frame.operationClosed (w := w) U then
    let values := (Finset.univ : Finset ↥U).sort (· ≤ ·)
    (orderedBy (fun g : Label (Fintype.card A) ↥U => values.map g)
      (by
        intro g f equal
        funext a
        exact List.map_inj_left.mp equal a ((Finset.mem_sort _).mpr (Finset.mem_univ a)))
      (maximalSeeds (Affine.LiftingQueriesSpec.domainOp w U h.subuniverse))).map fun g token =>
        if ha : number.symm token ∈ U then g ⟨number.symm token, ha⟩ else 0
  else []

private theorem encodeSeedLookup {w : (Fin m → A) → A} (S : Frame.{u,0} w)
    (number : A ≃ Fin (Fintype.card A)) (x : S.Variable) :
    seedLookup number w (S.domains x) =
      (orderedBy (fun g : Label (Fintype.card A) (S.D x) => (S.values x).map g)
        (by
          intro g f equal
          funext a
          exact List.map_inj_left.mp equal a ((Finset.mem_sort _).mpr (Finset.mem_univ a)))
        (maximalSeeds (S.operations x))).map (labelSlots number) := by
  have h : Frame.operationClosed (w := w) (S.domains x) := by
    intro a
    exact S.closed x () (fun i => (a i).val) (fun i => (a i).property)
  simp only [seedLookup, dite_eq_left h]
  rfl

/-- Loop over the stored domains, their finite seed tables, and all tested
positions and value tokens, in that order. -/
def recordPins (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (R : FrameRecord) :
    List (PinIndex (Fintype.card A)) :=
  R.domains.zipIdx.flatMap fun (tokens, src) =>
    (seedLookup number w (tokenDomain number tokens)).flatMap fun seed =>
      R.domains.zipIdx.flatMap fun (values, dst) => values.map fun a =>
        ⟨(src, seed), dst, a⟩

private theorem domainOrdinals {w : (Fin m → A) → A} (S : Frame.{u,0} w)
    (number : A ≃ Fin (Fintype.card A)) :
    (recordOf number S).domains.zipIdx =
      S.vars.map fun x => ((S.values x).map (fun a => (number a.val).val), S.vars.idxOf x) := by
  apply List.ext_getElem
  · simp [recordOf]
  · intro i h₁ h₂
    simp only [recordOf, List.getElem_zipIdx, List.getElem_map, Nat.zero_add]
    have nodup : S.vars.Nodup := Finset.sort_nodup _ _
    rw [nodup.idxOf_getElem]

theorem recordPins_eq {w : (Fin m → A) → A} (S : Frame.{u,0} w)
    (number : A ≃ Fin (Fintype.card A)) :
    recordPins number w (recordOf number S) = pinIndices number S := by
  unfold recordPins pinIndices orderedPins orderedSeeds
  simp only [domainOrdinals, List.flatMap_map, List.map_flatMap, List.flatMap_assoc,
    Function.comp_def, List.map_map, tokenDomain_values, encodeSeedLookup, pinIndex]

end OrderedPins

namespace ComponentKernel

open FrameEncodingSpec FiniteDecisionSpec Affine
open private pinVars_mem pinIndex_injective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinScopeReachWords
open LinkedComponentsSpec (reachRound reachRounds)

def keepColumns {X Y : Type*} (keep : X → Bool) (scope : List X) (row : List Y) : List Y :=
  (scope.zip row).filterMap fun (x, a) => if keep x then some a else none

def valueFromToken {A : Type*} [Fintype A] (number : A ≃ Fin (Fintype.card A))
    (token : Nat) : Option A :=
  if h : token < Fintype.card A then some (number.symm ⟨token, h⟩) else none

def projectTableRecord {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (positions : List Nat) (T : TableRecord) : TableRecord :=
  let keep := positions.contains
  let scope := (T.scope.filter keep).map positions.idxOf
  let rows := T.rows.map fun r =>
    (keepColumns keep T.scope r).filterMap (valueFromToken number)
  ⟨scope, rows.toFinset.sort.map fun r => r.map (fun a => (number a).val)⟩

def projectFrameRecord {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (positions : List Nat) (R : FrameRecord) : FrameRecord :=
  ⟨positions.filterMap (fun x => R.domains[x]?), R.tables.map (projectTableRecord number positions)⟩

def recordComponent {A : Type*} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (R : FrameRecord) (x : Nat) : List Nat × FrameRecord :=
  let positions := recordComponentPositions R x
  (positions, projectFrameRecord number positions R)

section RecordProjection

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

open IrreducibilityQueriesSpec (projectTable)
open TopicsUA UniversalAlgebra

omit [Fintype A] [LinearOrder A] in
private theorem pinSubtypeSort {X : Type*} [Fintype X] [LinearOrder X] (U : Finset X) :
    ((Finset.univ : Finset U).sort.map Subtype.val) = U.sort := by
  have sorted := Finset.map_sort (Function.Embedding.subtype (· ∈ U))
    (Finset.univ : Finset U) (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  rw [show (⇑(Function.Embedding.subtype (· ∈ U))) = Subtype.val from rfl] at sorted
  rw [Finset.univ_map_subtype] at sorted
  convert sorted using 2
  ext x
  simp

private theorem pinIndexOf_map {X Y : Type*} [BEq X] [LawfulBEq X] [BEq Y] [LawfulBEq Y]
    (f : X → Y) (inj : Function.Injective f) (l : List X) (x : X) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp
    · simp [List.idxOf_cons_ne, (Ne.symm h), inj.eq_iff, ih]

omit [Fintype A] in
private theorem pinProjectedScope {S : Frame.{u,0} w} (U : Finset S.Variable)
    (T : ExplicitTable S.D) :
    (projectTable U T).scope.sort.map Subtype.val = T.scope.sort.filter (fun x => decide (x ∈ U)) := by
  have h := Finset.map_sort (Function.Embedding.subtype (· ∈ U)) (projectTable U T).scope
    (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  change (projectTable U T).scope.sort.map Subtype.val =
    T.scope.sort.filter (fun x => decide (x ∈ U))
  change (projectTable U T).scope.sort.map Subtype.val =
      ((projectTable U T).scope.map (Function.Embedding.subtype (· ∈ U))).sort at h
  rw [h]
  have he : ((projectTable U T).scope.map (Function.Embedding.subtype (· ∈ U))) =
      T.scope.filter (fun x => x ∈ U) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_subtype.mp hy, y.property⟩
    · intro hx
      obtain ⟨ht, hu⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_map.mpr ⟨⟨x, hu⟩, Finset.mem_subtype.mpr ht, rfl⟩
  rw [he]
  have hp : List.Perm ((T.scope.filter fun x => x ∈ U).sort)
      (T.scope.sort.filter (fun x => decide (x ∈ U))) := by
    apply (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ((Finset.sort_nodup _ _).filter _)).mpr
    intro x
    simp
  exact hp.eq_of_pairwise' (Finset.pairwise_sort _ _) ((Finset.pairwise_sort _ _).filter _)

private def pinProjectCoordinate {S : Frame.{u,0} w} {U : Finset S.Variable}
    {T : ExplicitTable S.D} (i : (projectTable U T).scope) : T.scope :=
  ⟨i.val.val, Finset.mem_subtype.mp i.property⟩

omit [Fintype A] in
private theorem pinProjectedCoordinates {S : Frame.{u,0} w} (U : Finset S.Variable)
    (T : ExplicitTable S.D) :
    ((Finset.univ : Finset (projectTable U T).scope).sort.map pinProjectCoordinate) =
      (Finset.univ : Finset T.scope).sort.filter (fun x => decide (x.val ∈ U)) := by
  apply (List.map_injective_iff.mpr (Subtype.val_injective : Function.Injective (Subtype.val : T.scope → _)))
  rw [List.map_map]
  change _ = ((Finset.univ : Finset T.scope).sort.filter
    ((fun x => decide (x ∈ U)) ∘ Subtype.val)).map Subtype.val
  rw [← List.filter_map]
  change ((Finset.univ : Finset (projectTable U T).scope).sort.map
      (Subtype.val ∘ Subtype.val)) =
    (((Finset.univ : Finset T.scope).sort).map Subtype.val).filter (fun x => decide (x ∈ U))
  rw [← List.map_map, pinSubtypeSort, pinSubtypeSort]
  exact pinProjectedScope U T

private theorem keepColumns_map {X Y Z W : Type*} (keep : Y → Bool) (xs : List X)
    (f : X → Y) (g : X → Z) (h : Z → W) :
    keepColumns keep (xs.map f) (xs.map (h ∘ g)) =
      (xs.filter (fun x => keep (f x))).map (h ∘ g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((f x, (h ∘ g) x) :: (xs.map f).zip (xs.map (h ∘ g))).filterMap
      (fun (a, b) => if keep a then some b else none) = _
    rw [List.filterMap_cons]
    change (match (if keep (f x) then some ((h ∘ g) x) else none) with
      | none => keepColumns keep (xs.map f) (xs.map (h ∘ g))
      | some b => b :: keepColumns keep (xs.map f) (xs.map (h ∘ g))) = _
    cases hx : keep (f x) <;> simp [hx, ih]

omit [LinearOrder A] in
private theorem decodeValue_token (number : A ≃ Fin (Fintype.card A)) (a : A) :
    valueFromToken number (number a).val = some a := by
  simp [valueFromToken, (number a).isLt]

private theorem pinProjectedRowKey (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (U : Finset S.Variable) (T : ExplicitTable S.D) (r : ScopeTuple S.D T.scope) :
    (keepColumns (U.sort.map S.vars.idxOf).contains (T.scope.sort.map S.vars.idxOf)
        ((rowKey r).map (fun a => (number a).val))).filterMap (valueFromToken number) =
      rowKey (U := fun x : U => S.domains x.val)
        (fun i : (projectTable U T).scope => r (pinProjectCoordinate i)) := by
  rw [← pinSubtypeSort T.scope, List.map_map]
  simp only [rowKey, List.map_map]
  rw [keepColumns_map]
  simp only [List.filterMap_map, Function.comp_def, decodeValue_token, List.filterMap_eq_map']
  have hKeep : (fun (x : T.scope) => (U.sort.map S.vars.idxOf).contains (S.vars.idxOf x.val)) =
      (fun x => decide (x.val ∈ U)) := by
    funext x
    simp [List.mem_map, (pinIndex_injective S).eq_iff]
  change ((Finset.univ : Finset T.scope).sort.filter
    (fun x => (U.sort.map S.vars.idxOf).contains (S.vars.idxOf x.val))).map (fun i => (r i).val) =
    (Finset.univ : Finset (projectTable U T).scope).sort.map (fun i => (r (pinProjectCoordinate i)).val)
  rw [hKeep, ← pinProjectedCoordinates U T, List.map_map]
  rfl

private def pinRecordTable (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨T.scope.sort.map S.vars.idxOf, (ofLex (tableKey T)).2.map (fun r => r.map (fun a => (number a).val))⟩

def projectSemanticFrame (S : Frame.{u,0} w) (U : Finset S.Variable) : Frame.{u,0} w :=
  S.retained (fun x : U => x.val) (S.tables.map (projectTable U))

private theorem projectTableRecord_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (U : Finset S.Variable) (T : ExplicitTable S.D) :
    projectTableRecord number (U.sort.map S.vars.idxOf) (pinRecordTable number T) =
      pinRecordTable number (S := projectSemanticFrame S U) (projectTable U T) := by
  let P := projectSemanticFrame S U
  have hKeep : (fun (x : S.Variable) => (U.sort.map S.vars.idxOf).contains (S.vars.idxOf x)) =
      (fun x => decide (x ∈ U)) := by
    funext x
    simp [List.mem_map, (pinIndex_injective S).eq_iff]
  apply congrArg₂ TableRecord.mk
  · change ((T.scope.sort.map S.vars.idxOf).filter (U.sort.map S.vars.idxOf).contains).map
        (U.sort.map S.vars.idxOf).idxOf =
      (projectTable U T).scope.sort.map (Finset.univ : Finset U).sort.idxOf
    rw [List.filter_map]
    change ((T.scope.sort.filter (fun x => (U.sort.map S.vars.idxOf).contains (S.vars.idxOf x))).map
        S.vars.idxOf).map (U.sort.map S.vars.idxOf).idxOf = _
    rw [hKeep, ← pinProjectedScope, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i _
    change (U.sort.map S.vars.idxOf).idxOf (S.vars.idxOf i.val) =
      ((Finset.univ : Finset U).sort).idxOf i
    rw [← pinSubtypeSort U, List.map_map]
    exact pinIndexOf_map (S.vars.idxOf ∘ Subtype.val)
      ((pinIndex_injective S).comp Subtype.val_injective) _ i
  · have hrows :
      (((T.rows.image (rowKey (U := S.domains))).sort.map fun (x : List A) =>
        (keepColumns (U.sort.map S.vars.idxOf).contains (T.scope.sort.map S.vars.idxOf)
          (x.map (fun a => (number a).val))).filterMap (valueFromToken number))).toFinset =
      (projectTable U T).rows.image (rowKey (U := fun x : U => S.domains x.val)) := by
      ext key
      rw [Finset.mem_image]
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_image]
      have memProjected (r : ScopeTuple (fun x : U => S.D x.val) (projectTable U T).scope) :
          r ∈ (projectTable U T).rows ↔
            ∃ a ∈ T.rows, (fun i => a (pinProjectCoordinate i)) = r := by
        exact Finset.mem_image
      constructor
      · rintro ⟨_, ⟨r, hR, rfl⟩, hk⟩
        exact ⟨_, (memProjected _).mpr ⟨r, hR, rfl⟩,
          (pinProjectedRowKey number S U T r).symm.trans hk⟩
      · rintro ⟨r, hr, hk⟩
        obtain ⟨a, ha, rfl⟩ := (memProjected r).mp hr
        exact ⟨_, ⟨a, ha, rfl⟩, (pinProjectedRowKey number S U T a).trans hk⟩
    simp only [pinRecordTable, tableKey, ofLex_toLex, List.map_map, Function.comp_def]
    erw [hrows]
    rfl

theorem projectFrameRecord_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (U : Finset S.Variable) :
    projectFrameRecord number (U.sort.map S.vars.idxOf) (recordOf number S) =
      recordOf number (projectSemanticFrame S U) := by
  apply congrArg₂ FrameRecord.mk
  · simp only [recordOf, List.filterMap_map, ← pinSubtypeSort U,
      projectSemanticFrame, Frame.retained, Frame.vars, List.map_map]
    conv_rhs => rw [← List.filterMap_eq_map']
    apply List.filterMap_congr
    intro x _
    have hx := List.getElem?_idxOf (pinVars_mem S x.val)
    unfold Frame.vars at hx
    simp [Function.comp_def, List.getElem?_map, hx, Frame.values]
  · simp only [recordOf, projectSemanticFrame, Frame.retained, List.map_map]
    apply List.map_congr_left
    intro T _
    exact projectTableRecord_eq number S U T

theorem recordComponent_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (x : S.Variable) :
    recordComponent number (recordOf number S) (S.vars.idxOf x) =
      ((LearningSpec.reachedScope S.tables x).sort.map S.vars.idxOf,
        recordOf number (testComponent S x)) := by
  rw [recordComponent, recordComponentPositions_eq, projectFrameRecord_eq]
  rfl

end RecordProjection
end ComponentKernel

namespace LabelKernel

open ClassPinPreparationWordsSpec (LabelSlots labelSlots PinIndex PreparedRecord pinIndex preparedRecord)
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncodingSpec (FrameRecord TableRecord)

open private lookup_map from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.IrreducibilityQueries
/-- The dense two-coordinate projection of an occurrence, indexed by carrier tokens. -/
abbrev EdgeMask (d : Nat) := Fin d → Fin d → Bool

/-- A column with no supporting row has the same bottom label as the reference sup. -/
def transportedSlot {d : Nat} (edge : EdgeMask d) (source : LabelSlots d) (b : Fin d) :
    Fin (d + 1) :=
  (Finset.univ.filter fun a => edge a b).sup source

/-- Transport succeeds just when all edges agree with the chosen destination labels. -/
def transportSlots {d : Nat} (edge : EdgeMask d) (source : LabelSlots d) :
    Option (LabelSlots d) :=
  let target := transportedSlot edge source
  if ∀ a b, edge a b = true → source a = target b then some target else none

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

@[simp] theorem labelSlots_value (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    {x : S.Variable} (f : Label (Fintype.card A) (S.D x)) (a : S.D x) :
    labelSlots number f (number a.val) = f a := by
  simp [labelSlots, a.property]

/-- This semantic mask has the same bits as the projection of the encoded record. -/
def edgeMask (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (i j : T.scope) : EdgeMask (Fintype.card A) :=
  fun a b => decide (∃ r ∈ T.rows, number (r i).val = a ∧ number (r j).val = b)

omit [LinearOrder A] in
private theorem supported_token_iff (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (i j : T.scope) (a b : Fin (Fintype.card A)) :
    a ∈ Finset.univ.filter (fun a => edgeMask number T i j a b) ↔
      ∃ r ∈ T.rows, number (r i).val = a ∧ number (r j).val = b := by
  simp [edgeMask]

/-- The dense transport computes exactly the finite-row transport, including
zero labels at unsupported destination slots and rejection of ambiguous edges. -/
theorem transportSlots_eq (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (i j : T.scope) (source : Label (Fintype.card A) (S.D i.val)) :
    transportSlots (edgeMask number T i j) (labelSlots number source) =
      (transport T i j source).map (labelSlots number) := by
  let pairs := T.rows.image (fun r => (r j, source (r i)))
  let target : Label (Fintype.card A) (S.D j.val) :=
    fun b => (pairs.filter fun p => p.1 = b).sup Prod.snd
  have slots : transportedSlot (edgeMask number T i j) (labelSlots number source) =
      labelSlots number target := by
    funext b
    by_cases hb : number.symm b ∈ S.domains j.val
    · let v : S.D j.val := ⟨number.symm b, hb⟩
      rw [show b = number v.val from (number.apply_symm_apply b).symm, labelSlots_value]
      apply le_antisymm
      · apply Finset.sup_le
        intro a ha
        obtain ⟨r, hr, ha, hv⟩ := (supported_token_iff number T i j _ _).mp ha
        rw [← ha, labelSlots_value]
        refine Finset.le_sup (f := Prod.snd) (b := (r j, source (r i))) ?_
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_image.mpr ⟨r, hr, rfl⟩, Subtype.ext (number.injective hv)⟩
      · apply Finset.sup_le
        intro p hp
        obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
        have hv := congrArg (fun a : S.D j.val => number a.val) he
        have bound := Finset.le_sup (f := labelSlots number source)
          ((supported_token_iff number T i j _ _).mpr ⟨r, hr, rfl, hv⟩)
        simpa only [labelSlots_value, transportedSlot] using bound
    · rw [labelSlots, dite_eq_right hb]
      apply le_antisymm _ (Fin.zero_le _)
      apply Finset.sup_le
      intro a ha
      obtain ⟨r, _, _, hv⟩ := (supported_token_iff number T i j _ _).mp ha
      have hval : (r j).val = number.symm b := by rw [← hv, Equiv.symm_apply_apply]
      exact (hb (hval ▸ (r j).property)).elim
  have tests :
      (∀ a b, edgeMask number T i j a b = true →
        labelSlots number source a = transportedSlot (edgeMask number T i j) (labelSlots number source) b)
      ↔ (∀ r ∈ T.rows, source (r i) = target (r j)) := by
    rw [slots]
    constructor
    · intro h r hr
      simpa only [labelSlots_value] using
        h (number (r i).val) (number (r j).val) (by simp [edgeMask]; exact ⟨r, hr, rfl, rfl⟩)
    · intro h a b hab
      obtain ⟨r, hr, rfl, rfl⟩ := of_decide_eq_true hab
      simpa only [labelSlots_value] using h r hr
  simp only [transportSlots, transport]
  split
  · rename_i h
    rw [ite_eq_left (tests.mp h), Option.map_some, slots]
  · rename_i h
    rw [ite_eq_right (mt tests.mpr h), Option.map_none]


/-- The record for one original occurrence. Row order is the carrier order
already used in the shared frame codec. -/
def recordTable (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨T.scope.sort.map S.vars.idxOf,
    (ofLex (tableKey T)).2.map (fun r => r.map (fun a => (number a).val))⟩

/-- Extract the two entries of each encoded row at its marked scope positions. -/
def edgeRows (T : TableRecord) (source target : Nat) : Option (List (Nat × Nat)) := do
  let i ← T.scope.idxOf? source
  let j ← T.scope.idxOf? target
  pure (T.rows.filterMap fun r => do
    let a ← r[i]?
    let b ← r[j]?
    pure (a, b))

/-- Dense projection of two columns. It is absent when the occurrence
does not mention both coordinates. -/
def recordEdge (d : Nat) (T : TableRecord) (source target : Nat) : Option (EdgeMask d) :=
  (edgeRows T source target).map fun pairs a b => pairs.contains (a.val, b.val)

private theorem idxOf?_map_injective {X Y : Type*} [BEq X] [LawfulBEq X] [BEq Y] [LawfulBEq Y]
    (f : X → Y) (inj : Function.Injective f) (xs : List X) (x : X) :
    (xs.map f).idxOf? (f x) = xs.idxOf? x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : x = y
    · subst y
      simp [List.idxOf?_cons]
    · simp [List.idxOf?_cons, (Ne.symm h), inj.eq_iff, ih]

omit [Fintype A] [LinearOrder A] in
private theorem vars_index_injective (S : Frame.{u,0} w) : Function.Injective S.vars.idxOf := by
  intro x y eq
  exact (List.idxOf_inj (Finset.mem_sort _ |>.mpr (Finset.mem_univ x))).mp eq

omit [Fintype A] [LinearOrder A] in
private theorem scopeCoordinates {S : Frame.{u,0} w} (T : ExplicitTable S.D) :
    ((Finset.univ : Finset T.scope).sort.map Subtype.val) = T.scope.sort := by
  have sorted := Finset.map_sort (Function.Embedding.subtype (· ∈ T.scope))
    (Finset.univ : Finset T.scope) (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  change (Finset.univ : Finset T.scope).sort.map Subtype.val =
    T.scope.sort
  rw [show (⇑(Function.Embedding.subtype (· ∈ T.scope))) = Subtype.val from rfl] at sorted
  rw [Finset.univ_map_subtype] at sorted
  convert sorted using 2
  ext x
  simp

omit [LinearOrder A] in
private theorem selected_row_token (number : A ≃ Fin (Fintype.card A))
    {S : Frame.{u,0} w} (T : ExplicitTable S.D) (r : ScopeTuple S.D T.scope) (i : T.scope)
    {pos : Nat} (position : T.scope.sort.idxOf? i.val = some pos) :
    ((rowKey r).map (fun x => (number x).val))[pos]? = some (number (r i).val).val := by
  have h := (idxOf?_map_injective (fun a : T.scope => a.val) Subtype.val_injective
    (Finset.univ : Finset T.scope).sort i)
  rw [scopeCoordinates] at h
  obtain ⟨bounds, get, _⟩ := List.idxOf?_eq_some_iff.mp (h.symm.trans position)
  rw [rowKey, List.map_map, List.getElem?_map, List.getElem?_eq_getElem bounds, Option.map_some, get]
  rfl

/-- The matrix of an encoded occurrence agrees with its original table,
in particular when a row repeats a carrier token in different columns. -/
theorem recordEdge_eq (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (i j : T.scope) :
    recordEdge (Fintype.card A) (recordTable number T) (S.vars.idxOf i.val) (S.vars.idxOf j.val) =
      some (edgeMask number T i j) := by
  have ip : i.val ∈ T.scope.sort := Finset.mem_sort _ |>.mpr i.property
  have jp : j.val ∈ T.scope.sort := Finset.mem_sort _ |>.mpr j.property
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((List.isSome_idxOf?).mpr ip)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp ((List.isSome_idxOf?).mpr jp)
  have hkeys : (recordTable number T).scope = T.scope.sort.map S.vars.idxOf := rfl
  have hi := (idxOf?_map_injective S.vars.idxOf (vars_index_injective S) T.scope.sort i.val).trans ha
  have hj := (idxOf?_map_injective S.vars.idxOf (vars_index_injective S) T.scope.sort j.val).trans hb
  unfold recordEdge edgeRows
  rw [hkeys, hi, hj]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def]
  congr 1
  funext x y
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, List.mem_filterMap, recordTable, List.mem_map, edgeMask,
    decide_eq_true_eq, tableKey, ofLex_toLex, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨key, ⟨rkey, ⟨r, hr, rfl⟩, rfl⟩, row⟩
    simp only [selected_row_token number T r i ha, selected_row_token number T r j hb,
      Option.bind_some, Option.some.injEq, Prod.mk.injEq] at row
    exact ⟨r, hr, Fin.ext row.1, Fin.ext row.2⟩
  · rintro ⟨r, hr, hx, hy⟩
    refine ⟨_, ⟨rowKey r, ⟨r, hr, rfl⟩, rfl⟩, ?_⟩
    simp only [selected_row_token number T r i ha, selected_row_token number T r j hb,
      Option.bind_some, hx, hy]

/-- A missing variable in an original scope yields a missing encoded edge. -/
theorem recordEdge_eq_none (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (x y : S.Variable) (absent : x ∉ T.scope ∨ y ∉ T.scope) :
    recordEdge (Fintype.card A) (recordTable number T) (S.vars.idxOf x) (S.vars.idxOf y) =
      none := by
  have missing (v : S.Variable) (hv : v ∉ T.scope) :
      (recordTable number T).scope.idxOf? (S.vars.idxOf v) = none := by
    unfold recordTable
    rw [idxOf?_map_injective S.vars.idxOf (vars_index_injective S)]
    exact List.idxOf?_eq_none_iff.mpr (mt (Finset.mem_sort _).mp hv)
  unfold recordEdge edgeRows
  cases absent with
  | inl h => simp [missing x h]
  | inr h =>
    rw [missing y h]
    cases (recordTable number T).scope.idxOf? (S.vars.idxOf x) <;> rfl

/-- Check one occurrence against a stored source label. -/
def tryRecordEdge (d : Nat) (T : TableRecord) (x y : Nat)
    (source : Option (LabelSlots d)) : Option (LabelSlots d) :=
  (recordEdge d T x y).bind fun edge => source.bind (transportSlots edge)

/-- One ordered goal-variable update. It reuses a stored label first and
otherwise chooses the first successful source and occurrence in input order. -/
def nextRecordLabel (d n : Nat) (tables : List TableRecord)
    (stored : List (Option (LabelSlots d))) (y : Nat) : Option (LabelSlots d) :=
  (stored[y]?).join.orElse fun _ =>
    (List.range n).findSome? fun x => tables.findSome? fun T =>
      tryRecordEdge d T x y ((stored[x]?).join)

/-- Keep all labels as dense finite vectors between successive rounds. -/
def recordLabelStages (d : Nat) (R : FrameRecord) (seed : Nat × LabelSlots d) :
    Nat → List (Option (LabelSlots d))
  | 0 => (List.range R.domains.length).map (fun x => if seed.1 = x then some seed.2 else none)
  | n + 1 =>
    let prev := recordLabelStages d R seed n
    (List.range R.domains.length).map (nextRecordLabel d R.domains.length R.tables prev)

/-- The same number of rounds as the reference, regardless of replies. -/
def recordLabelRun (d : Nat) (R : FrameRecord) (seed : Nat × LabelSlots d) :
    List (Option (LabelSlots d)) :=
  recordLabelStages d R seed R.domains.length

def encodeSeed (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (seed : Run S.D (Fintype.card A)) : Nat × LabelSlots (Fintype.card A) :=
  (S.vars.idxOf seed.1, labelSlots number seed.2)

omit [Fintype A] [LinearOrder A] in
private theorem vars_mem (S : Frame.{u,0} w) (x : S.Variable) : x ∈ S.vars :=
  Finset.mem_sort _ |>.mpr (Finset.mem_univ x)

omit [Fintype A] [LinearOrder A] in
private theorem range_variables (S : Frame.{u,0} w) :
    List.range S.vars.length = S.vars.map S.vars.idxOf := by
  apply List.ext_get (by simp)
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_range, List.getElem_map]
  have hi : i < S.vars.length := by simpa only [List.length_map] using h₂
  exact ((Finset.sort_nodup _ _).idxOf_getElem i hi).symm

omit [Fintype A] [LinearOrder A] in
private theorem getRecordLabel (S : Frame.{u,0} w) {X : Type*}
    (f : Nat → Option X) (y : S.Variable) :
    (((List.range S.vars.length).map f)[S.vars.idxOf y]?).join = f (S.vars.idxOf y) := by
  rw [range_variables, List.map_map, List.getElem?_map, List.getElem?_idxOf (vars_mem S y)]
  rfl

private theorem findSome_recordTable (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    {s : Labels S.D (Fintype.card A)} {stored : List (Option (LabelSlots (Fintype.card A)))}
    (agree : ∀ x, (stored[S.vars.idxOf x]?).join = (s x).map (labelSlots number))
    (x y : S.Variable) (T : ExplicitTable S.D) :
    tryRecordEdge (Fintype.card A) (recordTable number T)
      (S.vars.idxOf x) (S.vars.idxOf y) (stored[S.vars.idxOf x]?).join =
      (tryEdge T s x y).map (labelSlots number) := by
  unfold tryRecordEdge tryEdge
  by_cases hx : x ∈ T.scope
  · rw [dite_eq_left hx]
    by_cases hy : y ∈ T.scope
    · rw [dite_eq_left hy, recordEdge_eq number T ⟨x, hx⟩ ⟨y, hy⟩, agree x]
      cases h : s x with
      | none => rfl
      | some f => exact transportSlots_eq number T ⟨x, hx⟩ ⟨y, hy⟩ f
    · rw [dite_eq_right hy, recordEdge_eq_none number T x y (Or.inr hy)]
      rfl
  · rw [dite_eq_right hx, recordEdge_eq_none number T x y (Or.inl hx)]
    rfl

private theorem nextRecordLabel_eq (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    {s : Labels S.D (Fintype.card A)} {stored : List (Option (LabelSlots (Fintype.card A)))}
    (agree : ∀ x, (stored[S.vars.idxOf x]?).join = (s x).map (labelSlots number))
    (y : S.Variable) :
    nextRecordLabel (Fintype.card A) S.vars.length (S.tables.map (recordTable number)) stored
      (S.vars.idxOf y) = (nextLabel S.vars S.tables s y).map (labelSlots number) := by
  unfold nextRecordLabel nextLabel
  rw [agree y]
  cases hy : s y with
  | some f => rfl
  | none =>
    simp only [Option.map_none, Option.orElse_none, range_variables, List.findSome?_map,
      List.map_findSome?, Function.comp_def]
    congr 1
    funext x
    congr 1
    funext T
    exact findSome_recordTable number agree x y T

private theorem initialRecordLabel_eq (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (seed : Run S.D (Fintype.card A)) (y : S.Variable) :
    (if (encodeSeed number seed).1 = S.vars.idxOf y then some (encodeSeed number seed).2 else none) =
      (initialLabel seed y).map (labelSlots number) := by
  unfold initialLabel encodeSeed
  by_cases h : seed.1 = y
  · subst y
    simp
  · simp only [dite_eq_right h, Option.map_none, ite_eq_right ((vars_index_injective S).ne h)]

/-- Every dense entry in every round encodes the corresponding stored reference
label. The statement retains the full propagation list and its scan order. -/
theorem recordLabelStages_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (seed : Run S.D (Fintype.card A)) (n : Nat) (x : S.Variable) :
    ((recordLabelStages (Fintype.card A) (FrameEncodingSpec.recordOf number S)
      (encodeSeed number seed) n)[S.vars.idxOf x]?).join =
      (stages S.vars S.tables seed n x).map (labelSlots number) := by
  induction n generalizing x with
  | zero =>
    have zero : stages S.vars S.tables seed 0 x = initialLabel seed x :=
      lookup_map (vars_mem S) (initialLabel seed) x
    simpa only [recordLabelStages, FrameEncodingSpec.recordOf, List.length_map,
      getRecordLabel, zero] using initialRecordLabel_eq number seed x
  | succ n ih =>
    have succ : stages S.vars S.tables seed (n + 1) x =
        nextLabel S.vars S.tables (stages S.vars S.tables seed n) x :=
      lookup_map (vars_mem S) (nextLabel S.vars S.tables (stages S.vars S.tables seed n)) x
    have tables : (FrameEncodingSpec.recordOf number S).tables = S.tables.map (recordTable number) := rfl
    have count : (FrameEncodingSpec.recordOf number S).domains.length = S.vars.length := by
      simp [FrameEncodingSpec.recordOf]
    rw [recordLabelStages, tables, count, getRecordLabel, succ]
    exact nextRecordLabel_eq number ih x

/-- The word evaluator can use the dense run without changes to the stored
reached set or to any propagated label used by a later pin. -/
theorem recordLabelRun_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (seed : Run S.D (Fintype.card A)) (x : S.Variable) :
    ((recordLabelRun (Fintype.card A) (FrameEncodingSpec.recordOf number S)
      (encodeSeed number seed))[S.vars.idxOf x]?).join =
      (run S.vars S.tables seed x).map (labelSlots number) := by
  unfold recordLabelRun
  have len : (FrameEncodingSpec.recordOf number S).domains.length = S.vars.length := by
    simp [FrameEncodingSpec.recordOf]
  rw [len]
  exact recordLabelStages_eq number S seed S.vars.length x


/-- Numeral tokens outside the fixed carrier have no label. -/
def slotLabel (d : Nat) (f : Option (LabelSlots d)) (a : Nat) : Option (Fin (d + 1)) :=
  if h : a < d then f.map (fun labels => labels ⟨a, h⟩) else none

/-- The retained original positions are the positions with a propagated label.
Keep these indices before computing the local numbering of the child frame. -/
def retainedPositions (d n : Nat) (stored : List (Option (LabelSlots d))) : List Nat :=
  (List.range n).filter fun i => (stored[i]?).join.isSome

/-- Restrict the tested variable to its pinned token and retain the matching
label class at other reached variables. Their token order is unchanged. -/
def recordPinMask (d : Nat) (R : FrameRecord) (stored : List (Option (LabelSlots d)))
    (tested value target : Nat) : List Nat :=
  if tested = target then [value]
  else (R.domains[target]?).getD [] |>.filter fun b =>
    slotLabel d (stored[target]?).join b == slotLabel d (stored[tested]?).join value

theorem retainedPositions_iff (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (labels : Labels S.D (Fintype.card A)) (stored : List (Option (LabelSlots (Fintype.card A))))
    (agreement : ∀ x, (stored[S.vars.idxOf x]?).join = (labels x).map (labelSlots number))
    (x : S.Variable) :
    S.vars.idxOf x ∈ retainedPositions (Fintype.card A) S.vars.length stored ↔ x ∈ reached labels := by
  simp [retainedPositions, reached, agreement x, List.idxOf_lt_length_iff.mpr (vars_mem S x)]

private theorem filter_singleton_of_nodup {X : Type*} [DecidableEq X] {xs : List X} {a : X}
    (nodup : xs.Nodup) (mem : a ∈ xs) : xs.filter (fun b => decide (b = a)) = [a] := by
  have perm : List.Perm [a] (xs.filter (fun b => decide (b = a))) := by
    apply (List.perm_ext_iff_of_nodup (by simp) (nodup.filter _)).mpr
    intro b
    simp only [List.mem_singleton, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨mem, rfl⟩
    · exact And.right
  exact perm.singleton_eq.symm

/-- The list of allowed carrier tokens used by the closure report and cap. -/
def capTokens (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w} {x : S.Variable}
    (C : Finset (S.D x)) : List Nat :=
  ((S.values x).filter fun a => decide (a ∈ C)).map fun a => (number a.val).val

/-- The cap computed from the saved dense vector agrees with the cap from
the original dependent pin query, including exact value order. -/
theorem recordPinMask_eq (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (labels : Labels S.D (Fintype.card A)) (stored : List (Option (LabelSlots (Fintype.card A))))
    (agreement : ∀ x, (stored[S.vars.idxOf x]?).join = (labels x).map (labelSlots number))
    (x y : reached labels) (a : S.D x.val) :
    recordPinMask (Fintype.card A) (FrameEncodingSpec.recordOf number S) stored
      (S.vars.idxOf x.val) (number a.val).val (S.vars.idxOf y.val) =
        capTokens number (pinCaps labels x a y) := by
  unfold recordPinMask pinCaps
  by_cases eq : x = y
  · subst y
    rw [ite_eq_left (show S.vars.idxOf x.val = S.vars.idxOf x.val from rfl),
      dite_eq_left (show x = x from rfl)]
    change [(number a.val).val] =
      ((S.values x.val).filter fun b => decide (b ∈ ({a} : Finset (S.D x.val)))).map
        (fun b => (number b.val).val)
    have h := filter_singleton_of_nodup (xs := S.values x.val)
      (Finset.sort_nodup _ _) (Finset.mem_sort _ |>.mpr (Finset.mem_univ a))
    simp only [Finset.mem_singleton, h, List.map_cons, List.map_nil]
  · have index : S.vars.idxOf x.val ≠ S.vars.idxOf y.val :=
      (vars_index_injective S).ne (fun e => eq (Subtype.ext e))
    simp only [ite_eq_right index, dite_eq_right eq, FrameEncodingSpec.recordOf,
      List.getElem?_map, List.getElem?_idxOf (vars_mem S y.val), Option.map_some,
      Option.getD_some, List.filter_map, capTokens]
    congr 1
    apply List.filter_congr
    intro b _
    have slot (v : S.Variable) (c : S.D v) :
        slotLabel (Fintype.card A) (stored[S.vars.idxOf v]?).join (number c.val).val =
          (labels v).map (fun f => f c) := by
      rw [slotLabel, dite_eq_left (number c.val).isLt, agreement v, Option.map_map]
      change (labels v).map (fun f => labelSlots number f (number c.val)) = _
      simp only [labelSlots_value]
    simp only [Function.comp_apply, slot x.val a, slot y.val b, Finset.mem_filter, Finset.mem_univ,
      true_and]
    apply Bool.eq_iff_iff.mpr
    simp

/-- The mask computed after running the record-level label propagation is the
reference repin mask on that fixed projected query. -/
theorem recordRunPinMask_eq (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (seed : Run S.D (Fintype.card A)) (x y : reached (run S.vars S.tables seed))
    (a : S.D x.val) :
    recordPinMask (Fintype.card A) (FrameEncodingSpec.recordOf number S)
      (recordLabelRun (Fintype.card A) (FrameEncodingSpec.recordOf number S) (encodeSeed number seed))
      (S.vars.idxOf x.val) (number a.val).val (S.vars.idxOf y.val) =
    capTokens number (pinCaps (run S.vars S.tables seed) x a y) :=
  recordPinMask_eq number _ _ (recordLabelRun_eq number S seed) x y a


/-- Retaining the labeled coordinates does not change their original scan order. -/
theorem retainedPositions_eq (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (labels : Labels S.D (Fintype.card A)) (stored : List (Option (LabelSlots (Fintype.card A))))
    (agreement : ∀ x, (stored[S.vars.idxOf x]?).join = (labels x).map (labelSlots number)) :
    retainedPositions (Fintype.card A) S.vars.length stored =
      (reached labels).sort.map S.vars.idxOf := by
  rw [retainedPositions, range_variables, List.filter_map]
  congr 1
  have h : (S.vars.filter fun x => (stored[S.vars.idxOf x]?).join.isSome) =
      S.vars.filter (fun x => (labels x).isSome) := by
    apply List.filter_congr
    intro x _
    simp [agreement x]
  change (S.vars.filter fun x => (stored[S.vars.idxOf x]?).join.isSome) = (reached labels).sort
  rw [h]
  have p : List.Perm (S.vars.filter (fun x => (labels x).isSome)) (reached labels).sort := by
    apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _)
      (Finset.sort_nodup _ _)).mpr
    intro x
    simp [reached]
  exact p.eq_of_pairwise' ((Finset.pairwise_sort _ _).filter _) (Finset.pairwise_sort _ _)

/-- Read the retained domain words in the original order, before renumbering. -/
def projectDomains (R : FrameRecord) (positions : List Nat) : List (List Nat) :=
  positions.filterMap (fun x => R.domains[x]?)

omit [Fintype A] [LinearOrder A] in
theorem sortedSubtypeKeys {S : Frame.{u,0} w} (U : Finset S.Variable) :
    ((Finset.univ : Finset U).sort.map Subtype.val) = U.sort := by
  have sorted := Finset.map_sort (Function.Embedding.subtype (· ∈ U))
    (Finset.univ : Finset U) (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  rw [show (⇑(Function.Embedding.subtype (· ∈ U))) = Subtype.val from rfl] at sorted
  rw [Finset.univ_map_subtype] at sorted
  convert sorted using 2
  ext x
  simp

theorem projectDomains_eq (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (labels : Labels S.D (Fintype.card A)) (stored : List (Option (LabelSlots (Fintype.card A))))
    (agreement : ∀ x, (stored[S.vars.idxOf x]?).join = (labels x).map (labelSlots number))
    (tables : List (ExplicitTable (fun x : reached labels => S.D x.val))) :
    projectDomains (FrameEncodingSpec.recordOf number S)
      (retainedPositions (Fintype.card A) S.vars.length stored) =
    (FrameEncodingSpec.recordOf number (S.retained (fun x : reached labels => x.val) tables)).domains := by
  rw [projectDomains, retainedPositions_eq number labels stored agreement, ← sortedSubtypeKeys,
    List.map_map, List.filterMap_map]
  change (Finset.univ : Finset (reached labels)).sort.filterMap _ =
    (Finset.univ : Finset (reached labels)).sort.map
      (fun x => (S.values x.val).map (fun a => (number a.val).val))
  rw [← List.filterMap_eq_map']
  apply List.filterMap_congr
  intro x _
  simp [Function.comp_def, FrameEncodingSpec.recordOf, List.getElem?_idxOf (vars_mem S x.val)]


theorem recordLabelRun_length {d : Nat} (R : FrameRecord) (seed : Nat × LabelSlots d) :
    (recordLabelRun d R seed).length = R.domains.length := by
  unfold recordLabelRun
  have length (i : Nat) : (recordLabelStages d R seed i).length = R.domains.length := by
    cases i <;> simp [recordLabelStages]
  exact length _

theorem recordLabelRun_eq_map (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (seed : Run S.D (Fintype.card A)) :
    recordLabelRun (Fintype.card A) (FrameEncodingSpec.recordOf number S) (encodeSeed number seed) =
      S.vars.map (fun x => (run S.vars S.tables seed x).map (labelSlots number)) := by
  have len := recordLabelRun_length (FrameEncodingSpec.recordOf number S) (encodeSeed number seed)
  have len' : (FrameEncodingSpec.recordOf number S).domains.length = S.vars.length := by
    simp [FrameEncodingSpec.recordOf]
  apply List.ext_getElem (by rwa [List.length_map, ← len'])
  intro i hi hi'
  have bound : i < S.vars.length := by rwa [len, len'] at hi
  have e := recordLabelRun_eq number S seed S.vars[i]
  have nodup : S.vars.Nodup := Finset.sort_nodup _ _
  rw [nodup.idxOf_getElem i bound, List.getElem?_eq_getElem hi] at e
  simpa only [Option.join_some, List.getElem_map] using e

def computePrepared (project : FrameRecord → List Nat → FrameRecord) {d : Nat}
    (input : FrameRecord) (pin : PinIndex d) : Option (PreparedRecord d) :=
  let labels := recordLabelRun d input pin.seed
  let kept := retainedPositions d input.domains.length labels
  if kept.contains pin.tested then some ⟨pin, labels, kept, project input kept⟩ else none

theorem computePrepared_exact (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (project : FrameRecord → List Nat → FrameRecord)
    (project_exact : ∀ U : Finset S.Variable,
      project (FrameEncodingSpec.recordOf number S) (U.sort.map S.vars.idxOf) =
        FrameEncodingSpec.recordOf number
          (S.retained (fun x : U => x.val) (S.tables.map (projectTable U))))
    (p : Pin S.D (Fintype.card A)) :
    computePrepared project (FrameEncodingSpec.recordOf number S) (pinIndex number p) =
      (preparePin S.vars S.tables p).map (preparedRecord number S) := by
  let stored := recordLabelRun (Fintype.card A) (FrameEncodingSpec.recordOf number S) (encodeSeed number p.1)
  let labels := run S.vars S.tables p.1
  let U := reached labels
  have agreement (x : S.Variable) : (stored[S.vars.idxOf x]?).join =
      (labels x).map (labelSlots number) := recordLabelRun_eq number S p.1 x
  have len : (FrameEncodingSpec.recordOf number S).domains.length = S.vars.length := by
    simp [FrameEncodingSpec.recordOf]
  have testMem : (retainedPositions (Fintype.card A) S.vars.length stored).contains
      (S.vars.idxOf p.2.1) = true ↔ p.2.1 ∈ U := by
    rw [List.contains_iff_mem]
    exact retainedPositions_iff number labels stored agreement p.2.1
  have keptEq := retainedPositions_eq number labels stored agreement
  unfold computePrepared
  change (if (retainedPositions (Fintype.card A) (FrameEncodingSpec.recordOf number S).domains.length
      stored).contains (S.vars.idxOf p.2.1) then _ else _) = _
  unfold preparePin
  rw [len]
  by_cases hm : p.2.1 ∈ U
  · rw [ite_eq_left (testMem.mpr hm), dite_eq_left hm, Option.map_some, Option.some.injEq]
    have labelEq := recordLabelRun_eq_map number S p.1
    change PreparedRecord.mk (pinIndex number p) stored
      (retainedPositions (Fintype.card A) S.vars.length stored)
      (project (FrameEncodingSpec.recordOf number S)
        (retainedPositions (Fintype.card A) S.vars.length stored)) = _
    rw [keptEq, project_exact]
    rw [PreparedRecord.mk.injEq]
    exact ⟨rfl, labelEq, rfl, rfl⟩
  · rw [ite_eq_right (testMem.not.mpr hm), dite_eq_right hm]
    rfl

end LabelKernel

namespace RepinKernel
open FiniteDecisionSpec IrreducibilityQueriesSpec FrameEncodingSpec
open UniversalAlgebra

/-- A caps list aligned with the local ordinals in the query projection. -/
def rowAllowed (caps : List (List Nat)) (T : TableRecord) (row : List Nat) : Bool :=
  (T.scope.length == row.length) &&
    (T.scope.zip row).all fun (i, a) => ((caps[i]?).getD []).contains a

def evalSingleton (caps : List (List Nat)) (tables : List TableRecord) : Option Bool :=
  if caps.all (fun cap => decide (cap.length ≤ 1)) then
    some ((caps.all (fun cap => !cap.isEmpty)) && tables.all (fun T => T.rows.any (rowAllowed caps T)))
  else none

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}

def token (a : A) : Nat := (number a).val

omit [LinearOrder A] in
private theorem token_injective : Function.Injective (token number) :=
  fun _ _ h => number.injective (Fin.ext h)

def encodedCap {U : Finset A} (s : Finset ↥U) : List Nat :=
  (s.sort (· ≤ ·)).map (fun a => token number a.val)

abbrev queryProjection (q : Query S.D) : Frame.{u,0} w :=
  S.retained (fun x : q.retained => x.val) q.tables

abbrev retainedVars (q : Query S.D) : List q.retained :=
  (Finset.univ : Finset q.retained).sort (· ≤ ·)

def encodedCaps (q : Query S.D) : List (List Nat) :=
  (retainedVars q).map (fun x => encodedCap number (q.caps x))

omit [Fintype A] [LinearOrder A] in
private theorem retained_mem (q : Query S.D) (x : q.retained) : x ∈ retainedVars q := by
  simp [retainedVars]

private theorem encodedCaps_get (q : Query S.D) (x : q.retained) :
    ((encodedCaps number q)[(retainedVars q).idxOf x]?).getD [] =
      encodedCap number (q.caps x) := by
  rw [encodedCaps, List.getElem?_map, List.getElem?_idxOf (retained_mem q x)]
  rfl

private theorem mem_encodedCap {U : Finset A} (s : Finset ↥U) (a : ↥U) :
    token number a.val ∈ encodedCap number s ↔ a ∈ s := by
  simp only [encodedCap, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨b, hb, e⟩
    simpa only [Subtype.ext ((token_injective number) e)] using hb
  · intro h
    exact ⟨a, h, rfl⟩

/-- Encode one occurrence with local ordinals, retaining the carrier's row order. -/
def encodedOccurrence (q : Query S.D)
    (T : ExplicitTable (fun x : q.retained => S.D x.val)) : TableRecord :=
  ⟨(T.scope.sort (· ≤ ·)).map (retainedVars q).idxOf,
    (ofLex (tableKey T)).2.map (fun row => row.map (token number))⟩

omit [Fintype A] [LinearOrder A] in
private theorem sortedScope (q : Query S.D)
    (T : ExplicitTable (fun x : q.retained => S.D x.val)) :
    ((Finset.univ : Finset T.scope).sort.map Subtype.val) = T.scope.sort := by
  have sorted := Finset.map_sort (Function.Embedding.subtype (· ∈ T.scope))
    (Finset.univ : Finset T.scope) (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl)
  rw [show (⇑(Function.Embedding.subtype (· ∈ T.scope))) = Subtype.val from rfl] at sorted
  rw [Finset.univ_map_subtype] at sorted
  convert sorted using 2
  ext x
  simp

theorem rowAllowed_exact (q : Query S.D)
    (T : ExplicitTable (fun x : q.retained => S.D x.val))
    (r : ScopeTuple (fun x : q.retained => S.D x.val) T.scope) :
    rowAllowed (encodedCaps number q) (encodedOccurrence number q T)
      ((rowKey r).map (token number)) = true ↔ ∀ i : T.scope, r i ∈ q.caps i.val := by
  let coords := (Finset.univ : Finset T.scope).sort (· ≤ ·)
  have hs : (encodedOccurrence number q T).scope =
      coords.map (fun i => (retainedVars q).idxOf i.val) := by
    change (T.scope.sort (· ≤ ·)).map _ = _
    rw [← sortedScope q T, List.map_map]
    rfl
  have hr : (rowKey r).map (token number) =
      coords.map (fun i => token number (r i).val) := by
    simp only [rowKey, coords, List.map_map, Function.comp_def]
  rw [rowAllowed, hs, hr, List.zip_map', List.length_map, List.length_map]
  simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_map,
    List.contains_iff_mem, Prod.forall, forall_exists_index, and_imp]
  constructor
  · intro h i
    have hit := h _ _ i (Finset.mem_sort _ |>.mpr (Finset.mem_univ _)) rfl
    rw [encodedCaps_get, mem_encodedCap] at hit
    exact hit
  · intro h j a i hi eq
    cases eq
    rw [encodedCaps_get]
    exact (mem_encodedCap number (q.caps i.val) (r i)).mpr (h i)

theorem occurrenceAllowed_exact (q : Query S.D)
    (T : ExplicitTable (fun x : q.retained => S.D x.val)) :
    (encodedOccurrence number q T).rows.any (rowAllowed (encodedCaps number q)
      (encodedOccurrence number q T)) = decide ((q.Rows T).Nonempty) := by
  apply Bool.eq_iff_iff.mpr
  simp only [encodedOccurrence, tableKey, ofLex_toLex, List.any_map, List.any_eq_true,
    Finset.mem_sort, Finset.mem_image, Function.comp_apply, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨r, rT, rfl⟩, allowed⟩
    refine ⟨r, Finset.mem_filter.mpr ⟨rT, ?_⟩⟩
    exact (rowAllowed_exact number q T r).mp allowed
  · rintro ⟨r, hr⟩
    obtain ⟨rT, allowed⟩ := Finset.mem_filter.mp hr
    exact ⟨rowKey r, ⟨r, rT, rfl⟩, (rowAllowed_exact number q T r).mpr allowed⟩

theorem allCapsSingleton_exact (q : Query S.D) :
    (encodedCaps number q).all (fun cap => decide (cap.length ≤ 1)) = true ↔ q.singletonOnly := by
  simp only [encodedCaps, List.all_map, List.all_eq_true, Function.comp_apply, encodedCap,
    List.length_map, Finset.length_sort, decide_eq_true_eq, Query.singletonOnly]
  exact ⟨fun h x => h x (retained_mem q x), fun h x _ => h x⟩

private theorem sort_eq_nil {X : Type*} [LinearOrder X] (s : Finset X) :
    s.sort (· ≤ ·) = [] ↔ s = ∅ := by
  constructor
  · intro h
    simpa only [Finset.sort_toFinset, List.toFinset_nil] using congrArg List.toFinset h
  · rintro rfl
    exact Finset.sort_empty _

theorem allCapsNonempty_exact (q : Query S.D) :
    (encodedCaps number q).all (fun cap => !cap.isEmpty) =
      decide (∀ x, (q.caps x).Nonempty) := by
  apply Bool.eq_iff_iff.mpr
  simp only [encodedCaps, List.all_map, List.all_eq_true, Function.comp_apply, encodedCap,
    List.isEmpty_map, Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]
  constructor
  · intro h x
    have nonempty := h x (retained_mem q x)
    exact Finset.nonempty_iff_ne_empty.mpr ((sort_eq_nil (q.caps x)).not.mp nonempty)
  · intro h x _
    exact (sort_eq_nil (q.caps x)).not.mpr (Finset.nonempty_iff_ne_empty.mp (h x))

theorem singletonReply_exact (q : Query S.D) (oracle : Query S.D → Bool) :
    evalSingleton (encodedCaps number q) (recordOf number (queryProjection q)).tables =
      if q.singletonOnly then some (q.reply oracle) else none := by
  unfold evalSingleton Query.reply
  have htable : (recordOf number (queryProjection q)).tables = q.tables.map (encodedOccurrence number q) := rfl
  by_cases hs : q.singletonOnly
  · rw [htable, ite_eq_left ((allCapsSingleton_exact number q).mpr hs),
      allCapsNonempty_exact number q, List.all_map]
    simp only [ite_eq_left hs]
    congr 2
    exact List.all_congr rfl (occurrenceAllowed_exact number q)
  · exact ite_eq_right ((allCapsSingleton_exact number q).not.mpr hs) |>.trans (ite_eq_right hs).symm

set_option maxHeartbeats 800000 in
omit [Fintype A] in
private theorem mem_capped_rowKeys (R : Frame.{u,0} w) (P : ExplicitTable R.D)
    (C : ∀ x, Finset (R.D x)) (key : List A) :
    key ∈ ((R.cappedTable C P).rows.image rowKey).sort ↔
      ∃ r ∈ P.rows, rowKey r = key ∧ ∀ i, r i ∈ C i.val := by
  rw [Finset.mem_sort, Finset.mem_image]
  let retype (s : ScopeTuple (fun x => ↥(C x)) P.scope) :
      ScopeTuple (Domains (fun x => Frame.eraseSubtype (C x))) P.scope :=
    fun i => Frame.retypeValue (s i)
  change (∃ r ∈ ((Finset.univ : Finset (ScopeTuple (fun x => ↥(C x)) P.scope)).filter
    (fun s => (fun i => (s i).val) ∈ P.rows)).image retype, rowKey r = key) ↔ _
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, ⟨s, hs, rfl⟩, hkey⟩
    exact ⟨fun i => (s i).val, hs, hkey, fun i => (s i).property⟩
  · rintro ⟨r, hr, hkey, cap⟩
    exact ⟨fun i => Frame.retypeValue ⟨r i, cap i⟩, ⟨fun i => ⟨r i, cap i⟩, hr, rfl⟩, hkey⟩

def cappedOccurrence (caps : List (List Nat)) (T : TableRecord) : TableRecord :=
  { T with rows := T.rows.filter (rowAllowed caps T) }

theorem cappedOccurrence_exact (q : Query S.D)
    (T : ExplicitTable (fun x : q.retained => S.D x.val)) :
    cappedOccurrence (encodedCaps number q) (encodedOccurrence number q T) =
      { (encodedOccurrence number q T) with
        rows := ((ofLex (tableKey ((queryProjection q).cappedTable q.caps T))).2).map
          (fun row => row.map (token number)) } := by
  simp only [cappedOccurrence, TableRecord.mk.injEq, true_and]
  have rowsEq :
      ((T.rows.image rowKey).sort.filter (fun row =>
          rowAllowed (encodedCaps number q) (encodedOccurrence number q T)
            (row.map (token number)))) =
        (((queryProjection q).cappedTable q.caps T).rows.image rowKey).sort := by
    apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
    · exact (Finset.pairwise_sort _ _).filter _
    · exact Finset.pairwise_sort _ _
    · apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).mpr
      intro row
      rw [List.mem_filter, Finset.mem_sort, Finset.mem_image,
        mem_capped_rowKeys (queryProjection q) T q.caps row]
      constructor
      · rintro ⟨⟨r, hr, rfl⟩, hallow⟩
        exact ⟨r, hr, rfl, (rowAllowed_exact number q T r).mp hallow⟩
      · rintro ⟨r, hr, rfl, hallow⟩
        exact ⟨⟨r, hr, rfl⟩, (rowAllowed_exact number q T r).mpr hallow⟩
  simpa only [encodedOccurrence, tableKey, ofLex_toLex, List.filter_map, Function.comp_def]
    using congrArg (List.map (fun row : List A => row.map (token number))) rowsEq

/-- Compute a cap test using just carrier indices and the fixed operation. -/
def decodeCap (tokens : List Nat) : Finset A :=
  Finset.univ.filter (fun a => (token number a) ∈ tokens)

private theorem decode_encodedCap {U : Finset A} (C : Finset ↥U) :
    decodeCap number (encodedCap number C) = Frame.eraseSubtype C := by
  ext a
  simp only [decodeCap, encodedCap, Frame.eraseSubtype, Finset.mem_filter, Finset.mem_univ,
    true_and, List.mem_map, Finset.mem_sort, Finset.mem_image]
  exact ⟨fun ⟨b, hb, htok⟩ => ⟨b, hb, token_injective number htok⟩,
    fun ⟨b, hb, h⟩ => ⟨b, hb, congrArg (token number) h⟩⟩

def computeRaw (w : (Fin m → A) → A) (caps : List (List Nat)) (tables : List TableRecord) :
    Option FrameRecord :=
  if caps.all (fun C => decide (Frame.operationClosed (w := w) (decodeCap number C))) then
    some ⟨caps, tables.map (cappedOccurrence caps)⟩
  else none

private theorem erasedCapValues {U : Finset A} (C : Finset ↥U) :
    ((Finset.univ : Finset ↥(Frame.eraseSubtype C)).sort.map fun x => token number x.val) =
      encodedCap number C := by
  unfold encodedCap
  rw [show (fun a : ↥(Frame.eraseSubtype C) => token number a.val) = token number ∘ Subtype.val from rfl,
    show (fun a : ↥U => token number a.val) = token number ∘ Subtype.val from rfl,
    ← List.map_map, ← List.map_map]
  apply congrArg (List.map (token number))
  apply List.Perm.eq_of_pairwise' (r := (· ≤ ·))
  · rw [List.pairwise_map]
    change List.Pairwise (· ≤ ·) ((Finset.univ : Finset ↥(Frame.eraseSubtype C)).sort (· ≤ ·))
    exact Finset.pairwise_sort _ _
  · rw [List.pairwise_map]
    change List.Pairwise (· ≤ ·) (C.sort (· ≤ ·))
    exact Finset.pairwise_sort _ _
  · apply (List.perm_ext_iff_of_nodup _ _).mpr
    · intro a
      simp only [List.mem_map, Finset.mem_sort]
      constructor
      · rintro ⟨b, _, rfl⟩
        exact Finset.mem_image.mp b.property
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨b.val, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩, Finset.mem_univ _, rfl⟩
    · exact (Finset.sort_nodup _ _).map Subtype.val_injective
    · exact (Finset.sort_nodup _ _).map Subtype.val_injective

private theorem cap_of_closed (R : Frame.{u,0} w) (C : ∀ x, Finset (R.D x))
    (h : ∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))) :
    R.cap C = some { R with
      domains := fun x => Frame.eraseSubtype (C x)
      closed := fun x => (h x).subuniverse
      tables := R.tables.map (R.cappedTable C) } := by
  unfold Frame.cap
  rw [dite_eq_left h]

private theorem cap_of_not_closed (R : Frame.{u,0} w) (C : ∀ x, Finset (R.D x))
    (h : ¬ ∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))) :
    R.cap C = none := by
  unfold Frame.cap
  rw [dite_eq_right h]

set_option maxHeartbeats 1000000 in
theorem computeRaw_exact (q : Query S.D) :
    computeRaw number w (encodedCaps number q) (recordOf number (queryProjection q)).tables =
      (FiniteDecisionSpec.queryFrame S q).map (recordOf number) := by
  have checkExact : (encodedCaps number q).all (fun C => decide
      (Frame.operationClosed (w := w) (decodeCap number C))) = true ↔
      ∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (q.caps x)) := by
    simp only [encodedCaps, List.all_map, List.all_eq_true, Function.comp_apply,
      decide_eq_true_eq, decode_encodedCap]
    exact ⟨fun h x => h x (retained_mem q x), fun h x _ => h x⟩
  let R := queryProjection q
  rw [show FiniteDecisionSpec.queryFrame S q = R.cap q.caps from rfl]
  by_cases hc : ∀ (x : R.Variable), Frame.operationClosed (w := w) (Frame.eraseSubtype (q.caps x))
  · rw [computeRaw, ite_eq_left (checkExact.mpr hc)]
    rw [cap_of_closed R q.caps hc, Option.map_some, Option.some.injEq]
    change FrameRecord.mk _ _ = FrameRecord.mk _ _
    rw [FrameRecord.mk.injEq]
    constructor
    · change encodedCaps number q = (retainedVars q).map fun x =>
        ((Finset.univ : Finset ↥(Frame.eraseSubtype (q.caps x))).sort.map fun a => token number a.val)
      exact (List.map_congr_left fun x _ => (erasedCapValues number (q.caps x)).symm)
    · change (q.tables.map (encodedOccurrence number q)).map _ = _
      simp only [List.map_map]
      apply List.map_congr_left
      intro T _
      exact cappedOccurrence_exact number q T
  · rw [computeRaw, ite_eq_right (checkExact.not.mpr hc)]
    rw [cap_of_not_closed R q.caps hc]
    rfl

end RepinKernel

namespace CapClosureKernel

open TimeModelSpec (Word unary decisionBit)
open FrameEncodingSpec (writeList)
open FiniteDecisionSpec
open Turing TM2.Stmt

private abbrev Scan (d : Nat) := Bool × Fin (d + 1) × Finset (Fin d)

private def initial (d : Nat) : Scan d := (true, 0, ∅)

private def clipped (d n : Nat) : Fin (d + 1) :=
  ⟨min n d, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem clip_zero (d : Nat) : clipped d 0 = 0 := by
  ext
  simp [clipped]

private def mark {d : Nat} (mask : Finset (Fin d)) (i : Fin (d + 1)) : Finset (Fin d) :=
  if h : i.val < d then insert ⟨i.val, h⟩ mask else mask

private def next {d : Nat} (s : Scan d) (bit : Bool) : Scan d :=
  if s.1 then (bit, s.2.1, s.2.2)
  else if bit then (false, clipped d (s.2.1.val + 1), s.2.2)
  else (false, 0, mark s.2.2 s.2.1)

private theorem readHeader (d n : Nat) :
    (unary n).foldl (next (d := d)) (initial d) = (false, 0, ∅) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simpa [unary, List.replicate_succ, next, initial, List.foldl_append] using ih

private theorem clip_succ (d n : Nat) :
    clipped d ((clipped d n).val + 1) = clipped d (n + 1) := by
  apply Fin.ext
  change min (min n d + 1) d = min (n + 1) d
  by_cases h : n ≤ d
  · rw [Nat.min_eq_left h]
  · have hd : d ≤ n := by omega
    rw [Nat.min_eq_right hd, Nat.min_eq_right (by omega : d ≤ d + 1),
      Nat.min_eq_right (by omega : d ≤ n + 1)]

private theorem readTokenFrom {d : Nat} (mask : Finset (Fin d)) (n j : Nat) :
    (unary n).foldl next (false, clipped d j, mask) =
      (false, 0, mark mask (clipped d (j + n))) := by
  induction n generalizing j with
  | zero => simp [unary, next]
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append, List.foldl_cons]
    change (unary n).foldl next (false, clipped d ((clipped d j).val + 1), mask) = _
    rw [clip_succ, ih, show j + 1 + n = j + (n + 1) by omega]

private theorem readToken {d : Nat} (mask : Finset (Fin d)) (n : Nat) :
    (unary n).foldl next (false, 0, mask) = (false, 0, mark mask (clipped d n)) := by
  simpa only [clip_zero, Nat.zero_add] using readTokenFrom mask n 0

private theorem mem_mark {d : Nat} (mask : Finset (Fin d)) (i : Fin d) (n : Nat) :
    i ∈ mark mask (clipped d n) ↔ i.val = n ∨ i ∈ mask := by
  by_cases hn : n < d
  · have hv : (clipped d n).val = n := Nat.min_eq_left hn.le
    have hlt : (clipped d n).val < d := by rwa [hv]
    rw [mark, dite_eq_left hlt, Finset.mem_insert, ← Fin.val_inj, hv]
  · have hv : (clipped d n).val = d := Nat.min_eq_right (by omega)
    rw [mark, dite_eq_right (show ¬ (clipped d n).val < d by rw [hv]; exact Nat.lt_irrefl _)]
    have he : ¬ i.val = n := fun he => hn (he ▸ i.isLt)
    simp only [he, false_or]

private theorem readTokens {d : Nat} (tokens : List Nat) (mask : Finset (Fin d)) :
    let res := (tokens.flatMap unary).foldl next (false, 0, mask)
    res.1 = false ∧ res.2.1 = 0 ∧ (∀ i : Fin d, i ∈ res.2.2 ↔ i.val ∈ tokens ∨ i ∈ mask) := by
  induction tokens generalizing mask with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.foldl_append, readToken]
    obtain ⟨f, j, hm⟩ := ih (mark mask (clipped d x))
    refine ⟨f, j, ?_⟩
    intro i
    rw [hm i, mem_mark, List.mem_cons]
    tauto

/-- Scan the tokens that follow the unary count, saturating each token at the
carrier bound. A token outside the carrier is ignored. At EOF no incomplete
token is added. The caller already isolated this word from the surrounding record. -/
def carrierMask (d : Nat) (input : Word) : Finset (Fin d) :=
  (input.foldl next (initial d)).2.2

theorem carrierMask_exact (d : Nat) (tokens : List Nat) (i : Fin d) :
    i ∈ carrierMask d (writeList unary tokens) ↔ i.val ∈ tokens := by
  unfold carrierMask writeList
  simp only [List.foldl_append, readHeader]
  simpa only [Finset.notMem_empty, or_false] using (readTokens tokens (∅ : Finset (Fin d))).2.2 i

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

private def testMask (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (mask : Finset (Fin (Fintype.card A))) : Bool :=
  decide (Frame.operationClosed (w := w) (mask.image number.symm))

def closureWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Bool :=
  testMask number w (carrierMask (Fintype.card A) input)

theorem closureWord_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (tokens : List Nat) :
    closureWord number w (writeList unary tokens) =
      decide (Frame.operationClosed (w := w) (RepinKernel.decodeCap number tokens)) := by
  unfold closureWord testMask
  have maskEq : (carrierMask (Fintype.card A) (writeList unary tokens)).image number.symm =
      RepinKernel.decodeCap number tokens := by
    ext a
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i, h, rfl⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa only [RepinKernel.token, Equiv.apply_symm_apply] using (carrierMask_exact _ _ _).mp h
    · intro ha
      refine ⟨number a, (carrierMask_exact _ _ _).mpr ?_, number.symm_apply_apply a⟩
      exact (Finset.mem_filter.mp ha).2
  rw [maskEq]

private abbrev Register (d : Nat) := Scan d × Option Bool
private abbrev Cfg (d : Nat) := Turing.TM2.Cfg (fun _ : Bool => Bool) Unit (Register d)

private def contents (input output : Word) : Bool → Word
  | false => input
  | true => output

@[simp] private theorem update_input (input output next : Word) :
    Function.update (contents input output) false next = contents next output := by
  funext b
  cases b <;> rfl

@[simp] private theorem update_output (input output next : Word) :
    Function.update (contents input output) true next = contents input next := by
  funext b
  cases b <;> rfl

@[simp] private theorem contents_input (input output : Word) : contents input output false = input := rfl
@[simp] private theorem contents_output (input output : Word) : contents input output true = output := rfl

private def program {d : Nat} (test : Finset (Fin d) → Bool) :
    Unit → Turing.TM2.Stmt (fun _ : Bool => Bool) Unit (Register d) := fun _ =>
  pop false (fun state bit => (state.1, bit))
    (branch (fun state => state.2.isSome)
      (load (fun state => (next state.1 (state.2.getD false), none)) (goto fun _ => ()))
      (push true (fun state => test state.1.2.2) (load (fun _ => (initial d, none)) halt)))

private abbrev machine (d : Nat) (test : Finset (Fin d) → Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Register d
  initialState := (initial d, none)
  m := program test

private def ready {d : Nat} (state : Scan d) (input : Word) : Cfg d :=
  ⟨some (), (state, none), contents input []⟩

private def finished (d : Nat) (bit : Bool) : Cfg d :=
  ⟨none, (initial d, none), contents [] [bit]⟩

private theorem run {d : Nat} (test : Finset (Fin d) → Bool) (state : Scan d) (input : Word) :
    OracleDriver.ExactRun (Turing.TM2.step (program test)) (ready state input)
      (finished d (test ((input.foldl next state).2.2))) (input.length + 1) := by
  induction input generalizing state with
  | nil =>
    change Turing.TM2.step (program test) (ready state []) = some (finished d (test state.2.2))
    simp [ready, finished, program]
  | cons bit tail ih =>
    unfold OracleDriver.ExactRun
    rw [List.length_cons, Function.iterate_succ_apply]
    have step : Turing.TM2.step (program test) (ready state (bit :: tail)) =
        some (ready (next state bit) tail) := by
      simp [ready, program]
    change (flip Option.bind (Turing.TM2.step (program test)))^[tail.length + 1]
      (Turing.TM2.step (program test) (ready state (bit :: tail))) = _
    rw [step]
    exact ih _

private theorem init_eq (d : Nat) (test : Finset (Fin d) → Bool) (input : Word) :
    Turing.initList (machine d test) input = ready (initial d) input := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (d : Nat) (test : Finset (Fin d) → Bool) (b : Bool) :
    Turing.haltList (machine d test) [b] = finished d b := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

/-- The finite carrier forms the machine's mask register. Its terminal step
uses the fixed operation table and writes one answer bit. -/
noncomputable def closureRoutine (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    OracleDriver.WordRoutine id decisionBit (closureWord number w) where
  code := {
    tm := machine (Fintype.card A) (testMask number w)
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun input => {
      steps := input.length + 1
      evals_in_steps := by
        change OracleDriver.ExactRun (Turing.TM2.step (program (testMask number w)))
          (Turing.initList (machine (Fintype.card A) (testMask number w)) (input.map id))
          (Turing.haltList (machine (Fintype.card A) (testMask number w)) ([closureWord number w input].map id))
          (input.length + 1)
        simp only [List.map_id_fun, id, init_eq]
        rw [halt_eq _ _ (closureWord number w input)]
        exact run _ _ _
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem closureRoutine_work (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) :
    (closureRoutine number w).work input = input.length + 1 := rfl

end CapClosureKernel

namespace SavedRepin

open ClassPinPreparationWordsSpec FiniteDecisionSpec IrreducibilityQueriesSpec
open LabelKernel (slotLabel recordPinMask recordPinMask_eq capTokens sortedSubtypeKeys)
open RepinKernel (encodedCaps encodedCap encodedOccurrence retainedVars queryProjection token
  evalSingleton singletonReply_exact computeRaw computeRaw_exact)
open FrameEncodingSpec (FrameRecord TableRecord recordOf)

/-- Read the tested variable's saved class once and filter the retained domains. -/
def savedCaps {d : Nat} (saved : PreparedRecord d) (a : Nat) : List (List Nat) :=
  let tested := saved.pin.tested
  let src := slotLabel d (saved.labels[tested]?).join a
  (saved.retained.zip saved.projection.domains).map fun (x, domain) =>
    if tested = x then [a]
    else domain.filter fun b => slotLabel d (saved.labels[x]?).join b == src

/-- Re-express each projected local ordinal in the component's original numbering. -/
def ambientKeyTable (retained : List Nat) (T : TableRecord) : TableRecord :=
  { T with scope := T.scope.map (fun j => (retained[j]?).getD 0) }

def computeRepin {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (saved : PreparedRecord (Fintype.card A)) (a : Nat) : RepinResult :=
  let caps := savedCaps saved a
  let tables := saved.projection.tables
  ⟨⟨saved.retained :: caps, tables.map (ambientKeyTable saved.retained)⟩,
    evalSingleton caps tables, computeRaw number w caps tables⟩

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
variable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)

omit [Fintype A] [LinearOrder A] in
private theorem vars_mem (x : S.Variable) : x ∈ S.vars := by simp [Frame.vars]

private theorem capTokens_eq {x : S.Variable} (C : Finset (S.D x)) :
    capTokens number C = encodedCap number C := by
  unfold capTokens encodedCap
  apply congrArg (List.map (token number ∘ Subtype.val))
  have p : List.Perm ((S.values x).filter fun a => decide (a ∈ C)) (C.sort (· ≤ ·)) := by
    apply (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _) (Finset.sort_nodup _ _)).mpr
    intro a
    simp
  exact p.eq_of_pairwise' ((Finset.pairwise_sort _ _).filter _) (Finset.pairwise_sort _ _)

omit [Fintype A] [LinearOrder A] in
private theorem retainedVars_idx (q : Query S.D) :
    q.retained.sort.map S.vars.idxOf = (retainedVars q).map (fun x => S.vars.idxOf x.val) := by
  rw [← sortedSubtypeKeys q.retained, List.map_map]
  rfl

private theorem savedDomains (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val) :
    (preparedRecord number S r).projection.domains =
      (retainedVars (r.repin a)).map
        (fun x => (S.values x.val).map (fun b => token number b.val)) := rfl

theorem savedCaps_exact (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val) :
    savedCaps (preparedRecord number S r) (token number a.val) =
      encodedCaps number (r.repin a) := by
  let q := r.repin a
  have retained_eq : (preparedRecord number S r).retained =
      (retainedVars q).map (fun x => S.vars.idxOf x.val) := retainedVars_idx S q
  unfold savedCaps
  rw [retained_eq, savedDomains number S r a, List.zip_map', List.map_map]
  change (retainedVars q).map _ = (retainedVars q).map _
  apply List.map_congr_left
  intro x _
  let stored := (preparedRecord number S r).labels
  have agreement (y : S.Variable) : (stored[S.vars.idxOf y]?).join =
      (r.labels y).map (labelSlots number) := by
    change ((S.vars.map (fun v => (r.labels v).map (labelSlots number)))[S.vars.idxOf y]?).join = _
    rw [List.getElem?_map, List.getElem?_idxOf (vars_mem S y)]
    rfl
  have caps := recordPinMask_eq number r.labels stored agreement r.tested x a
  rw [capTokens_eq number S] at caps
  change _ = encodedCap number (pinCaps r.labels r.tested a x)
  rw [← caps]
  unfold recordPinMask
  have domainEq : ((recordOf number S).domains[S.vars.idxOf x.val]?).getD [] =
      (S.values x.val).map (fun b => token number b.val) := by
    change ((S.vars.map (fun y => (S.values y).map
      (fun b => token number b.val)))[S.vars.idxOf x.val]?).getD [] = _
    rw [List.getElem?_map, List.getElem?_idxOf (vars_mem S x.val)]
    rfl
  rw [domainEq]
  rfl

private theorem keyTable_eq (q : Query S.D)
    (T : ExplicitTable (fun x : q.retained => S.D x.val)) :
    ambientKeyTable (q.retained.sort.map S.vars.idxOf) (encodedOccurrence number q T) =
      keyTable number S T := by
  unfold ambientKeyTable encodedOccurrence keyTable tableKey
  simp only [ofLex_toLex, retainedVars_idx S q, List.map_map, TableRecord.mk.injEq]
  refine ⟨?_, rfl⟩
  apply List.map_congr_left
  intro x _
  change ((List.map (fun y => S.vars.idxOf y.val) (retainedVars q))[(retainedVars q).idxOf x]?).getD 0 = _
  rw [List.getElem?_map, List.getElem?_idxOf (show x ∈ retainedVars q by simp [retainedVars])]
  rfl

theorem computeRepin_exact (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val) :
    computeRepin number w (preparedRecord number S r) (token number a.val) =
      repinResult number S r a := by
  let q := r.repin a
  have tablesEq : (preparedRecord number S r).projection.tables =
      (recordOf number (queryProjection q)).tables := rfl
  simp only [computeRepin, repinResult, savedCaps_exact number S r a, tablesEq, RepinResult.mk.injEq]
  refine ⟨?_, singletonReply_exact number q (fun _ => false), computeRaw_exact number q⟩
  change FrameRecord.mk _ _ = FrameRecord.mk _ _
  rw [FrameRecord.mk.injEq]
  refine ⟨rfl, ?_⟩
  change (q.tables.map (encodedOccurrence number q)).map
    (ambientKeyTable (q.retained.sort.map S.vars.idxOf)) = q.tables.map (keyTable number S)
  rw [List.map_map]
  exact List.map_congr_left (fun T _ => keyTable_eq number S q T)

/-- List the original domain tokens at the tested position. It is read from
the saved projection, before any repin changes a cap. -/
def testedValues {d : Nat} (saved : PreparedRecord d) : List Nat :=
  ((saved.retained.idxOf? saved.pin.tested).bind fun i => saved.projection.domains[i]?).getD []

theorem testedValues_exact (r : FailedPin S.D (Fintype.card A)) :
    testedValues (preparedRecord number S r) =
      (S.values r.tested.val).map (fun a => token number a.val) := by
  let q := r.repin r.value
  let x : q.retained := r.tested
  have retained_eq : (preparedRecord number S r).retained =
      (retainedVars q).map (fun y => S.vars.idxOf y.val) := retainedVars_idx S q
  unfold testedValues
  rw [retained_eq, savedDomains number S r r.value]
  change
    ((((retainedVars q).map (fun y => S.vars.idxOf y.val)).idxOf? (S.vars.idxOf x.val)).bind
      fun i => ((retainedVars q).map (fun y => (S.values y.val).map
        (fun a => token number a.val)))[i]?).getD [] = _
  rw [LabelKernel.idxOf?_map_injective (fun y : q.retained => S.vars.idxOf y.val)
    ((varIndex_injective S).comp Subtype.val_injective)]
  cases h : (retainedVars q).idxOf? x with
  | none => exact ((List.idxOf?_eq_none_iff.mp h) (by simp [retainedVars])).elim
  | some i =>
    obtain ⟨hi, hx, _⟩ := List.idxOf?_eq_some_iff.mp h
    simp only [Option.bind_some, List.getElem?_map, List.getElem?_eq_getElem hi, hx]
    rfl

end SavedRepin


namespace CapSummary

open TimeModelSpec (Word unary readUnary)
open OracleDriver (ExactRun)
open Turing TM2.Stmt

private def invalid : Word := [false, false]

private def summarize : Nat → Bool → Word → Word
  | 0, all, [] => [true, all]
  | 0, _, _ :: _ => invalid
  | _ + 1, _, [] => invalid
  | n + 1, _, false :: input => summarize n false input
  | n + 1, all, true :: false :: input =>
    match readUnary input with
    | none => invalid
    | some (_, rest) => summarize n all rest
  | _ + 1, _, true :: _ => invalid

/-- Returns the singleton-only flag and, when that flag holds, the
nonemptiness flag for the caps. Input uses the counted unary cap-list format. -/
def capStatus (input : Word) : Word :=
  match readUnary input with
  | none => invalid
  | some (n, rest) => summarize n true rest

private theorem readUnary_unary (n : Nat) (rest : Word) :
    readUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readUnary (true :: (unary n ++ rest)) = _
    simp only [TimeModelSpec.readUnary, ih, Option.map_some]

open FrameEncodingSpec (writeList)

private theorem summarize_written (caps : List (List Nat)) (all : Bool) :
    summarize caps.length all (caps.flatMap (writeList unary)) =
      [caps.all (fun cap => decide (cap.length ≤ 1)),
       caps.all (fun cap => decide (cap.length ≤ 1)) &&
         all && caps.all (fun cap => !cap.isEmpty)] := by
  induction caps generalizing all with
  | nil => simp [summarize]
  | cons cap caps ih =>
    rw [List.flatMap_cons]
    cases cap with
    | nil =>
      change summarize (caps.length + 1) all (false :: caps.flatMap (writeList unary)) = _
      rw [summarize, ih]
      simp
    | cons v cap =>
      cases cap with
      | nil =>
        rw [show writeList unary [v] = true :: false :: unary v by
          simp [writeList, unary]]
        change summarize (caps.length + 1) all
          (true :: false :: (unary v ++ caps.flatMap (writeList unary))) = _
        rw [summarize, readUnary_unary]
        change summarize caps.length all (caps.flatMap (writeList unary)) = _
        rw [ih]
        simp
      | cons z cap =>
        change invalid = _
        simp [invalid]

/-- The first bit is exact on every encoded cap list. The second is the
domain test in the singleton branch. -/
theorem capStatus_exact (caps : List (List Nat)) :
    capStatus (writeList (writeList unary) caps) =
      [caps.all (fun cap => decide (cap.length ≤ 1)),
       caps.all (fun cap => decide (cap.length ≤ 1)) &&
         caps.all (fun cap => !cap.isEmpty)] := by
  rw [capStatus, writeList, readUnary_unary]
  change summarize caps.length true (caps.flatMap (writeList unary)) = _
  rw [summarize_written]
  simp

private inductive Stack | input | counter | output
  deriving DecidableEq

private inductive Phase
  | count | cap (all : Bool) | check (all : Bool) | value (all : Bool)
  | clearCounter | clearInput
  deriving DecidableEq, Fintype

private instance : Fintype Stack :=
  ⟨{.input, .counter, .output}, fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def emit (first second : Bool) : Stmt :=
  push .output (fun _ => second) (push .output (fun _ => first) (load (fun _ => none) halt))
private def bit (s : Option Bool) : Bool := s.getD false
private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)

private def program : Phase → Stmt
  | .count => popBit .input
    (branch bit (push .counter (fun _ => true) (jump .count)) (jump (.cap true)))
    (jump .clearCounter)
  | .cap all => popBit .counter
    (popBit .input (branch bit (jump (.check all)) (jump (.cap false))) (jump .clearCounter))
    (popBit .input (jump .clearInput) (emit true all))
  | .check all => popBit .input
    (branch bit (jump .clearCounter) (jump (.value all))) (jump .clearCounter)
  | .value all => popBit .input (branch bit (jump (.value all)) (jump (.cap all)))
    (jump .clearCounter)
  | .clearCounter => popBit .counter (jump .clearCounter) (jump .clearInput)
  | .clearInput => popBit .input (jump .clearInput) (emit false false)

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .count
  σ := Option Bool
  initialState := none
  m := program

private def words (input counter output : Word) : Stack → Word
  | .input => input
  | .counter => counter
  | .output => output

@[simp] private theorem update_input (i c o x : Word) :
    Function.update (words i c o) Stack.input x = words x c o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_counter (i c o x : Word) :
    Function.update (words i c o) Stack.counter x = words i x o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_output (i c o x : Word) :
    Function.update (words i c o) Stack.output x = words i c x := by
  funext j
  cases j <;> rfl

private def cfg (phase : Option Phase) (input counter output : Word) : machine.Cfg :=
  ⟨phase, none, words input counter output⟩

private abbrev running (phase : Phase) (input : Word) (n : Nat) :=
  cfg (some phase) input (List.replicate n true) []
private abbrev stopped := cfg none [] []

private def Within (a b : machine.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun machine.step a b ticks

private theorem one {a b : machine.Cfg} (step : machine.step a = some b) :
    Within a b 1 :=
  ⟨1, le_rfl, OracleDriver.ExactRun.one step⟩

private theorem widen {a b : machine.Cfg} {n m : Nat}
    (run : Within a b n) (bound : n ≤ m) : Within a b m := by
  obtain ⟨ticks, time, run⟩ := run
  exact ⟨ticks, time.trans bound, run⟩

private theorem join {a b c : machine.Cfg} {n m l : Nat}
    (left : Within a b n) (right : Within b c m) (bound : n + m ≤ l) :
    Within a c l := by
  obtain ⟨n', hn, left⟩ := left
  obtain ⟨m', hm, right⟩ := right
  exact ⟨n' + m', by omega, OracleDriver.ExactRun.append left right⟩

private theorem next {a b c : machine.Cfg} {m n : Nat}
    (step : machine.step a = some b) (rest : Within b c m) (bound : 1 + m ≤ n) :
    Within a c n := join (one step) rest bound

local macro "cap_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, popBit,
    bit, emit, words, List.replicate_succ, invalid] <;> rfl)

private theorem clearInput (input : Word) :
    Within (running .clearInput input 0) (stopped invalid) (input.length + 1) := by
  induction input with
  | nil => exact one (by cap_step)
  | cons b input ih => exact next (by cap_step) ih (by simp; omega)

private theorem clearCounter (input : Word) (n : Nat) :
    Within (running .clearCounter input n) (stopped invalid) (input.length + n + 2) := by
  induction n with
  | zero => exact next (by cap_step) (clearInput input) (by omega)
  | succ n ih => exact next (by cap_step) ih (by omega)

private theorem value (input : Word) (n : Nat) (all : Bool) :
    match readUnary input with
    | none => Within (running (.value all) input n) (stopped invalid) (input.length + n + 3)
    | some (_, rest) =>
      rest.length < input.length ∧
      Within (running (.value all) input n) (running (.cap all) rest n)
        (input.length - rest.length) := by
  induction input with
  | nil => exact next (by cap_step) (clearCounter [] n) (by simp; omega)
  | cons b input ih =>
    cases b with
    | false =>
      change input.length < (false :: input).length ∧
        Within (running (.value all) (false :: input) n) (running (.cap all) input n)
          ((false :: input).length - input.length)
      have step : machine.step (running (.value all) (false :: input) n) =
          some (running (.cap all) input n) := by cap_step
      exact ⟨by simp, widen (one step) (by simp)⟩
    | true =>
      cases result : readUnary input with
      | none =>
        simp only [result, TimeModelSpec.readUnary, Option.map_none] at ih ⊢
        exact next (by cap_step) ih (by simp; omega)
      | some r =>
        obtain ⟨v, rest⟩ := r
        simp only [result, TimeModelSpec.readUnary, Option.map_some] at ih ⊢
        exact ⟨by simp; omega, next (by cap_step) ih.2 (by simp; omega)⟩

private theorem caps (n : Nat) (all : Bool) (input : Word) :
    Within (running (.cap all) input n) (stopped (summarize n all input))
      (2 * input.length + n + 4) := by
  induction n generalizing all input with
  | zero =>
    cases input with
    | nil => exact widen (one (by cap_step)) (by simp)
    | cons b input => exact next (by cap_step) (clearInput input) (by simp; omega)
  | succ n ih =>
    cases input with
    | nil => exact next (by cap_step) (clearCounter [] n) (by simp; omega)
    | cons b input =>
      cases b with
      | false => exact next (by cap_step) (ih false input) (by simp; omega)
      | true =>
        cases input with
        | nil =>
          change Within _ (stopped invalid) _
          exact next (by cap_step)
            (next (m := ([] : Word).length + n + 2) (n := ([] : Word).length + n + 3)
              (by cap_step) (clearCounter [] n) (by omega)) (by simp; omega)
        | cons b input =>
          cases b with
          | true =>
            change Within _ (stopped invalid) _
            exact next (by cap_step)
              (next (n := input.length + n + 3)
                (by cap_step) (clearCounter input n) (by omega)) (by simp; omega)
          | false =>
            have entered : Within (running (.cap all) (true :: false :: input) (n + 1))
                (running (.value all) input n) 2 :=
              next (by cap_step) (one (by cap_step)) (by decide)
            have scan := value input n all
            cases result : readUnary input with
            | none =>
              simp only [result] at scan
              rw [summarize, result]
              exact join entered scan (by simp; omega)
            | some r =>
              obtain ⟨v, rest⟩ := r
              simp only [result] at scan
              rw [summarize, result]
              exact join entered (join (l := 2 * input.length + n + 4) scan.2 (ih all rest) (by
                have := scan.1
                omega)) (by simp; omega)

private theorem count (input : Word) (n : Nat) :
    Within (running .count input n)
      (stopped (match readUnary input with
        | none => invalid
        | some (k, tail) => summarize (k + n) true tail))
      (3 * input.length + n + 5) := by
  induction input generalizing n with
  | nil => exact next (by cap_step) (clearCounter [] n) (by simp; omega)
  | cons b input ih =>
    cases b with
    | false =>
      change Within _ (stopped (summarize (0 + n) true input)) _
      rw [Nat.zero_add]
      exact next (by cap_step) (caps n true input) (by simp; omega)
    | true =>
      have rest := ih (n + 1)
      cases read : readUnary input with
      | none =>
        simp only [read, TimeModelSpec.readUnary, Option.map_none] at rest ⊢
        exact next (by cap_step) rest (by simp; omega)
      | some v =>
        obtain ⟨k, tail⟩ := v
        simp only [read, TimeModelSpec.readUnary, Option.map_some] at rest ⊢
        rw [show k + 1 + n = k + (n + 1) by omega]
        exact next (by cap_step) rest (by simp; omega)

private theorem init_eq (input : Word) :
    initList machine input = running .count input 0 := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem halt_eq (output : Word) :
    haltList machine output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (capStatus input)) (3 * input.length + 5) := by
  rw [init_eq, halt_eq]
  simpa [capStatus] using count input 0

/-- Native scanner. Counting, skipping unary value tokens and clearing
registers on malformed inputs are charged to its linear bound. -/
noncomputable def routine : OracleDriver.WordRoutine id id capStatus where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 5
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
          using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem routine_work (input : Word) : routine.work input ≤ 3 * input.length + 5 :=
  (Classical.choose_spec (runs input)).1

section Query

open FiniteDecisionSpec (Frame)
open IrreducibilityQueriesSpec (Query)


variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

theorem capStatus_query (S : Frame.{u,0} w) (number : A ≃ Fin (Fintype.card A)) (q : Query S.D) :
    let caps := ((Finset.univ : Finset q.retained).sort.map fun x =>
      (q.caps x).sort.map fun a => (number a.val).val)
    capStatus (writeList (writeList unary) caps) =
      [decide q.singletonOnly, decide q.singletonOnly && decide (∀ x, (q.caps x).Nonempty)] := by
  dsimp only
  rw [capStatus_exact]
  suffices hs :
    (((Finset.univ : Finset q.retained).sort.map fun x =>
      (q.caps x).sort.map fun a => (number a.val).val).all fun cap => decide (cap.length ≤ 1)) =
      decide q.singletonOnly by
    rw [hs]
    congr 1
    apply congrArg List.singleton
    apply congrArg (fun b => decide q.singletonOnly && b)
    apply Bool.eq_iff_iff.mpr
    simp [List.all_map, List.all_eq_true, Finset.mem_sort, List.isEmpty_eq_false_iff,
      ← List.length_eq_zero_iff, Finset.length_sort, Finset.nonempty_iff_ne_empty]
  apply Bool.eq_iff_iff.mpr
  simp [List.all_map, List.all_eq_true, Finset.mem_sort, Query.singletonOnly]

end Query

end CapSummary

namespace IndexedField

open TimeModelSpec (Word unary readUnary separatePair optionalPair)
open OracleDriver (ExactRun)
open Turing TM2.Stmt

/-- Read one field of the tagged, self-delimiting word format. -/
def readTagged : Word → Option (Word × Word)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (readTagged rest).map fun (key, tail) => (b :: key, tail)
  | [] => none
  | [true] => none

/-- Select one field and retain the suffix immediately following that field. -/
def select : Nat → Word → Option (Word × Word)
  | 0, input => readTagged input
  | n + 1, input => (readTagged input).bind fun (_, rest) => select n rest

def indexedField (input : Word) : Option (Word × Word) :=
  (readUnary input).bind fun (n, tail) => select n tail

def fieldsWord (fields : List Word) : Word :=
  fields.flatMap fun f => separatePair (f, [])

def argument (n : Nat) (fields : List Word) : Word :=
  unary n ++ fieldsWord fields

private theorem unary_exact (n : Nat) (rest : Word) :
    readUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readUnary (true :: (unary n ++ rest)) = _
    simp only [TimeModelSpec.readUnary, ih, Option.map_some]

private theorem separate_nil (rest : Word) : separatePair ([], rest) = false :: rest := rfl

private theorem separate_cons (b : Bool) (key rest : Word) :
    separatePair (b :: key, rest) = true :: b :: separatePair (key, rest) := rfl

private theorem separate_append (key rest : Word) :
    separatePair (key, []) ++ rest = separatePair (key, rest) := by
  induction key with
  | nil => rfl
  | cons b key ih => simpa only [separate_cons, List.cons_append, List.cons.injEq,
      true_and] using ih

theorem readTagged_exact (key rest : Word) :
    readTagged (separatePair (key, rest)) = some (key, rest) := by
  induction key with
  | nil => rfl
  | cons b key ih => simp [readTagged, ih]

/-- Valid encodings return exactly the indexed field and all later fields.
Out-of-range ordinals are rejected. -/
theorem indexedField_exact (n : Nat) (fields : List Word) :
    indexedField (argument n fields) =
      (fields[n]?).map fun field => (field, fieldsWord (fields.drop (n + 1))) := by
  rw [indexedField, argument, unary_exact]
  change select n (fieldsWord fields) = _
  induction n generalizing fields with
  | zero =>
    cases fields with
    | nil => rfl
    | cons field fields =>
      simp only [fieldsWord, List.flatMap_cons, separate_append, select, readTagged_exact]
      rfl
  | succ n ih =>
    cases fields with
    | nil => rfl
    | cons field fields =>
      change ((readTagged (separatePair (field, []) ++ fieldsWord fields)).bind
        fun (_, rest) => select n rest) = _
      rw [separate_append, readTagged_exact]
      exact ih fields

private theorem readTagged_sound {input key tail : Word}
    (h : readTagged input = some (key, tail)) : separatePair (key, tail) = input := by
  induction input using readTagged.induct generalizing key tail with
  | case1 rest =>
    change some ([], rest) = some (key, tail) at h
    cases h
    rfl
  | case2 b rest ih =>
    cases r : readTagged rest with
    | none => simp [readTagged, r] at h
    | some pair =>
      obtain ⟨k, suffix⟩ := pair
      simp only [readTagged, r, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [separate_cons, ih r]
  | case3 => simp [readTagged] at h
  | case4 => simp [readTagged] at h

private theorem separate_ge_suffix (key suffix : Word) :
    suffix.length ≤ (separatePair (key, suffix)).length := by
  induction key with
  | nil => simp
  | cons b key ih =>
    simp only [separate_cons, List.length_cons]
    omega

private theorem select_length {n : Nat} {input key suffix : Word}
    (h : select n input = some (key, suffix)) :
    (separatePair (key, suffix)).length ≤ input.length := by
  induction n generalizing input with
  | zero =>
    rw [readTagged_sound h]
  | succ n ih =>
    cases r : readTagged input with
    | none => simp [select, r] at h
    | some pair =>
      obtain ⟨first, tail⟩ := pair
      rw [← readTagged_sound r]
      exact (ih (by simpa [select, r] using h)).trans (separate_ge_suffix first tail)

private theorem unary_tail_length {input : Word} {k : Nat} {tail : Word}
    (h : readUnary input = some (k, tail)) : tail.length ≤ input.length := by
  induction input generalizing k with
  | nil => simp [TimeModelSpec.readUnary] at h
  | cons b input ih =>
    cases b with
    | false =>
      simp [TimeModelSpec.readUnary] at h
      obtain ⟨_, rfl⟩ := h
      simp
    | true =>
      cases r : readUnary input with
      | none => simp [TimeModelSpec.readUnary, r] at h
      | some pair =>
        obtain ⟨n, rest⟩ := pair
        simp [TimeModelSpec.readUnary, r] at h
        obtain ⟨_, rfl⟩ := h
        exact (ih r).trans (by simp)

theorem output_length (input : Word) :
    (optionalPair (indexedField input)).length ≤ input.length + 1 := by
  cases r : readUnary input with
  | none => simp [indexedField, r, TimeModelSpec.optionalPair]
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    cases s : select n tail with
    | none => simp [indexedField, r, s, TimeModelSpec.optionalPair]
    | some pair =>
      obtain ⟨key, suffix⟩ := pair
      simpa [indexedField, r, s, TimeModelSpec.optionalPair] using
        Nat.add_le_add_right ((select_length s).trans (unary_tail_length r)) 1

private inductive Stack | input | count | buffer | output
  deriving DecidableEq

private inductive Phase
  | index | choose | skip | takeField | suffix | restore | clearCount | clearBuffer
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .count, .buffer, .output}, fun x => by cases x <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.index, .choose, .skip, .takeField, .suffix, .restore, .clearCount, .clearBuffer},
    fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false
private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)

private def program : Phase → Stmt
  | .index => popBit .input
    (branch bit (push .count (fun _ => true) (jump .index)) (jump .choose))
    (jump .clearCount)
  | .choose => popBit .count (jump .skip) (jump .takeField)
  | .skip => popBit .input
    (branch bit (popBit .input (jump .skip) (jump .clearCount)) (jump .choose))
    (jump .clearCount)
  | .takeField => popBit .input
    (branch bit
      (popBit .input (push .buffer (fun _ => true) (push .buffer bit (jump .takeField)))
        (jump .clearBuffer))
      (push .buffer (fun _ => false) (jump .suffix)))
    (jump .clearBuffer)
  | .suffix => popBit .input (push .buffer bit (jump .suffix)) (jump .restore)
  | .restore => popBit .buffer (push .output bit (jump .restore)) (push .output (fun _ => true) finish)
  | .clearCount => popBit .count (jump .clearCount) (jump .clearBuffer)
  | .clearBuffer => popBit .buffer (jump .clearBuffer) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .index
  σ := Option Bool
  initialState := none
  m := program

private def words (input count buffer output : Word) : Stack → Word
  | .input => input
  | .count => count
  | .buffer => buffer
  | .output => output

@[simp] private theorem update_input (i n b o x : Word) :
    Function.update (words i n b o) Stack.input x = words x n b o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_count (i n b o x : Word) :
    Function.update (words i n b o) Stack.count x = words i x b o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_buffer (i n b o x : Word) :
    Function.update (words i n b o) Stack.buffer x = words i n x o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_output (i n b o x : Word) :
    Function.update (words i n b o) Stack.output x = words i n b x := by
  funext j
  cases j <;> rfl

private def cfg (phase : Option Phase) (input count buffer output : Word) : machine.Cfg :=
  ⟨phase, none, words input count buffer output⟩

private abbrev running (phase : Phase) (input : Word) (n : Nat) (buffer : Word) :=
  cfg (some phase) input (List.replicate n true) buffer []
private abbrev stopped := cfg none [] [] []

private def Within (a b : machine.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun machine.step a b ticks

private theorem one {a b : machine.Cfg} (step : machine.step a = some b) :
    Within a b 1 :=
  ⟨1, le_rfl, OracleDriver.ExactRun.one step⟩

private theorem widen {a b : machine.Cfg} {n m : Nat}
    (run : Within a b n) (bound : n ≤ m) : Within a b m := by
  obtain ⟨ticks, time, run⟩ := run
  exact ⟨ticks, time.trans bound, run⟩

private theorem join {a b c : machine.Cfg} {n m l : Nat}
    (left : Within a b n) (right : Within b c m) (bound : n + m ≤ l) :
    Within a c l := by
  obtain ⟨n', hn, left⟩ := left
  obtain ⟨m', hm, right⟩ := right
  exact ⟨n' + m', by omega, OracleDriver.ExactRun.append left right⟩

private theorem next {a b c : machine.Cfg} {m n : Nat}
    (step : machine.step a = some b) (rest : Within b c m) (bound : 1 + m ≤ n) :
    Within a c n := join (one step) rest bound

local macro "indexed_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, popBit,
    bit, finish, words, List.replicate_succ] <;> rfl)

private theorem clearBuffer (buffer : Word) :
    Within (running .clearBuffer [] 0 buffer) (stopped []) (buffer.length + 1) := by
  induction buffer with
  | nil => exact one (by indexed_step)
  | cons b buffer ih => exact next (by indexed_step) ih (by simp; omega)

private theorem clearCount (n : Nat) :
    Within (running .clearCount [] n []) (stopped []) (n + 2) := by
  induction n with
  | zero => exact next (by indexed_step) (clearBuffer []) (by simp)
  | succ n ih => exact next (by indexed_step) ih (by omega)

private theorem restore (buffer output : Word) :
    Within (cfg (some .restore) [] [] buffer output) (stopped (true :: (buffer.reverse ++ output)))
      (buffer.length + 1) := by
  induction buffer generalizing output with
  | nil => exact one (by indexed_step)
  | cons b buffer ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact next (by indexed_step) (ih (b :: output)) (by simp; omega)

private theorem suffix (input buffer : Word) :
    Within (running .suffix input 0 buffer) (stopped (true :: (buffer.reverse ++ input)))
      (2 * input.length + buffer.length + 2) := by
  induction input generalizing buffer with
  | nil =>
    simpa using next (by indexed_step :
      machine.step (running .suffix [] 0 buffer) = some (cfg (some .restore) [] [] buffer []))
        (restore buffer []) (by omega)
  | cons b input ih =>
    rw [show buffer.reverse ++ b :: input = (b :: buffer).reverse ++ input by
        simp [List.reverse_cons, List.append_assoc]]
    exact next (by indexed_step) (ih (b :: buffer)) (by simp; omega)

private theorem takeField (input buffer : Word) :
    Within (running .takeField input 0 buffer)
      (stopped (match readTagged input with
        | none => []
        | some (key, tail) => true :: (buffer.reverse ++ separatePair (key, tail))))
      (2 * input.length + buffer.length + 3) := by
  induction input using readTagged.induct generalizing buffer with
  | case1 rest =>
    change Within _ (stopped (true :: (buffer.reverse ++ false :: rest))) _
    rw [show buffer.reverse ++ false :: rest = (false :: buffer).reverse ++ rest by
      simp [List.reverse_cons, List.append_assoc]]
    exact next (by indexed_step) (suffix rest (false :: buffer)) (by simp; omega)
  | case2 b rest ih =>
    have nextRun := ih (b :: true :: buffer)
    cases hp : readTagged rest with
    | none =>
      simp only [readTagged, hp, Option.map_none] at nextRun ⊢
      exact next (by indexed_step) nextRun (by simp; omega)
    | some data =>
      obtain ⟨key, tail⟩ := data
      simp only [readTagged, hp, Option.map_some, separate_cons] at nextRun ⊢
      rw [show buffer.reverse ++ true :: b :: separatePair (key, tail) =
        (b :: true :: buffer).reverse ++ separatePair (key, tail) by
          simp [List.reverse_cons, List.append_assoc]]
      exact next (by indexed_step) nextRun (by simp; omega)
  | case3 =>
    exact next (by indexed_step) (clearBuffer buffer) (by simp; omega)
  | case4 =>
    exact next (by indexed_step) (clearBuffer buffer) (by simp; omega)

private theorem skip (input : Word) (n : Nat) :
    match readTagged input with
    | none => Within (running .skip input n []) (stopped []) (input.length + n + 3)
    | some (_, rest) =>
      rest.length < input.length ∧
      Within (running .skip input n []) (running .choose rest n [])
        (input.length - rest.length) := by
  induction input using readTagged.induct with
  | case1 rest =>
    change rest.length < (false :: rest).length ∧
      Within (running .skip (false :: rest) n []) (running .choose rest n [])
        ((false :: rest).length - rest.length)
    have step : machine.step (running .skip (false :: rest) n []) =
        some (running .choose rest n []) := by indexed_step
    exact ⟨by simp, widen (one step) (by simp)⟩
  | case2 b rest ih =>
    cases hp : readTagged rest with
    | none =>
      simp only [readTagged, hp, Option.map_none] at ih ⊢
      exact next (by indexed_step) ih (by simp; omega)
    | some data =>
      obtain ⟨key, tail⟩ := data
      simp only [readTagged, hp, Option.map_some] at ih ⊢
      exact ⟨by simp; omega, next (by indexed_step) ih.2 (by simp; omega)⟩
  | case3 =>
    exact next (by indexed_step) (clearCount n) (by simp; omega)
  | case4 =>
    exact next (by indexed_step) (clearCount n) (by simp; omega)

private theorem choose (n : Nat) (input : Word) :
    Within (running .choose input n []) (stopped (optionalPair (select n input)))
      (2 * input.length + n + 4) := by
  induction n generalizing input with
  | zero =>
    have tail := takeField input []
    have hd : (match readTagged input with
          | none => []
          | some (key, tail) => true :: ([].reverse ++ separatePair (key, tail))) =
        optionalPair (readTagged input) := by
      cases h : readTagged input with
      | none => rfl
      | some d =>
        obtain ⟨k, s⟩ := d
        rfl
    rw [hd] at tail
    exact next (by indexed_step) tail (by simp; omega)
  | succ n ih =>
    have hs := skip input n
    cases hp : readTagged input with
    | none =>
      simp only [hp] at hs
      simp [select, hp, optionalPair]
      exact next (by indexed_step) hs (by omega)
    | some data =>
      obtain ⟨key, rest⟩ := data
      simp only [hp] at hs
      simp [select, hp]
      exact next (by indexed_step)
        (join (l := 2 * input.length + n + 4) hs.2 (ih rest) (by have := hs.1; omega))
        (by omega)

private theorem index (input : Word) (n : Nat) :
    Within (running .index input n [])
      (stopped (optionalPair ((readUnary input).bind fun (k, tail) => select (k + n) tail)))
      (3 * input.length + n + 5) := by
  induction input generalizing n with
  | nil => exact next (by indexed_step) (clearCount n) (by simp; omega)
  | cons b input ih =>
    cases b with
    | false =>
      change Within _ (stopped (optionalPair (select (0 + n) input))) _
      rw [Nat.zero_add]
      exact next (by indexed_step) (choose n input) (by simp; omega)
    | true =>
      have rest := ih (n + 1)
      cases read : readUnary input with
      | none =>
        simp only [read, TimeModelSpec.readUnary, Option.map_none] at rest ⊢
        exact next (by indexed_step) rest (by simp; omega)
      | some v =>
        obtain ⟨k, tail⟩ := v
        simp [read, TimeModelSpec.readUnary] at rest ⊢
        rw [show k + 1 + n = k + (n + 1) by omega]
        exact next (by indexed_step) rest (by omega)

private theorem init_eq (input : Word) :
    initList machine input = running .index input 0 [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem halt_eq (output : Word) :
    haltList machine output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (optionalPair (indexedField input)))
      (3 * input.length + 5) := by
  rw [init_eq, halt_eq]
  simpa [indexedField] using index input 0

/-- All scans and cleanup use linear actual work on arbitrary words. -/
noncomputable def routine : OracleDriver.WordRoutine id optionalPair indexedField where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 3 * Polynomial.X + 5
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
          using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem routine_work (input : Word) : routine.work input ≤ 3 * input.length + 5 :=
  (Classical.choose_spec (runs input)).1

end IndexedField

namespace WordLengths

open FrameEncodingSpec (writeTable)

private theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

theorem flatMap_length_le {X Y : Type*} (xs : List X) (f : X → List Y) (width : Nat)
    (h : ∀ x ∈ xs, (f x).length ≤ width) : (xs.flatMap f).length ≤ xs.length * width := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy])) |>.trans (by omega)

theorem writeList_length_le {X : Type*} (xs : List X) (write : X → Word) (width : Nat)
    (h : ∀ x ∈ xs, (write x).length ≤ width) :
    (writeList write xs).length ≤ xs.length + 1 + xs.length * width := by
  simp only [writeList, List.length_append, unary_length]
  exact Nat.add_le_add_left (flatMap_length_le xs write width h) _

theorem count_le_length {X : Type*} (xs : List X) (write : X → Word) :
    xs.length ≤ (writeList write xs).length := by
  simp only [writeList, List.length_append, unary_length]
  omega

theorem field_le_length {X : Type*} (xs : List X) (write : X → Word) {x : X} (hx : x ∈ xs) :
    (write x).length ≤ (writeList write xs).length := by
  have h : (write x).length ≤ (xs.flatMap write).length := by
    induction xs with
    | nil => simp at hx
    | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hm
      · simp
      · simpa only [List.flatMap_cons, List.length_append] using
          (ih hm).trans (Nat.le_add_left ..)
  simp only [writeList, List.length_append]
  exact h.trans (Nat.le_add_left ..)

/-- Bounds the number of entries and every unary token in a list. -/
def ListFits (b : Nat) (tokens : List Nat) : Prop :=
  tokens.length ≤ b ∧ ∀ a ∈ tokens, a ≤ b

structure TableFits (b : Nat) (T : TableRecord) : Prop where
  scope : ListFits b T.scope
  rowCount : T.rows.length ≤ b
  rows : ∀ r ∈ T.rows, ListFits b r

structure FrameFits (b : Nat) (R : FrameRecord) : Prop where
  variableCount : R.domains.length ≤ b
  domains : ∀ d ∈ R.domains, ListFits b d
  tableCount : R.tables.length ≤ b
  tables : ∀ T ∈ R.tables, TableFits b T

theorem listFits_of_length {xs : List Nat} {b : Nat} (h : (writeList unary xs).length ≤ b) :
    ListFits b xs := by
  refine ⟨(count_le_length xs unary).trans h, ?_⟩
  intro x hx
  have p := (field_le_length xs unary hx).trans h
  simp only [unary_length] at p
  omega

theorem frameFits_of_length (R : FrameRecord) {b : Nat} (h : (writeRecord R).length ≤ b) :
    FrameFits b R := by
  simp only [writeRecord, List.length_append] at h
  have hd : (writeList (writeList unary) R.domains).length ≤ b :=
    (Nat.le_add_right _ (writeList writeTable R.tables).length).trans h
  have ht : (writeList writeTable R.tables).length ≤ b :=
    (Nat.le_add_left _ (writeList (writeList unary) R.domains).length).trans h
  refine ⟨(count_le_length R.domains _).trans hd,
    fun d hm => listFits_of_length ((field_le_length R.domains _ hm).trans hd),
    (count_le_length R.tables _).trans ht, ?_⟩
  intro T hm
  have p := (field_le_length R.tables writeTable hm).trans ht
  simp only [writeTable, List.length_append] at p
  have scopeBound : (writeList unary T.scope).length ≤ b :=
    (Nat.le_add_right _ (writeList (writeList unary) T.rows).length).trans p
  have rowBound : (writeList (writeList unary) T.rows).length ≤ b :=
    (Nat.le_add_left _ (writeList unary T.scope).length).trans p
  exact ⟨listFits_of_length scopeBound, (count_le_length T.rows _).trans rowBound,
    fun r hr => listFits_of_length ((field_le_length T.rows _ hr).trans rowBound)⟩

theorem listFits_length {xs : List Nat} {b : Nat} (h : ListFits b xs) :
    (writeList unary xs).length ≤ (b + 1) ^ 2 := by
  have p := writeList_length_le xs unary (b + 1) fun a ha => by
    simpa only [unary_length] using Nat.succ_le_succ (h.2 a ha)
  apply p.trans
  calc
    xs.length + 1 + xs.length * (b + 1) ≤ b + 1 + b * (b + 1) :=
      Nat.add_le_add (Nat.succ_le_succ h.1) (Nat.mul_le_mul_right _ h.1)
    _ = (b + 1) ^ 2 := by ring

theorem nestedList_length {xs : List (List Nat)} {b : Nat}
    (h : xs.length ≤ b) (entries : ∀ x ∈ xs, ListFits b x) :
    (writeList (writeList unary) xs).length ≤ (b + 1) ^ 3 := by
  apply (writeList_length_le xs _ _ fun x hx => listFits_length (entries x hx)).trans
  calc
    xs.length + 1 + xs.length * (b + 1) ^ 2 ≤ b + 1 + b * (b + 1) ^ 2 :=
      Nat.add_le_add (Nat.succ_le_succ h) (Nat.mul_le_mul_right _ h)
    _ ≤ (b + 1) ^ 2 + b * (b + 1) ^ 2 := by
      rw [pow_two]
      exact Nat.add_le_add_right (Nat.le_mul_self _) _
    _ = (b + 1) ^ 3 := by ring

theorem tableFits_length {T : TableRecord} {b : Nat} (h : TableFits b T) :
    (writeTable T).length ≤ 2 * (b + 1) ^ 3 := by
  simp only [writeTable, List.length_append]
  apply (Nat.add_le_add (listFits_length h.scope)
    (nestedList_length h.rowCount h.rows)).trans
  have hpow : (b + 1) ^ 2 ≤ (b + 1) ^ 3 :=
    Nat.pow_le_pow_right (by omega) (by decide)
  omega

theorem frameFits_length {R : FrameRecord} {b : Nat} (h : FrameFits b R) :
    (writeRecord R).length ≤ 3 * (b + 1) ^ 4 := by
  simp only [writeRecord, List.length_append]
  have left := nestedList_length h.variableCount h.domains
  have right := writeList_length_le R.tables writeTable _ (fun T hT => tableFits_length (h.tables T hT))
  have pow3 : b + 1 ≤ (b + 1) ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (n := b + 1) (by omega) (show 1 ≤ 3 by decide)
  apply (Nat.add_le_add left right).trans
  calc
    (b + 1) ^ 3 + (R.tables.length + 1 + R.tables.length * (2 * (b + 1) ^ 3))
        ≤ (b + 1) ^ 3 + ((b + 1) ^ 3 + b * (2 * (b + 1) ^ 3)) := by
      exact Nat.add_le_add_left (Nat.add_le_add
        ((Nat.succ_le_succ h.tableCount).trans pow3)
        (Nat.mul_le_mul_right _ h.tableCount)) _
    _ = 2 * (b + 1) ^ 4 := by ring
    _ ≤ 3 * (b + 1) ^ 4 := Nat.mul_le_mul_right _ (by decide)

open ComponentKernel (recordComponentPositions recordComponentRoots projectFrameRecord projectTableRecord
  keepColumns valueFromToken)

private theorem rangeFilter_fits (n b : Nat) (p : Nat → Bool) (hn : n ≤ b) :
    ListFits b ((List.range n).filter p) := by
  refine ⟨(List.length_filter_le ..).trans (by simpa), ?_⟩
  intro x hx
  exact (List.mem_range.mp (List.mem_of_mem_filter hx)).le.trans hn

theorem componentPositions_fits (R : FrameRecord) {b x : Nat} (h : R.domains.length ≤ b) :
    ListFits b (recordComponentPositions R x) := rangeFilter_fits _ _ _ h

theorem componentRoots_fits (R : FrameRecord) {b : Nat} (h : R.domains.length ≤ b) :
    ListFits b (recordComponentRoots R) := rangeFilter_fits _ _ _ h

variable {A : Type u} [Fintype A] [LinearOrder A]

private theorem keepColumns_fits (p : Nat → Bool) {xs row : List Nat} {b : Nat}
    (h : ListFits b row) : ListFits b (keepColumns p xs row) := by
  refine ⟨(List.length_filterMap_le ..).trans ?_, ?_⟩
  · simp only [List.length_zip]
    exact (Nat.min_le_right ..).trans h.1
  · intro a ha
    obtain ⟨⟨x, y⟩, hp, hy⟩ := List.mem_filterMap.mp ha
    by_cases hh : p x
    · simp only [hh, ite_true, Option.some.injEq] at hy
      subst y
      exact h.2 a (List.of_mem_zip hp).2
    · simp [hh] at hy

omit [LinearOrder A] in
private theorem token_roundTrip {number : A ≃ Fin (Fintype.card A)} {a : A} {x : Nat}
    (h : valueFromToken number x = some a) : (number a).val = x := by
  unfold valueFromToken at h
  split at h
  · cases h
    simp
  · contradiction

private theorem projectTable_fits (number : A ≃ Fin (Fintype.card A))
    {T : TableRecord} {positions : List Nat} {b : Nat} (p : positions.length ≤ b)
    (h : TableFits b T) : TableFits b (projectTableRecord number positions T) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simpa only [projectTableRecord, List.length_map] using
      (List.length_filter_le positions.contains T.scope).trans h.scope.1
  · intro i hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact (List.idxOf_le_length ..).trans p
  · simp only [projectTableRecord, List.length_map, Finset.length_sort]
    exact (List.toFinset_card_le _).trans (by simpa using h.rowCount)
  · intro r hr
    simp only [projectTableRecord, List.mem_map, Finset.mem_sort, List.mem_toFinset] at hr
    obtain ⟨q, ⟨old, hm, rfl⟩, rfl⟩ := hr
    have oldSize := keepColumns_fits positions.contains (xs := T.scope) (h.rows old hm)
    refine ⟨(by simpa using (List.length_filterMap_le ..).trans oldSize.1), ?_⟩
    intro a ha
    obtain ⟨v, hp, rfl⟩ := List.mem_map.mp ha
    obtain ⟨token, ht, hv⟩ := List.mem_filterMap.mp hp
    rw [token_roundTrip hv]
    exact oldSize.2 token ht

theorem projectFrame_fits (number : A ≃ Fin (Fintype.card A)) {R : FrameRecord}
    {positions : List Nat} {b : Nat} (p : positions.length ≤ b) (h : FrameFits b R) :
    FrameFits b (projectFrameRecord number positions R) := by
  refine ⟨(List.length_filterMap_le ..).trans p, ?_, by simpa [projectFrameRecord] using h.tableCount, ?_⟩
  · intro d hd
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hd
    exact h.domains d (List.mem_of_getElem? hi)
  · intro T hm
    obtain ⟨P, hp, rfl⟩ := List.mem_map.mp hm
    exact projectTable_fits number p (h.tables P hp)

noncomputable def seedLimit {m : Nat} (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) : Nat :=
  Finset.univ.sup fun U : Finset A => (seedLookup number w U).length

private theorem seedLookup_length {m : Nat} (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (U : Finset A) : (seedLookup number w U).length ≤ seedLimit number w :=
  Finset.le_sup (f := fun U => (seedLookup number w U).length) (Finset.mem_univ U)

private theorem pins_count {m : Nat} (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    {R : FrameRecord} {b : Nat} (h : FrameFits b R) :
    (recordPins number w R).length ≤ b * (seedLimit number w * (b * b)) := by
  unfold recordPins
  apply (flatMap_length_le _ _ (seedLimit number w * (b * b)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using h.variableCount))
  rintro ⟨xs, i⟩ _
  apply (flatMap_length_le _ _ (b * b) ?_).trans
    (Nat.mul_le_mul_right _ (seedLookup_length number w _))
  intro seed _
  apply (flatMap_length_le _ _ b ?_).trans
    (Nat.mul_le_mul_right _ (by simpa using h.variableCount))
  rintro ⟨ys, j⟩ hj
  simpa only [List.length_map] using
    (h.domains ys (by simpa [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hj)).1

theorem writeSlots_length {d : Nat} (slots : LabelSlots d) : (writeSlots slots).length ≤ d * (d + 1) := by
  have bound := flatMap_length_le (List.ofFn slots) (fun i => unary i.val) (d + 1)
    (fun i _ => by simpa only [unary_length] using Nat.succ_le_of_lt i.isLt)
  simpa only [List.length_ofFn, writeSlots, List.flatMap, List.map_ofFn, Function.comp_def] using bound

theorem writePin_length {d : Nat} (pin : PinIndex d) {b : Nat}
    (hsrc : pin.seed.1 ≤ b) (hdst : pin.tested ≤ b) (hval : pin.value ≤ b) :
    (writePin pin).length ≤ 3 * (b + 1) + d * (d + 1) := by
  simpa only [writePin, List.length_append, unary_length] using
    show (pin.seed.1 + 1) + (writeSlots pin.seed.2).length + (pin.tested + 1) +
        (pin.value + 1) ≤ 3 * (b + 1) + d * (d + 1) from by
      have h := writeSlots_length pin.seed.2
      omega

theorem pins_length {m : Nat} (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    {R : FrameRecord} {b : Nat} (h : FrameFits b R) :
    (writeList writePin (recordPins number w R)).length ≤
      b * (seedLimit number w * (b * b)) *
        (1 + 3 * (b + 1) + Fintype.card A * (Fintype.card A + 1)) + 1 := by
  have width : ∀ pin ∈ recordPins number w R,
      (writePin pin).length ≤ 3 * (b + 1) + Fintype.card A * (Fintype.card A + 1) := by
    intro pin hp
    simp only [recordPins, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨⟨xs, i⟩, hi, seed, _, ⟨ys, j⟩, hj, a, ha, rfl⟩ := hp
    have ordinal (values : List Nat) (x : Nat) (hx : (values, x) ∈ R.domains.zipIdx) : x ≤ b := by
      have hm := List.mem_map_of_mem (f := Prod.snd) hx
      simp only [List.zipIdx_map_snd, List.mem_range'_1, Nat.zero_add] at hm
      exact hm.2.le.trans h.variableCount
    exact writePin_length _ (ordinal xs i hi) (ordinal ys j hj)
      ((h.domains ys (by simpa [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hj)).2 a ha)
  apply (writeList_length_le _ writePin _ width).trans
  calc
    _ = (recordPins number w R).length *
        (1 + 3 * (b + 1) + Fintype.card A * (Fintype.card A + 1)) + 1 := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ (pins_count number w h)) _


end WordLengths

namespace RepinLengths

open WordLengths
open ClassPinPreparationWordsSpec
open RepinKernel (computeRaw cappedOccurrence)
open SavedRepin (savedCaps ambientKeyTable computeRepin)
open FrameEncodingSpec (FrameRecord TableRecord writeRecord)
open TimeModelSpec (Word pairWords unary)

private theorem listFits_mono {b c : Nat} {tokens : List Nat}
    (h : ListFits b tokens) (hbc : b ≤ c) : ListFits c tokens :=
  ⟨h.1.trans hbc, fun a ha => (h.2 a ha).trans hbc⟩

private theorem filterFits {b : Nat} {tokens : List Nat}
    (ht : ListFits b tokens) (p : Nat → Bool) : ListFits b (tokens.filter p) :=
  ⟨List.length_filter_le _ _ |>.trans ht.1, fun a ha => ht.2 a (List.mem_filter.mp ha).1⟩

private theorem storedToken_le {b : Nat} {tokens : List Nat} (ht : ListFits b tokens) (i : Nat) :
    (tokens[i]?).getD 0 ≤ b := by
  cases h : tokens[i]? with
  | none => simp
  | some a => exact ht.2 a (List.mem_of_getElem? h)

theorem savedCaps_fits {d b : Nat} {saved : PreparedRecord d} (a : Nat)
    (fits : FrameFits b saved.projection) (ha : a ≤ b) (hb : 1 ≤ b) :
    (savedCaps saved a).length ≤ b ∧ ∀ L ∈ savedCaps saved a, ListFits b L := by
  unfold savedCaps
  refine ⟨?_, ?_⟩
  · simp only [List.length_map, List.length_zip]
    exact (Nat.min_le_right _ _).trans fits.variableCount
  · simp only [List.mem_map, Prod.exists]
    rintro L ⟨index, domain, pair, rfl⟩
    have hd : domain ∈ saved.projection.domains := List.of_mem_zip pair |>.2
    split
    · exact ⟨by simpa using hb, fun v hv => List.mem_singleton.mp hv ▸ ha⟩
    · exact filterFits (fits.domains domain hd) _

private theorem ambientTable_fits {b : Nat} {T : TableRecord} {retained : List Nat}
    (h : TableFits b T) (hr : ListFits b retained) :
    TableFits (b + 1) (ambientKeyTable retained T) :=
  ⟨⟨by simpa only [ambientKeyTable, List.length_map] using h.scope.1.trans (Nat.le_succ b), fun i hi => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
      exact (storedToken_le hr j).trans (Nat.le_succ b)⟩,
    h.rowCount.trans (Nat.le_succ b), fun row hm => listFits_mono (h.rows row hm) (Nat.le_succ b)⟩

private theorem capTable_fits {b : Nat} {T : TableRecord}
    (h : TableFits b T) (caps : List (List Nat)) :
    TableFits (b + 1) (cappedOccurrence caps T) :=
  ⟨listFits_mono h.scope (Nat.le_succ b),
    (List.length_filter_le _ _).trans (h.rowCount.trans (Nat.le_succ b)),
    fun row hm => listFits_mono (h.rows row (List.mem_filter.mp hm).1) (Nat.le_succ b)⟩

theorem computeRepin_key_fits {A : Type u} [Fintype A] [LinearOrder A] {m b : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (saved : PreparedRecord (Fintype.card A)) (a : Nat)
    (fits : FrameFits b saved.projection) (retained : ListFits b saved.retained)
    (ha : a ≤ b) (hb : 1 ≤ b) :
    FrameFits (b + 1) (computeRepin number w saved a).key := by
  obtain ⟨capsCount, capsEntries⟩ := savedCaps_fits a fits ha hb
  refine ⟨Nat.succ_le_succ capsCount, ?_, ?_, ?_⟩
  · intro L hL
    rcases List.mem_cons.mp hL with rfl | hcap
    · exact listFits_mono retained (Nat.le_succ b)
    · exact listFits_mono (capsEntries L hcap) (Nat.le_succ b)
  · simpa [computeRepin] using fits.tableCount.trans (Nat.le_succ b)
  · intro L hL
    change L ∈ saved.projection.tables.map (ambientKeyTable saved.retained) at hL
    obtain ⟨T, hm, rfl⟩ := List.mem_map.mp hL
    exact ambientTable_fits (fits.tables T hm) retained

theorem computeRepin_raw_fits {A : Type u} [Fintype A] [LinearOrder A] {m b : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (saved : PreparedRecord (Fintype.card A)) (a : Nat)
    (fits : FrameFits b saved.projection) (ha : a ≤ b) (hb : 1 ≤ b)
    {R : FrameRecord} (raw : (computeRepin number w saved a).raw = some R) :
    FrameFits (b + 1) R := by
  obtain ⟨capsCount, capsEntries⟩ := savedCaps_fits a fits ha hb
  change computeRaw number w (savedCaps saved a) saved.projection.tables = some R at raw
  unfold computeRaw at raw
  split at raw
  next =>
    obtain rfl := Option.some.inj raw
    refine ⟨capsCount.trans (Nat.le_succ b), fun L hL => listFits_mono (capsEntries L hL)
      (Nat.le_succ b), (List.length_map _).trans_le (fits.tableCount.trans (Nat.le_succ b)), ?_⟩
    intro L hL
    obtain ⟨T, hm, rfl⟩ := List.mem_map.mp hL
    exact capTable_fits (fits.tables T hm) _
  next => contradiction

private theorem writeOptionalBit_length (z : Option Bool) :
    (writeOptional (fun b => [b]) z).length ≤ 2 := by
  cases z <;> simp [writeOptional]

private theorem writeOptionalFrame_length {r : Option FrameRecord} {b : Nat}
    (h : ∀ R, r = some R → FrameFits (b + 1) R) :
    (writeOptional writeRecord r).length ≤ 3 * (b + 2) ^ 4 + 1 := by
  cases r with
  | none => simp [writeOptional]
  | some R =>
    have p := frameFits_length (h R rfl)
    simpa only [writeOptional, List.length_cons, Nat.succ_eq_add_one] using Nat.succ_le_succ p

theorem computeRepin_length {A : Type u} [Fintype A] [LinearOrder A] {m b : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (saved : PreparedRecord (Fintype.card A)) (a : Nat)
    (fits : FrameFits b saved.projection) (retained : ListFits b saved.retained)
    (ha : a ≤ b) (hb : 1 ≤ b) :
    (writeOptional writeRepin (some (computeRepin number w saved a))).length ≤
      9 * (b + 2) ^ 4 + 5 := by
  let r := computeRepin number w saved a
  have key : (writeRecord r.key).length ≤ 3 * (b + 2) ^ 4 := by
    simpa only [show b + 1 + 1 = b + 2 by omega] using
      frameFits_length (computeRepin_key_fits number w saved a fits retained ha hb)
  have raw : (writeOptional writeRecord r.raw).length ≤ 3 * (b + 2) ^ 4 + 1 :=
    writeOptionalFrame_length (fun _ e => computeRepin_raw_fits number w saved a fits ha hb e)
  have singleton := writeOptionalBit_length r.singletonReply
  change (writeOptional writeRepin (some r)).length ≤ _
  change (writeRepin r).length + 1 ≤ _
  unfold writeRepin
  rw [TopicsUA.CSP.pairWords_length, List.length_append]
  omega

end RepinLengths

section Words

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

def rootsWord (input : Word) : Word :=
  writePositionList ((readRecord input).map ComponentKernel.recordComponentRoots |>.getD [])

private def readOrdinal (input : Word) : Option Nat := do
  let (n, []) ← readUnary input | none
  pure n

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

@[simp] private theorem readOrdinal_unary (i : Nat) : readOrdinal (unary i) = some i := by
  have h : readUnary (unary i) = some (i, []) := by
    simpa using readUnary_encode i []
  simp [readOrdinal, h]

def componentWord (number : A ≃ Fin (Fintype.card A)) (input : Word) : Word :=
  writeOptional writeComponent do
    let (entry, argument) ← unpairWords input
    let record ← readRecord entry
    let index ← readOrdinal argument
    if index < record.domains.length then
      pure (ComponentKernel.recordComponent number record index)
    else none

def pinsWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Word :=
  writeList writePin ((readRecord input).map (recordPins number w) |>.getD [])

theorem rootsWord_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    rootsWord (FrameEncodingSpec.frameWord number S) = writePositionList (rootOrdinals S) := by
  simp [rootsWord, FrameEncodingSpec.frameWord, roundTrip.1,
    ComponentKernel.recordComponentRoots_eq, rootOrdinals]

theorem componentWord_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) (x : S.Variable) :
    componentWord number (pairWords (FrameEncodingSpec.frameWord number S) (unary (S.vars.idxOf x))) =
      writeOptional writeComponent (some (componentRecord number S x)) := by
  have range : S.vars.idxOf x < (recordOf number S).domains.length := by
    simp only [recordOf, List.length_map, List.idxOf_lt_length_iff, Frame.vars, Finset.mem_sort,
      Finset.mem_univ]
  simp [componentWord, TopicsUA.CSP.unpairWords_pair, FrameEncodingSpec.frameWord, roundTrip.1, range,
    ComponentKernel.recordComponent_eq, componentRecord]

theorem pinsWord_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    pinsWord number w (FrameEncodingSpec.frameWord number S) = writeList writePin (pinIndices number S) := by
  simp [pinsWord, FrameEncodingSpec.frameWord, roundTrip.1, recordPins_eq]

def prepareWord (number : A ≃ Fin (Fintype.card A)) (input : Word) : Word :=
  writeOptional writePrepared do
    let (entry, argument) ← unpairWords input
    let record ← readRecord entry
    let (pin, []) ← readPin (Fintype.card A) argument | none
    LabelKernel.computePrepared (fun R positions => ComponentKernel.projectFrameRecord number positions R)
      record pin

def repinWord (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Word :=
  writeOptional writeRepin do
    let (savedWord, argument) ← unpairWords input
    let saved ← readPrepared (Fintype.card A) savedWord
    let value ← readOrdinal argument
    pure (SavedRepin.computeRepin number w saved value)

theorem prepareWord_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (p : Pin S.D (Fintype.card A)) :
    prepareWord number (pairWords (FrameEncodingSpec.frameWord number S) (writePin (pinIndex number p))) =
      writeOptional writePrepared ((preparePin S.vars S.tables p).map (preparedRecord number S)) := by
  have hpin : readPin (Fintype.card A) (writePin (pinIndex number p)) = some (pinIndex number p, []) := by
    simpa using readPin_writePin (pinIndex number p) []
  have hexact := LabelKernel.computePrepared_exact number S
    (fun R positions => ComponentKernel.projectFrameRecord number positions R)
    (fun U => ComponentKernel.projectFrameRecord_eq number S U) p
  simp [prepareWord, TopicsUA.CSP.unpairWords_pair, FrameEncodingSpec.frameWord, roundTrip.1, hpin, hexact]

theorem repinWord_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (r : FailedPin S.D (Fintype.card A)) (a : S.D r.tested.val) :
    repinWord number w (pairWords (writePrepared (preparedRecord number S r)) (unary (number a.val).val)) =
      writeOptional writeRepin (some (repinResult number S r a)) := by
  have h := SavedRepin.computeRepin_exact number S r a
  change SavedRepin.computeRepin number w (preparedRecord number S r) (number a.val).val = _ at h
  simp [repinWord, TopicsUA.CSP.unpairWords_pair, readPrepared_writePrepared roundTrip, h]

def wordOperations (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) : Operations :=
  ⟨rootsWord, componentWord number, pinsWord number w, prepareWord number, repinWord number w⟩

set_option maxHeartbeats 1000000 in
theorem wordOperations_exact (roundTrip : FrameEncodingSpec.RecordRoundTrip)
    {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    (wordOperations number w).Exact (w := w) number k := by
  intro S _
  dsimp only [wordOperations]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact rootsWord_exact roundTrip number S
  · exact componentWord_exact roundTrip number S
  · exact pinsWord_exact roundTrip number S
  · intro p _
    exact prepareWord_exact roundTrip number S p
  · intro p _ r _ a
    exact repinWord_exact roundTrip number S r a

end Words

section OutputBounds

open WordLengths
open FrameEncodingSpec (RecordRoundTrip)

private theorem parsedFrame_fits (roundTrip : RecordRoundTrip) {input : Word} {R : FrameRecord}
    (h : readRecord input = some R) {b : Nat} (hb : input.length ≤ b) : FrameFits b R :=
  frameFits_of_length R ((congrArg List.length (roundTrip.2 input R h)).le.trans hb)

private theorem pair_lengths {input entry argument : Word}
    (h : unpairWords input = some (entry, argument)) :
    entry.length ≤ input.length ∧ argument.length ≤ input.length := by
  rw [← (TopicsUA.CSP.unpairWords_exact input entry argument).mp h,
    TopicsUA.CSP.pairWords_length]
  omega

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readOrdinal_exact {input : Word} {a : Nat} (h : readOrdinal input = some a) :
    input = unary a := by
  cases hr : readUnary input with
  | none => simp [readOrdinal, hr] at h
  | some p =>
    rcases p with ⟨j, rest⟩
    cases rest with
    | nil =>
      have e : j = a := by simpa [readOrdinal, hr] using h
      subst j
      simpa using readUnary_exact.mp hr
    | cons b rest => simp [readOrdinal, hr] at h

theorem rootsWord_length (roundTrip : RecordRoundTrip) (input : Word) :
    (rootsWord input).length ≤ (input.length + 1) ^ 2 := by
  cases h : readRecord input with
  | none => simp [rootsWord, h, writePositionList, writeList, unary, pow_two]
  | some R =>
    have fit := (parsedFrame_fits roundTrip h le_rfl).variableCount
    simpa only [rootsWord, h, Option.map_some, Option.getD_some, writePositionList] using
      listFits_length (componentRoots_fits R fit)

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

theorem componentWord_length (roundTrip : RecordRoundTrip) (number : A ≃ Fin (Fintype.card A))
    (input : Word) : (componentWord number input).length ≤
      2 * (input.length + 1) ^ 2 + 3 * (input.length + 1) ^ 4 + 2 := by
  cases he : unpairWords input with
  | none => simp [componentWord, he, writeOptional]
  | some p =>
    rcases p with ⟨entry, argument⟩
    cases hR : readRecord entry with
    | none => simp [componentWord, he, hR, writeOptional]
    | some R =>
      cases hx : readOrdinal argument with
      | none => simp [componentWord, he, hR, hx, writeOptional]
      | some x =>
        by_cases index : x < R.domains.length
        · have fit := parsedFrame_fits roundTrip hR (pair_lengths he).1
          have positions := componentPositions_fits R (x := x) fit.variableCount
          have frame := projectFrame_fits number positions.1 fit
          have h₁ := listFits_length positions
          have h₂ := frameFits_length frame
          simp only [componentWord, he, hR, hx, Option.bind_eq_bind, Option.bind_some,
            ite_eq_left index, Option.pure_def, writeOptional, List.length_cons, writeComponent,
            ComponentKernel.recordComponent, TopicsUA.CSP.pairWords_length, writePositionList]
          omega
        · simp [componentWord, he, hR, hx, index, writeOptional]

theorem pinsWord_length (roundTrip : RecordRoundTrip) (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (input : Word) :
    (pinsWord number w input).length ≤
      input.length * (seedLimit number w * (input.length * input.length)) *
        (1 + 3 * (input.length + 1) + Fintype.card A * (Fintype.card A + 1)) + 1 := by
  cases h : readRecord input with
  | none => simp [pinsWord, h, writeList, unary]
  | some R =>
    have fit := parsedFrame_fits roundTrip h le_rfl
    simpa only [pinsWord, h, Option.map_some, Option.getD_some] using pins_length number w fit

private theorem writePrepared_length {d b : Nat} {saved : PreparedRecord d}
    (pin : (writePin saved.pin).length ≤ b) (labels : saved.labels.length ≤ b)
    (retained : ListFits b saved.retained) (projection : FrameFits b saved.projection) :
    (writePrepared saved).length ≤ b + 1 + b * (2 + d * (d + 1)) +
      (b + 1) ^ 2 + 3 * (b + 1) ^ 4 := by
  have lab := writeList_length_le saved.labels writeLabel (1 + d * (d + 1)) (fun label _ => by
    cases label with
    | none => simp [writeLabel]
    | some slots => exact Nat.succ_le_succ (writeSlots_length slots) |>.trans_eq (by omega))
  have h₁ := listFits_length retained
  have h₂ := frameFits_length projection
  have lab' : (writeList writeLabel saved.labels).length ≤ b + 1 + b * (1 + d * (d + 1)) :=
    lab.trans (Nat.add_le_add (Nat.succ_le_succ labels) (Nat.mul_le_mul_right _ labels))
  simp only [writePrepared, writePositionList, List.length_append]
  rw [Nat.mul_add, Nat.mul_add] at lab' ⊢
  omega

private theorem preparedOutput_length (number : A ≃ Fin (Fintype.card A))
    {R : FrameRecord} {pin : PinIndex (Fintype.card A)} {b : Nat}
    (hp : (writePin pin).length ≤ b) (fit : FrameFits b R) :
    (writeOptional writePrepared (LabelKernel.computePrepared
      (fun T kept => ComponentKernel.projectFrameRecord number kept T) R pin)).length ≤
      b + 2 + b * (2 + Fintype.card A * (Fintype.card A + 1)) + (b + 1) ^ 2 +
        3 * (b + 1) ^ 4 := by
  let label := LabelKernel.recordLabelRun (Fintype.card A) R pin.seed
  let kept := LabelKernel.retainedPositions (Fintype.card A) R.domains.length label
  let saved : PreparedRecord (Fintype.card A) :=
    ⟨pin, label, kept, ComponentKernel.projectFrameRecord number kept R⟩
  change (writeOptional writePrepared (if kept.contains pin.tested then some saved else none)).length ≤ _
  by_cases h : kept.contains pin.tested = true
  · have labelsLen : label.length ≤ b := by
      simpa only [label, LabelKernel.recordLabelRun_length] using fit.variableCount
    have keptFit : ListFits b kept := rangeFilter_fits _ _ _ fit.variableCount
    have projection := projectFrame_fits number keptFit.1 fit
    have len := writePrepared_length (saved := saved) hp labelsLen keptFit projection
    simp only [ite_eq_left h, writeOptional, List.length_cons]
    omega
  · rw [ite_eq_right h]
    simp only [writeOptional, List.length_cons, List.length_nil]
    omega

theorem prepareWord_length (roundTrip : RecordRoundTrip) (number : A ≃ Fin (Fintype.card A))
    (input : Word) : (prepareWord number input).length ≤
      input.length + 2 + input.length * (2 + Fintype.card A * (Fintype.card A + 1)) +
        (input.length + 1) ^ 2 + 3 * (input.length + 1) ^ 4 := by
  cases he : unpairWords input with
  | none => simp [prepareWord, he, writeOptional]; omega
  | some p =>
    rcases p with ⟨entry, argument⟩
    cases hR : readRecord entry with
    | none => simp [prepareWord, he, hR, writeOptional]; omega
    | some R =>
      cases hp : readPin (Fintype.card A) argument with
      | none => simp [prepareWord, he, hR, hp, writeOptional]; omega
      | some p =>
        rcases p with ⟨pin, tail⟩
        cases tail with
        | nil =>
          have eq : argument = writePin pin := by simpa using readPin_exact hp
          have pLen : (writePin pin).length ≤ input.length := eq ▸ (pair_lengths he).2
          simpa only [prepareWord, he, hR, hp, Option.bind_eq_bind, Option.bind_some] using
            preparedOutput_length number pLen (parsedFrame_fits roundTrip hR (pair_lengths he).1)
        | cons bit tail => simp [prepareWord, he, hR, hp, writeOptional]; omega

theorem repinWord_length (roundTrip : RecordRoundTrip) (number : A ≃ Fin (Fintype.card A))
    (w : (Fin m → A) → A) (input : Word) :
    (repinWord number w input).length ≤ 9 * (input.length + 2) ^ 4 + 5 := by
  cases he : unpairWords input with
  | none => simp [repinWord, he, writeOptional]
  | some p =>
    rcases p with ⟨entry, argument⟩
    cases hs : readPrepared (Fintype.card A) entry with
    | none => simp [repinWord, he, hs, writeOptional]
    | some saved =>
      cases ha : readOrdinal argument with
      | none => simp [repinWord, he, hs, ha, writeOptional]
      | some a =>
        have entryLen := (pair_lengths he).1
        have argLen := (pair_lengths he).2
        rw [readPrepared_exact roundTrip hs] at entryLen
        simp only [writePrepared, List.length_append, writePositionList] at entryLen
        rw [readOrdinal_exact ha, unary_length] at argLen
        have proj : FrameFits input.length saved.projection :=
          frameFits_of_length saved.projection (by omega)
        have retained : ListFits input.length saved.retained := listFits_of_length (by omega)
        simpa only [repinWord, he, hs, ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def] using
          RepinLengths.computeRepin_length number w saved a proj retained (by omega) (by omega)

theorem wordOperations_polynomialSize (roundTrip : RecordRoundTrip)
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    (wordOperations number w).PolynomialSize := by
  let X : Polynomial Nat := Polynomial.X
  let roots := (X + 1) ^ 2
  let component := 2 * (X + 1) ^ 2 + 3 * (X + 1) ^ 4 + 2
  let seed : Polynomial Nat := Polynomial.C (seedLimit number w)
  let slots : Polynomial Nat := Polynomial.C (Fintype.card A * (Fintype.card A + 1))
  let pins := X * (seed * (X * X)) * (1 + 3 * (X + 1) + slots) + 1
  let prepare := X + 2 + X * (2 + slots) + (X + 1) ^ 2 + 3 * (X + 1) ^ 4
  let repin := 9 * (X + 2) ^ 4 + 5
  refine ⟨roots + component + pins + prepare + repin, fun input => ?_⟩
  have h₁ := rootsWord_length roundTrip input
  have h₂ := componentWord_length roundTrip number input
  have h₃ := pinsWord_length roundTrip number w input
  have h₄ := prepareWord_length roundTrip number input
  have h₅ := repinWord_length roundTrip number w input
  dsimp only [wordOperations]
  simp only [roots, component, pins, prepare, repin, X, seed, slots, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_ofNat, Polynomial.eval_one]
  omega

end OutputBounds


section BoundedPinWords

open TimeModelSpec (Word)
open Turing TM2.Stmt

namespace BoundedWordTest

open Turing TM2.Stmt

private abbrev Buffer (limit : Nat) := {word : Word // word.length ≤ limit}

private def bufferCode {limit : Nat} (w : Buffer limit) :
    Σ n : Fin (limit + 1), Fin n.val → Bool :=
  ⟨⟨w.val.length, Nat.lt_succ_of_le w.property⟩, w.val.get⟩

private theorem bufferCode_injective (limit : Nat) :
    Function.Injective (bufferCode (limit := limit)) := by
  intro a b hab
  apply Subtype.ext
  have eq := congrArg (fun z : Σ n : Fin (limit + 1), Fin n.val → Bool => List.ofFn z.2) hab
  simpa only [bufferCode, List.ofFn_get] using eq

private noncomputable instance (limit : Nat) : Fintype (Buffer limit) :=
  Fintype.ofInjective bufferCode (bufferCode_injective limit)

private abbrev Register (limit : Nat) := Option (Buffer limit) × Option Bool

private def initial (limit : Nat) : Register limit := (some ⟨[], Nat.zero_le _⟩, none)

private def appendBit {limit : Nat} (buffer : Option (Buffer limit)) (bit : Bool) :
    Option (Buffer limit) :=
  buffer.bind fun prior =>
    if h : (prior.val ++ [bit]).length ≤ limit then some ⟨prior.val ++ [bit], h⟩
    else none

private abbrev Cfg (limit : Nat) := Turing.TM2.Cfg (fun _ : Bool => Bool) Unit (Register limit)

private def stackContents (input output : Word) : Bool → Word
  | false => input
  | true => output

private def ready {limit : Nat} (buffer : Option (Buffer limit)) (input : Word) : Cfg limit :=
  ⟨some (), (buffer, none), stackContents input []⟩


end BoundedWordTest

def boundedWordMap (limit : Nat) (f : Word → Word) (input : Word) : Word :=
  if input.length ≤ limit then f input else []

namespace BoundedWordMap

private abbrev Register (limit : Nat) := Option (BoundedWordTest.Buffer limit) × Option Bool

private abbrev Stmt (limit : Nat) := Turing.TM2.Stmt (fun _ : Bool => Bool) Unit (Register limit)

private def answer {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (input : Word) : Word :=
  match buffer with
  | none => []
  | some prior => boundedWordMap limit f (prior.val ++ input)

private theorem answer_cons {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (b : Bool) (input : Word) :
    answer f buffer (b :: input) = answer f (BoundedWordTest.appendBit buffer b) input := by
  cases buffer with
  | none => rfl
  | some prior =>
    unfold BoundedWordTest.appendBit
    simp only [Option.bind_some]
    split
    · simp [answer, List.append_assoc]
    · next h =>
      have hlong : ¬ (prior.val ++ b :: input).length ≤ limit := by
        simp only [List.length_append, List.length_cons, List.length_nil] at h ⊢
        omega
      change boundedWordMap limit f (prior.val ++ b :: input) = []
      exact ite_eq_right hlong

private def writeOutput {limit : Nat} (f : Register limit → Word) :
    Nat → Stmt limit → Stmt limit
  | 0, rest => rest
  | n + 1, rest =>
    let tail := writeOutput f n rest
    branch (fun s => ((f s)[n]?).isSome)
      (push true (fun s => ((f s)[n]?).getD false) tail) tail

private theorem replace_output (input output next : Word) :
    Function.update (BoundedWordTest.stackContents input output) true next =
      BoundedWordTest.stackContents input next := by
  funext i
  cases i <;> rfl

private theorem writeOutput_runs {limit : Nat} (f : Register limit → Word) (n : Nat)
    (rest : Stmt limit) (value : Register limit) (input output : Word) :
    Turing.TM2.stepAux (writeOutput f n rest) value (BoundedWordTest.stackContents input output) =
      Turing.TM2.stepAux rest value (BoundedWordTest.stackContents input ((f value).take n ++ output)) := by
  induction n generalizing output with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < (f value).length
    · simp only [writeOutput, Turing.TM2.stepAux, List.getElem?_eq_getElem h, Option.isSome_some,
        Bool.cond_true, Option.getD_some, replace_output, ih, List.take_succ_eq_append_getElem h,
        List.append_assoc, List.singleton_append]
      rfl
    · have eq : (f value).take n = f value := List.take_of_length_le (Nat.le_of_not_gt h)
      have eq' : (f value).take (n + 1) = f value :=
        List.take_of_length_le (by omega)
      simp only [writeOutput, Turing.TM2.stepAux, List.getElem?_eq_none (Nat.le_of_not_gt h),
        Option.isSome_none, Bool.cond_false, ih, eq, eq']

private noncomputable def maxOutput (limit : Nat) (f : Word → Word) : Nat :=
  Finset.univ.sup fun input : BoundedWordTest.Buffer limit => (f input.val).length

private theorem answer_length {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit)) :
    (answer f buffer []).length ≤ maxOutput limit f := by
  cases buffer with
  | none => exact Nat.zero_le _
  | some word =>
    simp only [answer, List.append_nil, boundedWordMap, ite_eq_left word.property]
    exact Finset.le_sup (f := fun input : BoundedWordTest.Buffer limit => (f input.val).length)
      (Finset.mem_univ word)

private noncomputable def program (limit : Nat) (f : Word → Word) : Unit → Stmt limit := fun _ =>
  pop false (fun s bit => (s.1, bit))
    (branch (fun s => s.2.isSome)
      (load (fun s => (BoundedWordTest.appendBit s.1 (s.2.getD false), none)) (goto fun _ => ()))
      (writeOutput (fun s => answer f s.1 []) (maxOutput limit f)
        (load (fun _ => BoundedWordTest.initial limit) halt)))

private noncomputable abbrev machine (limit : Nat) (f : Word → Word) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Unit
  main := ()
  σ := Register limit
  initialState := BoundedWordTest.initial limit
  m := program limit f

private def finished (limit : Nat) (output : Word) :
    Turing.TM2.Cfg (fun _ : Bool => Bool) Unit (Register limit) :=
  ⟨none, BoundedWordTest.initial limit, BoundedWordTest.stackContents [] output⟩

private theorem replace_input (input output next : Word) :
    Function.update (BoundedWordTest.stackContents input output) false next =
      BoundedWordTest.stackContents next output := by
  funext i
  cases i <;> rfl

private theorem step_nil {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit)) :
    Turing.TM2.step (program limit f) (BoundedWordTest.ready buffer []) =
      some (finished limit (answer f buffer [])) := by
  simp only [BoundedWordTest.ready, program, Turing.TM2.step, Turing.TM2.stepAux]
  change some (Turing.TM2.stepAux _ (buffer, none)
    (Function.update (BoundedWordTest.stackContents [] []) false [])) = _
  rw [replace_input, writeOutput_runs, List.take_of_length_le (answer_length f buffer), List.append_nil]
  rfl

private theorem step_cons {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (b : Bool) (tail : Word) :
    Turing.TM2.step (program limit f) (BoundedWordTest.ready buffer (b :: tail)) =
      some (BoundedWordTest.ready (BoundedWordTest.appendBit buffer b) tail) := by
  simp only [BoundedWordTest.ready, program, Turing.TM2.step, Turing.TM2.stepAux]
  change some (Turing.TM2.Cfg.mk (some ()) (BoundedWordTest.appendBit buffer b, none)
    (Function.update (BoundedWordTest.stackContents (b :: tail) []) false tail)) = _
  rw [replace_input]

private theorem runs {limit : Nat} (f : Word → Word) (buffer : Option (BoundedWordTest.Buffer limit))
    (input : Word) :
    OracleDriver.ExactRun (Turing.TM2.step (program limit f))
      (BoundedWordTest.ready buffer input) (finished limit (answer f buffer input)) (input.length + 1) := by
  induction input generalizing buffer with
  | nil => exact step_nil f buffer
  | cons b input ih =>
    unfold OracleDriver.ExactRun
    rw [List.length_cons, Function.iterate_succ_apply]
    change (flip Option.bind (Turing.TM2.step (program limit f)))^[input.length + 1]
      (Turing.TM2.step (program limit f) (BoundedWordTest.ready buffer (b :: input))) = _
    rw [step_cons, answer_cons]
    exact ih _

private theorem init_eq (limit : Nat) (f : Word → Word) (w : Word) :
    Turing.initList (machine limit f) w = BoundedWordTest.ready (BoundedWordTest.initial limit).1 w := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (limit : Nat) (f : Word → Word) (output : Word) :
    Turing.haltList (machine limit f) output = finished limit output := by
  change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

end BoundedWordMap

/-- A map on words of constant bounded input length uses a finite lookup table,
consuming one transition per bit and one transition to write the bounded result. -/
noncomputable def boundedWordMapRoutine (limit : Nat) (f : Word → Word) :
    OracleDriver.WordRoutine id id (boundedWordMap limit f) where
  code := {
    tm := BoundedWordMap.machine limit f
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 1
    outputsFun := fun input => {
      steps := input.length + 1
      evals_in_steps := by
        change OracleDriver.ExactRun (Turing.TM2.step (BoundedWordMap.program limit f))
          (Turing.initList (BoundedWordMap.machine limit f) (input.map id))
          (Turing.haltList (BoundedWordMap.machine limit f) ((boundedWordMap limit f input).map id))
          (input.length + 1)
        simp only [List.map_id_fun, id, BoundedWordMap.init_eq, BoundedWordMap.halt_eq]
        exact BoundedWordMap.runs f (BoundedWordTest.initial limit).1 input
      steps_le_m := by simp
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

@[simp] theorem boundedWordMapRoutine_work (limit : Nat) (f : Word → Word) (input : Word) :
    (boundedWordMapRoutine limit f).work input = input.length + 1 := rfl

end BoundedPinWords

namespace ComponentKernel
section NativeProjection

open TimeModelSpec (Word unary pairWords unpairWords readUnary)
open FrameEncodingSpec (readCounted writeList)

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private rows_bound from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.IrreducibilityQueries

/-- Given the scope mask, only fixed-size row data enter the local projector. -/
def projectionRowsInput (mask : List Bool) (rows : List (List Nat)) : Word :=
  pairWords mask (writeList (writeList unary) rows)

def projectMaskedRows {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (mask : List Bool) (rows : List (List Nat)) :
    List (List Nat) :=
  let projected := rows.map fun r => (keepColumns id mask r).filterMap (valueFromToken number)
  projected.toFinset.sort.map fun r => r.map (fun a => (number a).val)

private def projectionRowsOfInput {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (input : Word) : Word :=
  let decoded := do
    let (mask, payload) ← unpairWords input
    let (rows, []) ← readCounted (readCounted readUnary) payload | none
    some (writeList (writeList unary) (projectMaskedRows number mask rows))
  decoded.getD []

def projectionRowsBudget (d k : Nat) : Nat :=
  let rowCount := (max d 1) ^ k
  rowCount + 1 + rowCount * (k + 1 + k * d)

def projectionInputBudget (d k : Nat) : Nat :=
  2 * k + 1 + projectionRowsBudget d k

def projectionRowsWord {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) : Word → Word :=
  boundedWordMap (projectionInputBudget (Fintype.card A) k) (projectionRowsOfInput number)

theorem projection_readCounted_write {X : Type}
    {read : Word → Option (X × Word)} {write : X → Word}
    (exactRead : ∀ x rest, read (write x ++ rest) = some (x, rest))
    (xs : List X) (rest : Word) :
    readCounted read (writeList write xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => simp [readCounted, writeList, readUnary_encode, TimeModelSpec.readList]
  | cons x xs ih =>
    have step : TimeModelSpec.readList read xs.length (xs.flatMap write ++ rest) = some (xs, rest) := by
      simpa [readCounted, writeList, List.append_assoc, readUnary_encode] using ih
    simp [readCounted, writeList, List.append_assoc, readUnary_encode, TimeModelSpec.readList, exactRead, step]

theorem projectionRowsWord_eq {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) (mask : List Bool) (rows : List (List Nat))
    (maskLength : mask.length ≤ k)
    (rowsLength : (writeList (writeList unary) rows).length ≤ projectionRowsBudget (Fintype.card A) k) :
    projectionRowsWord number k (projectionRowsInput mask rows) =
      writeList (writeList unary) (projectMaskedRows number mask rows) := by
  have bounded : (projectionRowsInput mask rows).length ≤ projectionInputBudget (Fintype.card A) k := by
    unfold projectionRowsInput projectionInputBudget
    rw [pairWords_length]
    omega
  rw [projectionRowsWord, boundedWordMap, ite_eq_left bounded]
  have h := projection_readCounted_write (projection_readCounted_write readUnary_encode) rows []
  simp only [List.append_nil] at h
  simp [projectionRowsOfInput, projectionRowsInput, h]

noncomputable def projectionRowsRoutine {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) :
    OracleDriver.WordRoutine id id (projectionRowsWord number k) :=
  boundedWordMapRoutine (projectionInputBudget (Fintype.card A) k) _

theorem projectionRowsRoutine_work {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (k : Nat) (input : Word) :
    (projectionRowsRoutine number k).work input = input.length + 1 := rfl

private theorem keepColumns_mask {X Y : Type*} (keep : X → Bool)
    (scope : List X) (row : List Y) :
    keepColumns id (scope.map keep) row = keepColumns keep scope row := by
  simp [keepColumns, List.zip_map_left, List.filterMap_map, Prod.map]

theorem projectMaskedRows_eq {A : Type u} [Fintype A] [LinearOrder A]
    (number : A ≃ Fin (Fintype.card A)) (positions : List Nat) (T : TableRecord) :
    projectMaskedRows number (T.scope.map positions.contains) T.rows =
      (projectTableRecord number positions T).rows := by
  simp only [projectMaskedRows, projectTableRecord, keepColumns_mask]

theorem encodedRows_budget {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) {k : Nat} (scope : T.scope.card ≤ k) :
    (writeList (writeList unary) (pinRecordTable number T).rows).length ≤
      projectionRowsBudget (Fintype.card A) k := by
  have vals (x : S.Variable) : Fintype.card (S.D x) ≤ max (Fintype.card A) 1 :=
    (Fintype.card_le_of_injective (Subtype.val : S.D x → A) Subtype.val_injective).trans (le_max_left ..)
  have rows : (pinRecordTable number T).rows.length ≤ (max (Fintype.card A) 1) ^ k := by
    simp only [pinRecordTable, tableKey, ofLex_toLex, List.length_map, Finset.length_sort]
    exact Finset.card_image_le.trans (rows_bound vals T scope (le_max_right ..))
  have rowSize : ∀ r ∈ (pinRecordTable number T).rows,
      (writeList unary r).length ≤ k + 1 + k * Fintype.card A := by
    intro r member
    simp only [pinRecordTable, tableKey, ofLex_toLex, List.mem_map, Finset.mem_sort,
      Finset.mem_image] at member
    obtain ⟨key, ⟨tuple, _, rfl⟩, rfl⟩ := member
    have length : ((rowKey tuple).map fun a => (number a).val).length ≤ k := by
      simpa [rowKey] using scope
    refine (WordLengths.writeList_length_le _ _ (Fintype.card A) ?_).trans ?_
    · intro a ha
      obtain ⟨value, _, rfl⟩ := List.mem_map.mp ha
      simp [unary]
    · exact Nat.add_le_add (Nat.add_le_add_right length 1) (Nat.mul_le_mul_right _ length)
  exact (WordLengths.writeList_length_le _ _ _ rowSize).trans
    (Nat.add_le_add (Nat.add_le_add_right rows 1) (Nat.mul_le_mul_right _ rows))

/-- Once a caller has located the original column positions, this routine
performs the exact row projection on that occurrence. A nullary image keeps
the empty row exactly when the original occurrence had a row. -/
theorem projectionRowsWord_recordTable {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (U : Finset S.Variable) {k : Nat} (scope : T.scope.card ≤ k) :
    let positions := U.sort.map S.vars.idxOf
    let P := pinRecordTable number T
    projectionRowsWord number k
      (projectionRowsInput (P.scope.map positions.contains) P.rows) =
        writeList (writeList unary)
          (pinRecordTable number (S := projectSemanticFrame S U)
            (IrreducibilityQueriesSpec.projectTable U T)).rows := by
  have maskLength :
      (((pinRecordTable number T).scope).map (U.sort.map S.vars.idxOf).contains).length ≤ k := by
    simpa [pinRecordTable] using scope
  dsimp only
  rw [projectionRowsWord_eq number k _ _ maskLength (encodedRows_budget number T scope),
    projectMaskedRows_eq, projectTableRecord_eq]

end NativeProjection
end ComponentKernel

namespace LabelKernel

open ClassPinPreparationWordsSpec (LabelSlots writeLabel labelSlots writeSlots readSlots)
open ComponentKernel (projectionRowsBudget encodedRows_budget)
open TimeModelSpec (Word unary readUnary)
open FrameEncodingSpec (writeList readCounted)
open FiniteDecisionSpec IrreducibilityQueriesSpec

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def rowsEdgeMask (d : Nat) (i j : Nat) (rows : List (List Nat)) : EdgeMask d :=
  let pairs := rows.filterMap fun row => do
    let a ← row[i]?
    let b ← row[j]?
    some (a, b)
  fun a b => pairs.contains (a.val, b.val)

def rowTransportInput {d : Nat} (i j : Nat) (rows : List (List Nat)) (source : LabelSlots d) : Word :=
  unary i ++ unary j ++ writeList (writeList unary) rows ++ writeSlots source

private def rowTransportLimit (d k : Nat) : Nat :=
  2 * k + projectionRowsBudget d k + d * (d + 1)

private def readRowTransport (d : Nat) (word : Word) : Word :=
  let parsed : Option Word := do
    let (i, tail) ← readUnary word
    let (j, tail) ← readUnary tail
    let (rows, tail) ← readCounted (readCounted readUnary) tail
    let (source, []) ← readSlots d tail | none
    some (writeLabel (transportSlots (rowsEdgeMask d i j rows) source))
  parsed.getD []

def rowTransportWord (d k : Nat) : Word → Word :=
  boundedWordMap (rowTransportLimit d k) (readRowTransport d)

private theorem writeSlots_le {d : Nat} (source : LabelSlots d) :
    (writeSlots source).length ≤ d * (d + 1) := by
  have h : (List.ofFn fun i : Fin d => unary (source i).val).flatten.length =
      ((List.finRange d).flatMap fun i => unary (source i).val).length := by
    rw [List.ofFn_eq_map, ← List.flatMap_def]
  rw [writeSlots, h]
  apply (WordLengths.flatMap_length_le _ _ (d + 1) ?_).trans
  · simp
  · intro i _
    simpa [unary] using (source i).isLt

theorem rowTransportWord_exact {d k : Nat} {i j : Nat} (rows : List (List Nat))
    (source : LabelSlots d) (hi : i < k) (hj : j < k)
    (hr : (writeList (writeList unary) rows).length ≤ projectionRowsBudget d k) :
    rowTransportWord d k (rowTransportInput i j rows source) =
      writeLabel (transportSlots (rowsEdgeMask d i j rows) source) := by
  have length : (rowTransportInput i j rows source).length ≤ rowTransportLimit d k := by
    have lab := writeSlots_le source
    simp only [rowTransportInput, List.length_append, unary, List.length_replicate,
      List.length_cons, List.length_nil, rowTransportLimit] at lab ⊢
    omega
  rw [rowTransportWord, boundedWordMap, ite_eq_left length]
  have hc := ComponentKernel.projection_readCounted_write
    (ComponentKernel.projection_readCounted_write readUnary_encode) rows (writeSlots source)
  have hs : readSlots d (writeSlots source) = some (source, []) := by
    apply readSlots_exact.mpr
    simp
  simp [rowTransportInput, readRowTransport, List.append_assoc, readUnary_encode, hc, hs]

/-- Once the two recorded column locations are available, the local finite
machine gives the reference transport, including absent destination values. -/
theorem rowTransportWord_recordTable {A : Type u} [Fintype A] [LinearOrder A]
    {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {S : Frame.{u,0} w}
    (T : ExplicitTable S.D) (x y : T.scope) (source : Label (Fintype.card A) (S.D x.val))
    {k i j : Nat} (scope : T.scope.card ≤ k)
    (hi : (recordTable number T).scope.idxOf? (S.vars.idxOf x.val) = some i)
    (hj : (recordTable number T).scope.idxOf? (S.vars.idxOf y.val) = some j) :
    rowTransportWord (Fintype.card A) k
      (rowTransportInput i j (recordTable number T).rows (labelSlots number source)) =
      writeLabel ((transport T x y source).map (labelSlots number)) := by
  have hi' : i < k := ((List.idxOf?_eq_some_iff.mp hi).choose).trans_le (by simpa [recordTable])
  have hj' : j < k := ((List.idxOf?_eq_some_iff.mp hj).choose).trans_le (by simpa [recordTable])
  have budget : (writeList (writeList unary) (recordTable number T).rows).length ≤
      projectionRowsBudget (Fintype.card A) k := encodedRows_budget number T scope
  rw [rowTransportWord_exact _ _ hi' hj' budget]
  have edges := recordEdge_eq number T x y
  unfold recordEdge edgeRows at edges
  rw [hi, hj] at edges
  change some (rowsEdgeMask _ i j (recordTable number T).rows) = _ at edges
  rw [Option.some.inj edges, transportSlots_eq]

noncomputable def rowTransportRoutine (d k : Nat) :
    OracleDriver.WordRoutine id id (rowTransportWord d k) :=
  boundedWordMapRoutine (rowTransportLimit d k) _

theorem rowTransportRoutine_work (d k : Nat) (input : Word) :
    (rowTransportRoutine d k).work input = input.length + 1 := rfl

end LabelKernel

section NativeSeeds

open ClassPinPreparationWordsSpec (writeSlots labelSlots LabelSlots)
open FrameEncodingSpec (readCounted writeList)
open TimeModelSpec (Word unary readUnary)
open FiniteDecisionSpec IrreducibilityQueriesSpec

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def seedInputBudget (d : Nat) : Nat :=
  d + 1 + d * d

private def seedLookupOfInput {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Word :=
  match readCounted readUnary input with
  | some (tokens, []) => writeList writeSlots (seedLookup number w (tokenDomain number tokens))
  | _ => []

def seedLookupWord {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) : Word → Word :=
  boundedWordMap (seedInputBudget (Fintype.card A)) (seedLookupOfInput number w)

theorem seedLookupWord_exact {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) {w : (Fin m → A) → A}
    (S : Frame.{u,0} w) (x : S.Variable) :
    let tokens := (S.values x).map (fun a => (number a.val).val)
    seedLookupWord number w (writeList unary tokens) =
      writeList writeSlots (seedLookup number w (S.domains x)) := by
  let tokens := (S.values x).map (fun a => (number a.val).val)
  have count : tokens.length ≤ Fintype.card A := by
    simpa [tokens, Frame.values] using
      Fintype.card_le_of_injective (Subtype.val : S.D x → A) Subtype.val_injective
  have each (token : Nat) (mem : token ∈ tokens) : (unary token).length ≤ Fintype.card A := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp mem
    simp [unary]
  have size : (writeList unary tokens).length ≤ seedInputBudget (Fintype.card A) :=
    (WordLengths.writeList_length_le _ _ _ each).trans
      (Nat.add_le_add (Nat.add_le_add_right count _) (Nat.mul_le_mul_right _ count))
  have parsed := ComponentKernel.projection_readCounted_write readUnary_encode tokens []
  simp only [List.append_nil] at parsed
  change seedLookupWord number w (writeList unary tokens) = _
  rw [seedLookupWord, boundedWordMap, ite_eq_left size]
  simp only [seedLookupOfInput, parsed]
  exact congrArg (fun U => writeList writeSlots (seedLookup number w U)) (tokenDomain_values S number x)

noncomputable def seedLookupRoutine {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    OracleDriver.WordRoutine id id (seedLookupWord number w) :=
  boundedWordMapRoutine (seedInputBudget (Fintype.card A)) _

theorem seedLookupRoutine_work {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) :
    (seedLookupRoutine number w).work input = input.length + 1 := rfl

end NativeSeeds

namespace RepinKernel

open WordLengths
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Collect only the cap lists addressed by one occurrence. A native caller
has already looked up its variable ordinals before calling the row kernel. -/
def localCaps (caps : List (List Nat)) (scope : List Nat) : List (List Nat) :=
  scope.map fun i => (caps[i]?).getD []

def rowPasses (caps : List (List Nat)) (row : List Nat) : Bool :=
  (caps.length == row.length) && (caps.zip row).all fun (cap, a) => cap.contains a

theorem rowPasses_localCaps (caps : List (List Nat)) (T : TableRecord) (row : List Nat) :
    rowPasses (localCaps caps T.scope) row = rowAllowed caps T row := by
  simp [rowPasses, localCaps, rowAllowed, List.zip_map_left, List.all_map, Function.comp_def,
    Prod.map]

def capRowsInput (caps rows : List (List Nat)) : Word :=
  writeList (writeList unary) caps ++ writeList (writeList unary) rows

private def applyRowCaps (input : Word) : Word :=
  let result : Option Word := do
    let (caps, tail) ← readCounted (readCounted readUnary) input
    let (rows, []) ← readCounted (readCounted readUnary) tail | none
    pure (writeList (writeList unary) (rows.filter (rowPasses caps)))
  result.getD []

def capRowsWord (width : Nat) : Word → Word :=
  boundedWordMap (2 * (width + 1) ^ 3) applyRowCaps

theorem capRowsWord_exact (caps rows : List (List Nat)) {width : Nat}
    (capCount : caps.length ≤ width) (capTokens : ∀ c ∈ caps, ListFits width c)
    (rowCount : rows.length ≤ width) (rowTokens : ∀ r ∈ rows, ListFits width r) :
    capRowsWord width (capRowsInput caps rows) =
      writeList (writeList unary) (rows.filter (rowPasses caps)) := by
  have fit : (capRowsInput caps rows).length ≤ 2 * (width + 1) ^ 3 := by
    simpa [capRowsInput, two_mul] using
      Nat.add_le_add (nestedList_length capCount capTokens) (nestedList_length rowCount rowTokens)
  rw [capRowsWord, boundedWordMap, ite_eq_left fit]
  have codec (xs : List (List Nat)) (tail : Word) :
      readCounted (readCounted readUnary) (writeList (writeList unary) xs ++ tail) =
        some (xs, tail) :=
    ComponentKernel.projection_readCounted_write
      (ComponentKernel.projection_readCounted_write readUnary_encode) xs tail
  have last : readCounted (readCounted readUnary) (writeList (writeList unary) rows) =
      some (rows, []) := by simpa using codec rows []
  simp [applyRowCaps, capRowsInput, codec, last]

theorem capRowsWord_cappedOccurrence (caps : List (List Nat)) (T : TableRecord) {width : Nat}
    (scope : T.scope.length ≤ width) (capTokens : ∀ c ∈ caps, ListFits width c)
    (rowCount : T.rows.length ≤ width) (rowTokens : ∀ r ∈ T.rows, ListFits width r) :
    capRowsWord width (capRowsInput (localCaps caps T.scope) T.rows) =
      writeList (writeList unary) (cappedOccurrence caps T).rows := by
  rw [capRowsWord_exact _ _ (by simpa [localCaps] using scope) ?_ rowCount rowTokens]
  · simp only [cappedOccurrence]
    rw [show rowPasses (localCaps caps T.scope) = rowAllowed caps T from
      funext (rowPasses_localCaps caps T)]
  · intro c hc
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    cases h : caps[i]? with
    | none => simp [ListFits]
    | some cap => simpa [h] using capTokens cap (List.mem_of_getElem? h)

noncomputable def capRowsRoutine (width : Nat) : OracleDriver.WordRoutine id id (capRowsWord width) :=
  boundedWordMapRoutine (2 * (width + 1) ^ 3) applyRowCaps

theorem capRowsRoutine_work (width : Nat) (input : Word) :
    (capRowsRoutine width).work input = input.length + 1 := rfl

/-- Width for one projected occurrence, measured after its old variable
ordinals have been resolved. It is independent of the number of variables. -/
def capRowsWidth (d k : Nat) : Nat :=
  max k (max d (ComponentKernel.projectionRowsBudget d k))

theorem capRowsWord_query {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
    {w : (Fin m → A) → A} {S : Frame.{u,0} w} (number : A ≃ Fin (Fintype.card A))
    (q : Query S.D) (T : ExplicitTable (fun x : q.retained => S.D x.val))
    {k : Nat} (arity : T.scope.card ≤ k) :
    let P := encodedOccurrence number q T
    let caps := encodedCaps number q
    capRowsWord (capRowsWidth (Fintype.card A) k)
        (capRowsInput (localCaps caps P.scope) P.rows) =
      writeList (writeList unary)
        ((ofLex (tableKey ((queryProjection q).cappedTable q.caps T))).2.map
          (fun row => row.map (token number))) := by
  dsimp only
  let d := Fintype.card A
  let width := capRowsWidth d k
  have hcard : d ≤ width := (Nat.le_max_left ..).trans (Nat.le_max_right ..)
  have hk : k ≤ width := Nat.le_max_left ..
  have rowLen : (writeList (writeList unary) (encodedOccurrence number q T).rows).length ≤ width :=
    (ComponentKernel.encodedRows_budget (S := queryProjection q) number T arity).trans
      ((Nat.le_max_right ..).trans (Nat.le_max_right ..))
  rw [capRowsWord_cappedOccurrence (width := width)]
  · exact congrArg (fun R : TableRecord => writeList (writeList unary) R.rows)
      (cappedOccurrence_exact number q T)
  · simpa [encodedOccurrence] using arity.trans hk
  · intro c hc
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hc
    refine ⟨?_, ?_⟩
    · rw [encodedCap, List.length_map, Finset.length_sort]
      exact (Finset.card_le_univ _).trans
        ((Fintype.card_le_of_injective (Subtype.val : S.D x.val → A) Subtype.val_injective).trans hcard)
    · intro i hi
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hi
      exact (number a.val).isLt.le.trans hcard
  · exact (count_le_length _ _).trans rowLen
  · intro r hr
    exact listFits_of_length ((field_le_length _ _ hr).trans rowLen)

end RepinKernel

namespace CountedUnary

open TimeModelSpec (Word unary readUnary separatePair optionalPair)
open FrameEncodingSpec (writeList readCounted)
open OracleDriver (ExactRun)
open Turing TM2.Stmt

private def takeTokens : Nat → Word → Option (Word × Word)
  | 0, input => some ([], input)
  | n + 1, input =>
    (readUnary input).bind fun (k, rest) =>
      (takeTokens n rest).map fun (taken, tail) => (unary k ++ taken, tail)

/-- Extract the original self-delimiting serialization of one counted list
of unary tokens from the input and retain the tail. -/
def split (input : Word) : Option (Word × Word) :=
  (readUnary input).bind fun (n, rest) =>
    (takeTokens n rest).map fun (taken, tail) => (unary n ++ taken, tail)

private theorem unary_exact (n : Nat) (rest : Word) :
    readUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readUnary (true :: (unary n ++ rest)) = _
    simp only [TimeModelSpec.readUnary, ih, Option.map_some]

private theorem takeTokens_exact (xs : List Nat) (rest : Word) :
    takeTokens xs.length (xs.flatMap unary ++ rest) = some (xs.flatMap unary, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [takeTokens, List.append_assoc, unary_exact, ih]

theorem split_exact (xs : List Nat) (rest : Word) :
    split (writeList unary xs ++ rest) = some (writeList unary xs, rest) := by
  simp only [split, writeList, List.append_assoc, unary_exact, Option.bind_some, takeTokens_exact,
    Option.map_some]

theorem split_readCounted (input : Word) :
    split input = (readCounted readUnary input).map fun (xs, rest) => (writeList unary xs, rest) := by
  have ht (n : Nat) (w : Word) :
      takeTokens n w = (TimeModelSpec.readList readUnary n w).map fun (xs, rest) =>
        (xs.flatMap unary, rest) := by
    induction n generalizing w with
    | zero => rfl
    | succ n ih =>
      cases r : readUnary w with
      | none => simp [takeTokens, TimeModelSpec.readList, r]
      | some p =>
        obtain ⟨k, tail⟩ := p
        simp only [takeTokens, r, Option.bind_some, TimeModelSpec.readList, ih]
        cases t : TimeModelSpec.readList readUnary n tail with
        | none => simp [t]
        | some p =>
          cases p
          simp [t]
  cases r : readUnary input with
  | none => simp [split, readCounted, r]
  | some p =>
    obtain ⟨n, tail⟩ := p
    simp only [split, readCounted, r, Option.bind_some, ht]
    cases result : TimeModelSpec.readList readUnary n tail with
    | none => simp [result]
    | some p =>
      obtain ⟨xs, rest⟩ := p
      have hlen : xs.length = n := by
        clear ht r
        induction n generalizing tail xs rest with
        | zero =>
          simp [TimeModelSpec.readList] at result
          simp [result.1]
        | succ n ih =>
          cases r : readUnary tail with
          | none => simp [TimeModelSpec.readList, r] at result
          | some p =>
            obtain ⟨v, suffix⟩ := p
            cases h : TimeModelSpec.readList readUnary n suffix with
            | none => simp [TimeModelSpec.readList, r, h] at result
            | some p =>
              obtain ⟨values, remaining⟩ := p
              simp [TimeModelSpec.readList, r, h] at result
              obtain ⟨rfl, rfl⟩ := result
              rw [List.length_cons, ih suffix values remaining h]
      simp [writeList, result, hlen]

private theorem readUnary_sound {input : Word} {k : Nat} {tail : Word}
    (h : readUnary input = some (k, tail)) : unary k ++ tail = input := by
  induction input generalizing k with
  | nil => simp [TimeModelSpec.readUnary] at h
  | cons bit input ih =>
    cases bit with
    | false =>
      simp [TimeModelSpec.readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      cases r : readUnary input with
      | none => simp [TimeModelSpec.readUnary, r] at h
      | some pair =>
        obtain ⟨n, rest⟩ := pair
        simp [TimeModelSpec.readUnary, r] at h
        obtain ⟨rfl, rfl⟩ := h
        change true :: (unary n ++ rest) = true :: input
        rw [ih r]

private theorem takeTokens_sound {n : Nat} {input taken tail : Word}
    (h : takeTokens n input = some (taken, tail)) : taken ++ tail = input := by
  induction n generalizing input taken with
  | zero =>
    change some ([], input) = some (taken, tail) at h
    cases h
    rfl
  | succ n ih =>
    cases r : readUnary input with
    | none => simp [takeTokens, r] at h
    | some pair =>
      obtain ⟨v, rest⟩ := pair
      cases s : takeTokens n rest with
      | none => simp [takeTokens, r, s] at h
      | some pair =>
        obtain ⟨values, suffix⟩ := pair
        simp [takeTokens, r, s] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [List.append_assoc, ih s, readUnary_sound r]

theorem split_sound {input taken tail : Word}
    (h : split input = some (taken, tail)) : taken ++ tail = input := by
  cases r : readUnary input with
  | none => simp [split, r] at h
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    cases s : takeTokens n rest with
    | none => simp [split, r, s] at h
    | some pair =>
      obtain ⟨values, suffix⟩ := pair
      simp [split, r, s] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [List.append_assoc, takeTokens_sound s, readUnary_sound r]

private def tag (input : Word) : Word :=
  input.flatMap fun b => [true, b]

private theorem tag_append (a b : Word) : tag (a ++ b) = tag a ++ tag b := by
  simp [tag]

private theorem tag_length (input : Word) : (tag input).length = 2 * input.length := by
  induction input with
  | nil => rfl
  | cons b input ih =>
    simp only [tag, List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons] at ih ⊢
    omega

private theorem separate_eq (head tail : Word) :
    separatePair (head, tail) = tag head ++ false :: tail := rfl

theorem output_length (input : Word) :
    (optionalPair (split input)).length ≤ 2 * input.length + 2 := by
  cases h : split input with
  | none => simp [TimeModelSpec.optionalPair]
  | some pair =>
    obtain ⟨taken, tail⟩ := pair
    have lengths := congrArg List.length (split_sound h)
    simp only [List.length_append] at lengths
    simp only [TimeModelSpec.optionalPair, List.length_cons, separate_eq, List.length_append, tag_length]
    omega

private theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := rfl

private theorem unary_len (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private inductive Stack | input | counter | buffer | output
  deriving DecidableEq

private inductive Phase | count | choose | value | suffix | restore | clearCount | clearBuffer
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .counter, .buffer, .output}, fun x => by cases x <;> simp⟩

private instance : Fintype Phase :=
  ⟨{.count, .choose, .value, .suffix, .restore, .clearCount, .clearBuffer},
    fun x => by cases x <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Stack => Bool) Phase (Option Bool)
private def jump (p : Phase) : Stmt := load (fun _ => none) (goto fun _ => p)
private def finish : Stmt := load (fun _ => none) halt
private def bit (s : Option Bool) : Bool := s.getD false
private def popBit (k : Stack) (present absent : Stmt) : Stmt :=
  pop k (fun _ b => b) (branch Option.isSome present absent)
private def pushTag (next : Stmt) : Stmt :=
  push .buffer (fun _ => true) (push .buffer bit next)

private def program : Phase → Stmt
  | .count => popBit .input
    (pushTag (branch bit (push .counter (fun _ => true) (jump .count)) (jump .choose)))
    (jump .clearCount)
  | .choose => popBit .counter (jump .value)
    (push .buffer (fun _ => false) (jump .suffix))
  | .value => popBit .input (pushTag (branch bit (jump .value) (jump .choose)))
    (jump .clearCount)
  | .suffix => popBit .input (push .buffer bit (jump .suffix)) (jump .restore)
  | .restore => popBit .buffer (push .output bit (jump .restore)) (push .output (fun _ => true) finish)
  | .clearCount => popBit .counter (jump .clearCount) (jump .clearBuffer)
  | .clearBuffer => popBit .buffer (jump .clearBuffer) finish

private abbrev machine : FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ _ := Bool
  Λ := Phase
  main := .count
  σ := Option Bool
  initialState := none
  m := program

private def words (input count buffer output : Word) : Stack → Word
  | .input => input
  | .counter => count
  | .buffer => buffer
  | .output => output

@[simp] private theorem update_input (i n b o x : Word) :
    Function.update (words i n b o) Stack.input x = words x n b o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_counter (i n b o x : Word) :
    Function.update (words i n b o) Stack.counter x = words i x b o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_buffer (i n b o x : Word) :
    Function.update (words i n b o) Stack.buffer x = words i n x o := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_output (i n b o x : Word) :
    Function.update (words i n b o) Stack.output x = words i n b x := by
  funext j
  cases j <;> rfl

private def cfg (phase : Option Phase) (input count buffer output : Word) : machine.Cfg :=
  ⟨phase, none, words input count buffer output⟩

private abbrev running (phase : Phase) (input : Word) (n : Nat) (buffer : Word) :=
  cfg (some phase) input (List.replicate n true) buffer []
private abbrev stopped := cfg none [] [] []

private def Within (a b : machine.Cfg) (budget : Nat) : Prop :=
  ∃ ticks ≤ budget, ExactRun machine.step a b ticks

private theorem one {a b : machine.Cfg} (step : machine.step a = some b) :
    Within a b 1 :=
  ⟨1, le_rfl, OracleDriver.ExactRun.one step⟩

private theorem widen {a b : machine.Cfg} {n m : Nat}
    (run : Within a b n) (bound : n ≤ m) : Within a b m := by
  obtain ⟨ticks, time, run⟩ := run
  exact ⟨ticks, time.trans bound, run⟩

private theorem join {a b c : machine.Cfg} {n m l : Nat}
    (left : Within a b n) (right : Within b c m) (bound : n + m ≤ l) :
    Within a c l := by
  obtain ⟨n', hn, left⟩ := left
  obtain ⟨m', hm, right⟩ := right
  exact ⟨n' + m', by omega, OracleDriver.ExactRun.append left right⟩

private theorem next {a b c : machine.Cfg} {m n : Nat}
    (step : machine.step a = some b) (rest : Within b c m) (bound : 1 + m ≤ n) :
    Within a c n := join (one step) rest bound

local macro "counted_step" : tactic =>
  `(tactic| simp [FinTM2.step, TM2.step, TM2.stepAux, cfg, program, jump, popBit,
    bit, finish, words, List.replicate_succ, pushTag] <;> rfl)

private theorem clearBuffer (buffer : Word) :
    Within (running .clearBuffer [] 0 buffer) (stopped []) (buffer.length + 1) := by
  induction buffer with
  | nil => exact one (by counted_step)
  | cons b buffer ih => exact next (by counted_step) ih (by simp; omega)

private theorem clearCount (n : Nat) (buffer : Word) :
    Within (running .clearCount [] n buffer) (stopped []) (n + buffer.length + 2) := by
  induction n with
  | zero => exact next (by counted_step) (clearBuffer buffer) (by omega)
  | succ n ih => exact next (by counted_step) ih (by omega)

private theorem restore (buffer output : Word) :
    Within (cfg (some .restore) [] [] buffer output) (stopped (true :: (buffer.reverse ++ output)))
      (buffer.length + 1) := by
  induction buffer generalizing output with
  | nil => exact one (by counted_step)
  | cons b buffer ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    exact next (by counted_step) (ih (b :: output)) (by simp; omega)

private theorem suffix (input buffer : Word) :
    Within (running .suffix input 0 buffer) (stopped (true :: (buffer.reverse ++ input)))
      (2 * input.length + buffer.length + 2) := by
  induction input generalizing buffer with
  | nil =>
    simpa using next (by counted_step :
      machine.step (running .suffix [] 0 buffer) = some (cfg (some .restore) [] [] buffer []))
        (restore buffer []) (by omega)
  | cons b input ih =>
    rw [show buffer.reverse ++ b :: input = (b :: buffer).reverse ++ input by
        simp [List.reverse_cons, List.append_assoc]]
    exact next (by counted_step) (ih (b :: buffer)) (by simp; omega)

private theorem value (input : Word) (n : Nat) (buffer : Word) :
    match readUnary input with
    | none =>
      Within (running .value input n buffer) (stopped [])
        (3 * input.length + n + buffer.length + 3)
    | some (k, rest) =>
      rest.length + k + 1 = input.length ∧
      Within (running .value input n buffer)
        (running .choose rest n ((tag (unary k)).reverse ++ buffer)) (k + 1) := by
  induction input generalizing buffer with
  | nil => exact next (by counted_step) (clearCount n buffer) (by simp; omega)
  | cons b input ih =>
    cases b with
    | false =>
      change input.length + 0 + 1 = (false :: input).length ∧
        Within (running .value (false :: input) n buffer)
          (running .choose input n (false :: true :: buffer)) 1
      exact ⟨rfl, one (by counted_step)⟩
    | true =>
      have run := ih (true :: true :: buffer)
      cases r : readUnary input with
      | none =>
        simp only [TimeModelSpec.readUnary, r, Option.map_none] at run ⊢
        exact next (by counted_step) run (by simp; omega)
      | some p =>
        obtain ⟨k, rest⟩ := p
        simp only [TimeModelSpec.readUnary, r, Option.map_some] at run ⊢
        have buff : (tag (unary (k + 1))).reverse ++ buffer =
            (tag (unary k)).reverse ++ true :: true :: buffer := by
          simp [unary_succ, tag, List.reverse_cons, List.append_assoc]
        rw [buff]
        exact ⟨by simp; omega, next (by counted_step) run.2 (by omega)⟩

private def render (buffer : Word) : Option (Word × Word) → Word
  | none => []
  | some (taken, tail) => true :: (buffer.reverse ++ separatePair (taken, tail))

private theorem choose (n : Nat) (input buffer : Word) :
    Within (running .choose input n buffer) (stopped (render buffer (takeTokens n input)))
      (3 * input.length + n + buffer.length + 4) := by
  induction n generalizing input buffer with
  | zero =>
    change Within _ (stopped (true :: (buffer.reverse ++ false :: input))) _
    rw [show buffer.reverse ++ false :: input = (false :: buffer).reverse ++ input by
      simp [List.reverse_cons, List.append_assoc]]
    exact next (by counted_step) (suffix input (false :: buffer)) (by simp; omega)
  | succ n ih =>
    have run := value input n buffer
    cases r : readUnary input with
    | none =>
      simp only [r] at run
      simp [takeTokens, r, render]
      exact next (by counted_step) run (by omega)
    | some p =>
      obtain ⟨v, rest⟩ := p
      simp only [r] at run
      have recurse := ih rest ((tag (unary v)).reverse ++ buffer)
      have target : render ((tag (unary v)).reverse ++ buffer) (takeTokens n rest) =
          render buffer (takeTokens (n + 1) input) := by
        cases out : takeTokens n rest with
        | none => simp [takeTokens, r, out, render]
        | some p =>
          cases p
          simp [takeTokens, r, out, render, separate_eq, tag_append, List.append_assoc]
      rw [target] at recurse
      have budget : ((tag (unary v)).reverse ++ buffer).length =
          2 * (v + 1) + buffer.length := by simp [tag_length]
      exact next (by counted_step)
        (join (l := 3 * input.length + n + buffer.length + 4) run.2 recurse (by
          have h := run.1
          rw [budget]
          omega)) (by omega)

private theorem count (input : Word) (n : Nat) (buffer : Word) :
    Within (running .count input n buffer)
      (stopped (render buffer ((readUnary input).bind fun (k, rest) =>
        (takeTokens (k + n) rest).map fun (taken, tail) => (unary k ++ taken, tail))))
      (5 * input.length + n + buffer.length + 5) := by
  induction input generalizing n buffer with
  | nil => exact next (by counted_step) (clearCount n buffer) (by simp; omega)
  | cons b input ih =>
    cases b with
    | false =>
      have run := choose n input (false :: true :: buffer)
      have target : render (false :: true :: buffer) (takeTokens n input) =
          render buffer ((takeTokens n input).map fun (taken, tail) => (unary 0 ++ taken, tail)) := by
        cases out : takeTokens n input with
        | none => rfl
        | some p =>
          cases p
          simp [render, separate_eq, unary, tag, List.reverse_cons, List.append_assoc]
      rw [target] at run
      change Within _ (stopped (render buffer
        ((takeTokens (0 + n) input).map fun (taken, tail) => (unary 0 ++ taken, tail)))) _
      rw [Nat.zero_add]
      exact next (by counted_step) run (by simp; omega)
    | true =>
      have run := ih (n + 1) (true :: true :: buffer)
      cases r : readUnary input with
      | none =>
        simp only [TimeModelSpec.readUnary, r, Option.map_none] at run ⊢
        exact next (by counted_step) run (by simp; omega)
      | some p =>
        obtain ⟨k, rest⟩ := p
        simp [TimeModelSpec.readUnary, r] at run ⊢
        rw [show k + 1 + n = k + (n + 1) by omega]
        have target : render (true :: true :: buffer)
            ((takeTokens (k + (n + 1)) rest).map fun (taken, tail) => (unary k ++ taken, tail)) =
            render buffer ((takeTokens (k + (n + 1)) rest).map fun (taken, tail) =>
              (unary (k + 1) ++ taken, tail)) := by
          cases out : takeTokens (k + (n + 1)) rest with
          | none => rfl
          | some p =>
            cases p
            simp [render, separate_eq, unary_succ, tag, List.reverse_cons, List.append_assoc]
        rw [target] at run
        exact next (by counted_step) run (by omega)

private theorem init_eq (input : Word) :
    initList machine input = running .count input 0 [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem halt_eq (output : Word) :
    haltList machine output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext j
  cases j <;> rfl

private theorem runs (input : Word) :
    Within (initList machine input) (haltList machine (optionalPair (split input)))
      (5 * input.length + 5) := by
  rw [init_eq, halt_eq]
  have h : render [] (split input) = optionalPair (split input) := by
    cases out : split input with
    | none => rfl
    | some p =>
      cases p
      rfl
  rw [← h]
  simpa [split] using count input 0 []

/-- Verified linear-time extraction of one actual encoded ordinal list
from a word prefix, including the unmodified suffix and malformed inputs. -/
noncomputable def routine : OracleDriver.WordRoutine id optionalPair split where
  code := {
    tm := machine
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := 5 * Polynomial.X + 5
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
          using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

theorem routine_work (input : Word) : routine.work input ≤ 5 * input.length + 5 :=
  (Classical.choose_spec (runs input)).1

end CountedUnary

namespace CountedCursor

noncomputable section

open TimeModelSpec (Word unary readUnary separatePair)
open FrameEncodingSpec (writeList)
open OracleDriver Turing Turing.TM2.Stmt
open Function (update)
open private update_joinedWords from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.OracleDriver

/-- Select a zero-based member in a concatenation of counted unary lists,
retaining the suffix immediately after the selected member. -/
def select : Nat → Word → Option (Word × Word)
  | 0, input => CountedUnary.split input
  | n + 1, input => (CountedUnary.split input).bind fun (_, tail) => select n tail

def argument (n : Nat) (fields : List (List Nat)) : Word :=
  unary n ++ fields.flatMap (writeList unary)

def readCursor (input : Word) : Option (Word × Word) :=
  (readUnary input).bind fun (n, input) => select n input

private theorem unary_exact (n : Nat) (rest : Word) :
    readUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readUnary (true :: (unary n ++ rest)) = _
    simp only [TimeModelSpec.readUnary, ih, Option.map_some]

theorem readCursor_exact (n : Nat) (fields : List (List Nat)) :
    readCursor (argument n fields) =
      (fields[n]?).map fun field =>
        (writeList unary field, (fields.drop (n + 1)).flatMap (writeList unary)) := by
  rw [readCursor, argument, unary_exact]
  change select n (fields.flatMap (writeList unary)) = _
  induction n generalizing fields with
  | zero =>
    cases fields with
    | nil => rfl
    | cons field fields =>
      simp only [select, List.flatMap_cons, CountedUnary.split_exact]
      rfl
  | succ n ih =>
    cases fields with
    | nil => rfl
    | cons field fields =>
      simp only [select, List.flatMap_cons, CountedUnary.split_exact, Option.bind_some]
      exact ih fields

theorem readCursor_exact_suffix (n : Nat) (fields : List (List Nat)) (trailing : Word)
    {field : List Nat} (found : fields[n]? = some field) :
    readCursor (unary n ++ (fields.flatMap (writeList unary) ++ trailing)) =
      some (writeList unary field, (fields.drop (n + 1)).flatMap (writeList unary) ++ trailing) := by
  rw [readCursor, unary_exact]
  change select n (fields.flatMap (writeList unary) ++ trailing) = _
  induction n generalizing fields with
  | zero =>
    cases fields with
    | nil => simp at found
    | cons first rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst first
      simp only [select, List.flatMap_cons, List.append_assoc, CountedUnary.split_exact]
      rfl
  | succ n ih =>
    cases fields with
    | nil => simp at found
    | cons first rest =>
      simp only [List.flatMap_cons, List.append_assoc, select, CountedUnary.split_exact,
        Option.bind_some]
      exact ih rest found

private theorem select_length {n : Nat} {input taken tail : Word}
    (h : select n input = some (taken, tail)) :
    taken.length + tail.length ≤ input.length := by
  induction n generalizing input with
  | zero =>
    exact le_of_eq (by
      simpa using congrArg List.length (CountedUnary.split_sound h))
  | succ n ih =>
    cases rhs : CountedUnary.split input with
    | none => simp [select, rhs] at h
    | some word =>
      obtain ⟨first, rest⟩ := word
      have nextField : select n rest = some (taken, tail) := by simpa [select, rhs] using h
      have step := congrArg List.length (CountedUnary.split_sound rhs)
      simp only [List.length_append] at step
      have result := ih nextField
      omega

private inductive Key | arg | ordinal
  deriving DecidableEq

private inductive Phase
  | index | choose | invoke (last : Bool) | returned (last : Bool) | skip | clear
  deriving DecidableEq, Fintype

private instance : Fintype Key :=
  ⟨{.arg, .ordinal}, fun x => by cases x <;> simp⟩

private noncomputable def banks (_ : Unit) : Routine := CountedUnary.routine.bank

private abbrev Stmt := OracleDriver.Stmt (K := Key) (L := Phase) banks

private def jump (p : Phase) : Stmt :=
  load (fun st => remember banks st none) (goto fun _ => .inl p)
private def finish : Stmt := load (fun st => remember banks st none) halt
private def bit (s : Store banks) : Bool := s.1.getD false
private def keep (k : Key) (value : Bool) (next : Stmt) : Stmt :=
  push (wordStack banks k) (fun _ => value) next
private def popBit (k : Key) (present absent : Stmt) : Stmt :=
  pop (wordStack banks k) (remember banks) (branch (fun st => st.1.isSome) present absent)

private def driver : Phase → Stmt
  | .index => popBit .arg (branch bit (keep .ordinal true (jump .index)) (jump .choose))
    (jump .clear)
  | .choose => popBit .ordinal (jump (.invoke false)) (jump (.invoke true))
  | .invoke b => enterCall banks (.invoke b) () .arg .arg (.returned b)
  | .returned true => finish
  | .returned false => popBit .arg (jump .skip) (jump .clear)
  | .skip => popBit .arg
    (branch bit (popBit .arg (jump .skip) (jump .clear)) (jump .choose)) (jump .clear)
  | .clear => popBit .ordinal (jump .clear) finish

private noncomputable abbrev tm : FinTM2 := machine banks driver .arg .arg .index

private def words (input ordinal : Word) : Option Key → Word
  | none => []
  | some .arg => input
  | some .ordinal => ordinal

@[simp] private theorem update_arg (input ordinal next : Word) :
    update (words input ordinal) (some .arg) next = words next ordinal := by
  funext k
  rcases k with _ | k
  · rfl
  · cases k <;> rfl

@[simp] private theorem update_ordinal (input ordinal next : Word) :
    update (words input ordinal) (some .ordinal) next = words input next := by
  funext k
  rcases k with _ | k
  · rfl
  · cases k <;> rfl

private noncomputable abbrev running (p : Phase) (input : Word) (n : Nat) :=
  quiet banks p (words input (List.replicate n true))

private noncomputable abbrev stopped (output : Word) : tm.Cfg :=
  ⟨none, initialStore banks, joinedWords banks (words output [])⟩

private theorem init_eq (input : Word) : initList tm input = running .index input 0 := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  rcases k with k | k
  · rcases k with _ | k
    · rfl
    · cases k <;> rfl
  · rfl

private theorem halt_eq (output : Word) : haltList tm output = stopped output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  rcases k with k | k
  · rcases k with _ | k
    · rfl
    · cases k <;> rfl
  · rfl

private def Within (a b : tm.Cfg) (bound : Nat) : Prop :=
  ∃ t ≤ bound, ExactRun tm.step a b t

private theorem one {a b : tm.Cfg} (step : tm.step a = some b) : Within a b 1 :=
  ⟨1, le_rfl, ExactRun.one step⟩

private theorem join {a b c : tm.Cfg} {n m k : Nat}
    (first : Within a b n) (rest : Within b c m) (bound : n + m ≤ k) : Within a c k := by
  obtain ⟨n', hn, first⟩ := first
  obtain ⟨m', hm, rest⟩ := rest
  exact ⟨n' + m', by omega, first.append rest⟩

private theorem next {a b c : tm.Cfg} {m k : Nat}
    (step : tm.step a = some b) (rest : Within b c m) (bound : 1 + m ≤ k) : Within a c k :=
  join (one step) rest bound

private theorem widen {a b : tm.Cfg} {m k : Nat}
    (run : Within a b m) (bound : m ≤ k) : Within a b k := by
  obtain ⟨m', hm, run⟩ := run
  exact ⟨m', hm.trans bound, run⟩

local macro "cursor_step" : tactic => `(tactic|
  simp [tm, machine, FinTM2.step, TM2.step, TM2.stepAux, quiet, driver, link,
    popBit, keep, jump, finish, bit, remember, initialStore, joinedWords_word,
    words, List.replicate_succ, ← update_joinedWords] <;> rfl)

private theorem clear (n : Nat) : Within (running .clear [] n) (stopped []) (n + 1) := by
  induction n with
  | zero => exact one (by cursor_step)
  | succ n ih => exact next (by cursor_step) ih (by omega)

private theorem separate_nil (tail : Word) : separatePair ([], tail) = false :: tail := rfl

private theorem separate_cons (b : Bool) (key tail : Word) :
    separatePair (b :: key, tail) = true :: b :: separatePair (key, tail) := rfl

private theorem skip (key tail : Word) (n : Nat) :
    Within (running .skip (separatePair (key, tail)) n) (running .choose tail n)
      (key.length + 1) := by
  induction key with
  | nil => exact one (by rw [separate_nil]; cursor_step)
  | cons b key ih =>
    rw [separate_cons]
    exact next (by cursor_step) ih (by simp; omega)

private theorem invoke (input : Word) (n : Nat) (last : Bool) :
    Within (running (.invoke last) input n)
      (running (.returned last) (TimeModelSpec.optionalPair (CountedUnary.split input)) n)
      (11 * input.length + 13) := by
  have run := (CountedUnary.routine.code.outputsFun input).evals_in_steps
  change ExactRun (banks ()).tm.step
    (initList (banks ()).tm (input.map (banks ()).inputAlphabet.symm))
    (haltList (banks ()).tm ((TimeModelSpec.optionalPair (CountedUnary.split input)).map (banks ()).outputAlphabet.symm))
    (CountedUnary.routine.work input) at run
  have call := call_exact banks driver () Key.arg Key.arg (.invoke last) (.returned last)
    rfl (words input (List.replicate n true)) rfl (TimeModelSpec.optionalPair (CountedUnary.split input)) run
  have hout := CountedUnary.output_length input
  change (TimeModelSpec.optionalPair (CountedUnary.split input)).length ≤ 2 * input.length + 2 at hout
  have ht := CountedUnary.routine_work input
  refine ⟨2 * (input.length + 1) + CountedUnary.routine.work input +
    2 * ((TimeModelSpec.optionalPair (CountedUnary.split input)).length + 1), ?_, ?_⟩
  · omega
  · simp only [update_arg, words, List.append_nil] at call
    exact call

private theorem choose (input : Word) (n : Nat) :
    Within (running .choose input n) (stopped (TimeModelSpec.optionalPair (select n input)))
      ((n + 1) * (12 * input.length + 18)) := by
  induction n generalizing input with
  | zero =>
    have done : Within (running (.returned true) (TimeModelSpec.optionalPair (CountedUnary.split input)) 0)
        (stopped (TimeModelSpec.optionalPair (CountedUnary.split input))) 1 := one (by cursor_step)
    exact next (by cursor_step) (join (k := 11 * input.length + 14) (invoke input 0 true) done
      (by omega)) (by simp; omega)
  | succ n ih =>
    have call := invoke input n false
    cases result : CountedUnary.split input with
    | none =>
      simp only [result, TimeModelSpec.optionalPair] at call
      have done : Within (running (.returned false) [] n) (stopped []) (n + 2) :=
        next (by cursor_step) (clear n) (by omega)
      have lin : n + 1 ≤ (n + 1) * (12 * input.length + 18) :=
        Nat.le_mul_of_pos_right _ (by omega)
      have first := join (k := 11 * input.length + n + 15) call done (by omega)
      have hbudget : 1 + (11 * input.length + n + 15) ≤
          (n + 1 + 1) * (12 * input.length + 18) := by
        rw [Nat.succ_mul (n + 1) (12 * input.length + 18)]
        omega
      simpa [select, result, TimeModelSpec.optionalPair] using (next (by cursor_step :
        tm.step (running .choose input (n + 1)) = some (running (.invoke false) input n))
        first hbudget)
    | some pair =>
      obtain ⟨key, tail⟩ := pair
      simp only [result, TimeModelSpec.optionalPair] at call
      have length := congrArg List.length (CountedUnary.split_sound result)
      simp only [List.length_append] at length
      have nextInput : Within (running (.returned false) (true :: separatePair (key, tail)) n)
          (running .choose tail n) (key.length + 2) :=
        next (by cursor_step) (skip key tail n) (by omega)
      have run := join (k := 12 * input.length + 15) call nextInput (by omega)
      have htail : tail.length ≤ input.length := by omega
      have remain := widen (ih tail) (Nat.mul_le_mul_left (n + 1) (show
        12 * tail.length + 18 ≤ 12 * input.length + 18 by omega))
      have whole : Within (running (.invoke false) input n)
          (stopped (TimeModelSpec.optionalPair (select n tail)))
          (12 * input.length + 15 + (n + 1) * (12 * input.length + 18)) :=
        join run remain (by omega)
      simpa [select, result] using (next (by cursor_step :
        tm.step (running .choose input (n + 1)) = some (running (.invoke false) input n))
        whole (k := (n + 1 + 1) * (12 * input.length + 18)) (by
          rw [Nat.succ_mul (n + 1) (12 * input.length + 18)]
          omega))

private theorem scan_valid (k n : Nat) (tail : Word) :
    Within (running .index (unary k ++ tail) n) (running .choose tail (k + n)) (k + 1) := by
  induction k generalizing n with
  | zero =>
    change Within (running .index (false :: tail) n) (running .choose tail (0 + n)) 1
    rw [Nat.zero_add]
    exact one (by cursor_step)
  | succ k ih =>
    change Within (running .index (true :: (unary k ++ tail)) n)
      (running .choose tail (k + 1 + n)) (k + 1 + 1)
    rw [show k + 1 + n = k + (n + 1) by omega]
    exact next (by cursor_step) (ih (n + 1)) (by omega)

private theorem scan_invalid {input : Word} (h : readUnary input = none) (n : Nat) :
    Within (running .index input n) (stopped []) (2 * input.length + n + 2) := by
  induction input generalizing n with
  | nil => exact next (by cursor_step) (clear n) (by simp; omega)
  | cons b input ih =>
    cases b with
    | false => simp [TimeModelSpec.readUnary] at h
    | true =>
      have hu : readUnary input = none := by
        cases r : readUnary input with
        | none => rfl
        | some p => simp [TimeModelSpec.readUnary, r] at h
      exact next (by cursor_step) (ih hu (n + 1)) (by simp; omega)

private theorem unary_sound {input : Word} {k : Nat} {tail : Word}
    (h : readUnary input = some (k, tail)) : unary k ++ tail = input := by
  induction input generalizing k with
  | nil => simp [TimeModelSpec.readUnary] at h
  | cons b input ih =>
    cases b with
    | false =>
      simp [TimeModelSpec.readUnary] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    | true =>
      cases r : readUnary input with
      | none => simp [TimeModelSpec.readUnary, r] at h
      | some pair =>
        obtain ⟨n, rest⟩ := pair
        simp [TimeModelSpec.readUnary, r] at h
        obtain ⟨rfl, rfl⟩ := h
        change true :: (unary n ++ rest) = true :: input
        rw [ih r]

theorem output_length (input : Word) :
    (TimeModelSpec.optionalPair (readCursor input)).length ≤ 2 * input.length + 2 := by
  cases read : readUnary input with
  | none => simp [readCursor, read, TimeModelSpec.optionalPair]
  | some pair =>
    obtain ⟨n, rest⟩ := pair
    cases result : select n rest with
    | none => simp [readCursor, read, result, TimeModelSpec.optionalPair]
    | some pair =>
      obtain ⟨key, tail⟩ := pair
      have hs := select_length result
      have hi := congrArg List.length (unary_sound read)
      simp only [List.length_append, unary, List.length_replicate, List.length_cons,
        List.length_nil, Nat.zero_add] at hi
      have hl : (separatePair (key, tail)).length = 2 * key.length + 1 + tail.length := by
        clear hs result
        induction key with
        | nil => simp [Nat.add_comm]
        | cons b key ih =>
          simp only [separate_cons, List.length_cons]
          omega
      simp only [readCursor, read, Option.bind_some, result, TimeModelSpec.optionalPair, List.length_cons, hl]
      omega

private theorem runs (input : Word) :
    Within (initList tm input) (haltList tm (TimeModelSpec.optionalPair (readCursor input)))
      ((input.length + 1) * (12 * input.length + 19)) := by
  rw [init_eq, halt_eq]
  cases r : readUnary input with
  | none =>
    simp only [readCursor, r]
    have bound := Nat.le_mul_of_pos_left (12 * input.length + 19)
      (show 0 < input.length + 1 by omega)
    exact widen (scan_invalid r 0) (by omega)
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    have split := unary_sound r
    have size := congrArg List.length split
    simp only [List.length_append, unary, List.length_replicate, List.length_cons,
      List.length_nil, Nat.zero_add] at size
    have hn : n + 1 ≤ input.length + 1 := by omega
    have htail : 12 * tail.length + 18 ≤ 12 * input.length + 18 := by omega
    have budget := Nat.mul_le_mul hn htail
    have whole := join (k := (n + 1) + (n + 1) * (12 * tail.length + 18))
      (scan_valid n 0 tail) (choose tail n) (by omega)
    rw [split] at whole
    rw [readCursor, r]
    simp only [Option.bind_some]
    apply widen whole
    calc
      (n + 1) + (n + 1) * (12 * tail.length + 18) ≤
          (input.length + 1) + (input.length + 1) * (12 * input.length + 18) :=
        Nat.add_le_add hn budget
      _ = (input.length + 1) * (12 * input.length + 19) := by
        rw [show 12 * input.length + 19 = (12 * input.length + 18) + 1 by omega,
          Nat.mul_add (input.length + 1) (12 * input.length + 18) 1, Nat.mul_one,
          Nat.add_comm (input.length + 1)]

/-- Each skipped element incurs the actual bank and transfer costs.
The quadratic bound includes copying retained suffixes and clearing
the ordinal counter on malformed input. -/
noncomputable def routine : WordRoutine id TimeModelSpec.optionalPair readCursor where
  code := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := (Polynomial.X + 1) * (12 * Polynomial.X + 19)
    outputsFun := fun input => {
      steps := Classical.choose (runs input)
      evals_in_steps := by
        simp only [Equiv.refl, List.map_id_fun, id_eq, Option.map_some]
        exact (Classical.choose_spec (runs input)).2
      steps_le_m := by
        simpa [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
          using (Classical.choose_spec (runs input)).1
    }
  }
  finiteAlphabet := Classical.choice
    (machine_finiteAlphabet banks driver Key.arg Key.arg Phase.index)

theorem routine_work (input : Word) :
    routine.work input ≤ (input.length + 1) * (12 * input.length + 19) :=
  (Classical.choose_spec (runs input)).1

end

end CountedCursor

theorem queryKey_conditional
    (_cap : FrameEncodingSpec.CapShapeStatement.{u})
    (_component : FrameEncodingSpec.ComponentShapeStatement.{u})
    (_control : FrameEncodingSpec.ControlCorrespondenceStatement.{u})
    (_externalSize : FrameEncodingSpec.ExternalSizeBound.{u,u})
    (_externalTime : FrameEncodingSpec.ExternalTime.{u,u})
    (_roundTrip : FrameEncodingSpec.FrameRoundTripStatement.{u})
    (_internalTime : FrameEncodingSpec.InternalTime.{u})
    (_normalize : FrameEncodingSpec.NormalizeCorrespondenceStatement.{u})
    (_normalizeShape : FrameEncodingSpec.NormalizeShapeStatement.{u})
    (_normalizedSize : FrameEncodingSpec.NormalizedSizeBoundStatement.{u})
    (_parseExact : FrameEncodingSpec.ParseExactStatement.{u})
    (_rawSize : FrameEncodingSpec.RawSizeBoundStatement.{u})
    (recordRoundTrip : FrameEncodingSpec.RecordRoundTrip)
    (_weakeningShape : FrameEncodingSpec.WeakeningShapeStatement.{u})
    : ClassPinPreparationWordsSpec.QueryKeyStatement.{u} := by
  intro A _ _ m w number S q r
  exact query_key_eq number S recordRoundTrip q r


namespace SavedLabelScan

open ClassPinPreparationWordsSpec
open FrameEncoding
open FrameEncodingSpec (readCounted writeList)
open TimeModelSpec (Word polyTime optionalPair separatePair unary readUnary readList pairWords)
/-- Preserve the whole saved label as a separately encoded field. -/
private def lookup (d : Nat) (input : Word) : Option Word :=
  match readLabel d input with
  | some (_, []) => some (separatePair (input, []))
  | _ => none

private theorem lookup_iff {d : Nat} {input answer : Word} :
    lookup d input = some answer ↔
      ∃ label : Option (LabelSlots d), input = writeLabel label ∧
        answer = separatePair (input, []) := by
  constructor
  · intro h
    cases hr : readLabel d input with
    | none => simp [lookup, hr] at h
    | some p =>
      obtain ⟨label, tail⟩ := p
      cases tail with
      | nil =>
        exact ⟨label, by simpa using readLabel_exact.mp hr, by simpa [lookup, hr] using h.symm⟩
      | cons bit tail => simp [lookup, hr] at h
  · rintro ⟨label, rfl, rfl⟩
    have hr : readLabel d (writeLabel label) = some (label, []) := readLabel_exact.mpr (by simp)
    simp [lookup, hr]

def fieldWidth (d : Nat) : Nat := d * (d + 1) + 1

theorem fieldLength {d : Nat} (label : Option (LabelSlots d)) :
    (writeLabel label).length ≤ fieldWidth d := by
  cases label with
  | none => simp [writeLabel, fieldWidth]
  | some slots =>
    simpa only [writeLabel, List.length_cons, fieldWidth] using Nat.succ_le_succ (WordLengths.writeSlots_length slots)

/-- Read one saved label, returning its exact serialized field and unexamined suffix. -/
def readField (d : Nat) (input : Word) : Option (Word × Word) :=
  (readLabel d input).map fun (label, tail) => (writeLabel label, tail)

private theorem scan_eq (d : Nat) (input : Word) :
    BoundedPrefix.read (fieldWidth d) (lookup d) input =
      (readField d input).map (fun (field, tail) => (separatePair (field, []), tail)) := by
  apply Option.ext
  intro p
  rcases p with ⟨answer, tail⟩
  constructor
  · intro h
    obtain ⟨used, _, hinput, hu⟩ := BoundedPrefix.read_sound h
    obtain ⟨label, rfl, rfl⟩ := lookup_iff.mp hu
    have hr := (readLabel_exact (d := d) (label := label) (input := input) (tail := tail)).mpr hinput
    simp [readField, hr]
  · intro h
    obtain ⟨⟨field, rest⟩, hfield, heq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨⟨label, suffix⟩, hlabel, hlabelEq⟩ := Option.map_eq_some_iff.mp hfield
    cases hlabelEq
    cases heq
    have hinput := readLabel_exact.mp hlabel
    rw [hinput]
    apply BoundedPrefix.read_complete (fieldLength label)
    · exact lookup_iff.mpr ⟨label, rfl, rfl⟩
    · intro pre hp hne
      cases hpre : lookup d pre with
      | none => rfl
      | some result =>
        obtain ⟨other, he, _⟩ := lookup_iff.mp hpre
        obtain ⟨extra, hext⟩ := hp
        have h₁ : readLabel d (writeLabel label) = some (label, []) := readLabel_exact.mpr (by simp)
        have h₂ : readLabel d (writeLabel label) = some (other, extra) :=
          readLabel_exact.mpr (by rw [← he, hext])
        have heq := Option.some.inj (h₁.symm.trans h₂)
        have hnil : extra = [] := (congrArg Prod.snd heq).symm
        exact (hne (by simpa [hnil] using hext)).elim

theorem readFieldTime (d : Nat) : polyTime id optionalPair (readField d) := by
  have htime := BoundedPrefix.time (fieldWidth d) (2 * fieldWidth d + 1) (lookup d) ?_
  · apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ htime
    intro input
    simp only [id_eq, BoundedPrefix.reply, scan_eq, Option.map_map]
    cases hr : readField d input with
    | none => rfl
    | some p =>
      obtain ⟨field, tail⟩ := p
      simp [TimeModelSpec.optionalPair, TimeModelSpec.separatePair, List.append_assoc]
  · intro seen answer hsize hlookup
    obtain ⟨_, _, rfl⟩ := lookup_iff.mp hlookup
    have hlen : (separatePair (seen, [])).length = 2 * seen.length + 1 := by
      simpa using TopicsUA.CSP.separatePair_length seen []
    omega

/-- Parse a counted prefix with one report per element, preserving both the
dictionary and the suffix after the last element. -/
def scanPrefix (readOne : Word → Word → Option (Word × Word))
    (input : Option (Word × Word)) : TableScan.ScanState := do
  let (store, words) ← input
  let (n, unread) ← readUnary words
  let (reports, tail) ← readList (readOne store) n unread
  pure (store, FrameWordScans.recordStream reports, tail)

open private encStateSize from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem encodedIntroTime :
    polyTime optionalPair (CountedWordLoop.encodeWith TableScan.encodeState) TableScan.prepareState :=
  RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun _ => rfl) (fun input => by
      simp only [CountedWordLoop.encodeWith, TableScan.prepareState, CountedWordLoop.encode]
      rw [show TableScan.encodeState (TableScan.readState (TableScan.prepare input).2) =
        (TableScan.prepare input).2 from TableScan.prepareState_enc input]
      rfl) TableScan.prepareTime

private theorem scanPrefix_eq (readOne : Word → Word → Option (Word × Word))
    (input : Option (Word × Word)) :
    TableScan.encodeState
      ((TableScan.stepState readOne)^[(TableScan.prepareState input).1]
        (TableScan.prepareState input).2) =
      TableScan.encodeState (scanPrefix readOne input) := by
  rw [TableScan.iteratedState_agrees, TableScan.prepareState_enc]
  cases input with
  | none => rfl
  | some p =>
    obtain ⟨store, words⟩ := p
    cases hp : readUnary words with
    | none => simp [TableScan.prepareState, TableScan.prepare, scanPrefix, hp, TableScan.encodeState]
    | some parsed =>
      obtain ⟨n, unread⟩ := parsed
      simp only [TableScan.prepareState, TableScan.prepare, scanPrefix, hp, Option.bind_eq_bind,
        Option.bind_some, Option.getD_some, TableScan.iterate_state]
      cases h : readList (readOne store) n unread with
      | none => rfl
      | some p =>
        rcases p with ⟨reports, tail⟩
        simp [TableScan.encodeState, FrameWordScans.recordStream]

theorem scanPrefixTime (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (hOne : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2)) :
    polyTime optionalPair TableScan.encodeState (scanPrefix readOne) := by
  obtain ⟨size, hsize⟩ := encStateSize readOne c hbound
  have stepTime := TableScan.stepStateTime readOne hOne
  have htime := FrameWordScans.polyTime_comp encodedIntroTime
    (CountedWordLoop.iterateEncodedTime stepTime size hsize)
  exact RetainedPair.reencode id (fun _ => rfl)
    (fun input => (scanPrefix_eq readOne input).symm) htime

theorem readField_exact {d : Nat} {input field tail : Word} (h : readField d input = some (field, tail)) :
    ∃ label : Option (LabelSlots d), field = writeLabel label ∧ input = field ++ tail := by
  obtain ⟨⟨label, rest⟩, hlabel, e⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact ⟨label, rfl, readLabel_exact.mp hlabel⟩

@[simp] theorem readField_writeLabel {d : Nat} (label : Option (LabelSlots d)) (tail : Word) :
    readField d (writeLabel label ++ tail) = some (writeLabel label, tail) := by
  have h : readLabel d (writeLabel label ++ tail) = some (label, tail) := readLabel_exact.mpr rfl
  simp [readField, h]

/-- Turn the saved label vector into an ordinal-addressable stream while leaving
the retained positions and the projected frame in the suffix. -/
def scanLabels (d : Nat) (input : Option (Word × Word)) : TableScan.ScanState :=
  scanPrefix (fun _ => readField d) input

theorem scanLabelsTime (d : Nat) :
    polyTime optionalPair TableScan.encodeState (scanLabels d) := by
  refine scanPrefixTime (fun _ => readField d) (fieldWidth d) ?_ ?_
  · intro store input field tail h
    obtain ⟨label, rfl, rfl⟩ := readField_exact h
    refine ⟨by simp, (fieldLength label).trans ?_⟩
    exact Nat.le_mul_of_pos_right (fieldWidth d) (by omega)
  · have htime := FrameWordScans.polyTime_comp RetainedPair.secondTime (readFieldTime d)
    exact htime

open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readList_writeLabels {d : Nat} (labels : List (Option (LabelSlots d))) (tail : Word) :
    readList (readField d) labels.length (labels.flatMap writeLabel ++ tail) =
      some (labels.map writeLabel, tail) := by
  induction labels with
  | nil => rfl
  | cons label labels ih =>
    simp [readList, List.append_assoc, ih]

theorem scanLabels_exact {d : Nat} (labels : List (Option (LabelSlots d))) (store tail : Word) :
    scanLabels d (some (store, writeList writeLabel labels ++ tail)) =
      some (store, FrameWordScans.recordStream (labels.map writeLabel), tail) := by
  simp [scanLabels, scanPrefix, writeList, List.append_assoc, readUnary_encode, readList_writeLabels]

end SavedLabelScan

section NativeAssembly

open TimeModelSpec (Word unary readUnary optionalPair separatePair polyTime)
open FrameEncodingSpec (FrameRecord TableRecord readCounted readTable recordOf writeList writeRecord)
open TopicsUA.CSP.FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private domainReply_written from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

theorem queryKey : ClassPinPreparationWordsSpec.QueryKeyStatement.{u} := by
  intro A _ _ m w number S q r
  exact query_key_eq number S FrameEncoding.recordRoundTrip q r

private theorem realizeWord {f : Word → Word}
    (r : OracleDriver.WordRoutine id id f) (p : Polynomial Nat)
    (hp : ∀ n, r.code.time.eval n ≤ p.eval n) : r.bank.realizes f p := by
  intro w
  let run := r.code.outputsFun w
  exact ⟨{ run with steps_le_m := run.steps_le_m.trans (hp _) }⟩

/-- Install the five timed transducers with one common polynomial bound. -/
theorem nativeTime_of_polyTime (ops : Operations)
    (hRoots : polyTime id id ops.roots) (hComponent : polyTime id id ops.component)
    (hPins : polyTime id id ops.pins) (hPrepare : polyTime id id ops.prepare)
    (hRepin : polyTime id id ops.repin) : ops.NativeTime := by
  obtain ⟨r⟩ := OracleDriver.WordRoutine.of_polyTime hRoots
  obtain ⟨c⟩ := OracleDriver.WordRoutine.of_polyTime hComponent
  obtain ⟨p⟩ := OracleDriver.WordRoutine.of_polyTime hPins
  obtain ⟨s⟩ := OracleDriver.WordRoutine.of_polyTime hPrepare
  obtain ⟨v⟩ := OracleDriver.WordRoutine.of_polyTime hRepin
  let bound := r.code.time + c.code.time + p.code.time + s.code.time + v.code.time
  refine ⟨r.bank, c.bank, p.bank, s.bank, v.bank, bound, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply realizeWord
    intro n
    simp only [bound, Polynomial.eval_add]
    omega


end NativeAssembly


namespace RepinHeader

open private tagged mapTime taggedPair triple taggedState from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinScopeReachWords

open ClassPinPreparationWordsSpec
open FrameEncoding
open FrameEncodingSpec (writeRecord writeList frameReply)
open TimeModelSpec (Word polyTime optionalPair separatePair unary pairWords unpairWords)
open private truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Sequence two checked readers, rejecting when the first reader rejects. -/
theorem bindTime {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → Option β} {g : β → Option γ}
    (hf : polyTime ea (tagged eb) f) (hg : polyTime eb (tagged ec) g) :
    polyTime ea (tagged ec) (fun x => (f x).bind g) := by
  have hrun := RetainedPair.runOptional hg
  have hrun' : polyTime (tagged eb) (tagged ec) (fun x => x.bind g) := by
    apply RetainedPair.reencode id (eb := (id : Word → Word)) ?_ ?_ hrun
    · intro input
      cases input <;> rfl
    · intro input
      cases input <;> rfl
  exact FrameWordScans.polyTime_comp hf hrun'

/-- Add the field to the dictionary for a subsequent lookup. -/
def keepField (reader : Word → Option (Word × Word)) (p : Word × Word) :
    Option (Word × Word) :=
  (reader p.2).map fun (field, tail) => (separatePair (p.1, field), tail)

theorem keepFieldTime {reader : Word → Option (Word × Word)}
    (hreader : polyTime id optionalPair reader) :
    polyTime separatePair optionalPair (keepField reader) := by
  have hfirst : polyTime triple separatePair (fun p => (p.1, p.2.1)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl)
      (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hsecond : polyTime triple id (fun p => p.2.2) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairSecond (id : Word → Word) separatePair)
      RetainedPair.secondTime
  have hproject : polyTime triple separatePair (fun p => (separatePair (p.1, p.2.1), p.2.2)) :=
    RetainedPair.fanout (eb := separatePair) (ec := (id : Word → Word)) hfirst hsecond
  have hm := mapTime hproject
  rw [taggedState, taggedPair] at hm
  have h := FrameWordScans.polyTime_comp (readTailTime hreader) hm
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro p
  cases hr : reader p.2 with
  | none => simp [keepField, readTail, hr]
  | some q => cases q; simp [keepField, readTail, hr]

private def consumeSlots (d : Nat) (input : Word) : Option (Word × Word) :=
  SavedLabelScan.readField d (true :: input)

private theorem consumeSlotsTime (d : Nat) : polyTime id optionalPair (consumeSlots d) :=
  FrameWordScans.polyTime_comp truePrefixTime (SavedLabelScan.readFieldTime d)

private theorem consumeSlots_exact {d : Nat} (slots : LabelSlots d) (tail : Word) :
    consumeSlots d (writeSlots slots ++ tail) = some (writeLabel (some slots), tail) := by
  exact SavedLabelScan.readField_writeLabel (some slots) tail

/-- Separate the original tested ordinal from the seed and previous value.
The selected new value is carried unchanged throughout. -/
def pinHead (d : Nat) (input : Word) : Option (Word × Word) := do
  let (saved, value) ← unpairWords input
  let context ← dropField UnaryField.split (value, saved)
  let context ← dropField (consumeSlots d) context
  let context ← keepField UnaryField.split context
  dropField UnaryField.split context

theorem pinHeadTime (d : Nat) : polyTime id optionalPair (pinHead d) := by
  have hpart := mapTime RetainedPair.swapTime
  rw [taggedPair] at hpart
  have hswap := FrameWordScans.polyTime_comp TopicsUA.CSP.unpairWords_polyTime hpart
  have hunary := dropFieldTime UnaryField.splitTime
  have hslots := dropFieldTime (consumeSlotsTime d)
  have hkeep := keepFieldTime UnaryField.splitTime
  rw [← taggedPair] at hswap hunary hslots hkeep ⊢
  have htime := bindTime (bindTime (bindTime (bindTime hswap hunary) hslots) hkeep) hunary
  apply RetainedPair.reencode id (fun _ => rfl) ?_ htime
  intro input
  cases h : unpairWords input with
  | none => simp [pinHead, h]
  | some p =>
    rcases p with ⟨saved, value⟩
    simp [pinHead, h, Option.bind_assoc]

theorem pinHead_exact {d : Nat} (pin : PinIndex d) (value tail : Word) :
    pinHead d (pairWords (writePin pin ++ tail) value) =
      some (separatePair (value, unary pin.tested), tail) := by
  simp [pinHead, dropField, keepField, writePin, List.append_assoc, UnaryField.split_exact,
    consumeSlots_exact]

/-- Parse the pin and dense label vector, preserving the retained-position
list and frame body for subsequent scans. -/
def read (d : Nat) (input : Word) : TableScan.ScanState :=
  SavedLabelScan.scanLabels d (pinHead d input)

theorem readTime (d : Nat) : polyTime id TableScan.encodeState (read d) :=
  FrameWordScans.polyTime_comp (pinHeadTime d) (SavedLabelScan.scanLabelsTime d)

theorem read_exact {d : Nat} (saved : PreparedRecord d) (value : Nat) :
    read d (pairWords (writePrepared saved) (unary value)) =
      some (separatePair (unary value, unary saved.pin.tested),
        FrameWordScans.recordStream (saved.labels.map writeLabel),
        writePositionList saved.retained ++ FrameEncodingSpec.writeRecord saved.projection) := by
  simp [read, writePrepared, List.append_assoc, pinHead_exact, SavedLabelScan.scanLabels_exact]

end RepinHeader


namespace RepinCap

open FrameEncoding
open ClassPinPreparationWordsSpec
open FrameEncodingSpec (writeList readCounted)
open TimeModelSpec (Word polyTime unary readUnary)
open private readUnary_exact readList_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- The cap kernel receives carrier tokens and two dense label fields.
All variable-ordinal addressing has already been performed. -/
def inputWord {d : Nat} (test : Bool) (value : Nat)
    (source target : Option (LabelSlots d)) (domain : List Nat) : Word :=
  [test] ++ unary value ++ writeLabel source ++ writeLabel target ++ writeList unary domain

private def slot (d : Nat) (f : Option (LabelSlots d)) (a : Nat) : Option (Fin (d + 1)) :=
  if h : a < d then f.map (fun labels => labels ⟨a, h⟩) else none

def cap (d : Nat) (test : Bool) (value : Nat) (source target : Option (LabelSlots d))
    (domain : List Nat) : List Nat :=
  if test then [value]
  else domain.filter (fun a => slot d target a == slot d source value)

private def applyCap (d : Nat) (input : Word) : Word :=
  let result : Option Word := do
    let test :: tail := input | none
    let (value, tail) ← readUnary tail
    let (source, tail) ← readLabel d tail
    let (target, tail) ← readLabel d tail
    let (domain, []) ← readCounted readUnary tail | none
    pure (writeList unary (cap d test value source target domain))
  result.getD []

def width (d : Nat) : Nat := 1 + (d + 1) + 2 * SavedLabelScan.fieldWidth d + (d + 1)^2

def render (d : Nat) (input : Word) : Word :=
  if input.length ≤ width d then applyCap d input else []

theorem renderTime (d : Nat) : polyTime id id (render d) :=
  ControlSummary.boundedLookup (width d) (render d) []
    (fun input h => by simp [render, Nat.not_le.mpr h]) (fun _ => Or.inr rfl)


theorem render_exact {d : Nat} (test : Bool) (value : Nat) (valueLt : value < d)
    (source target : Option (LabelSlots d)) (domain : List Nat) (count : domain.length ≤ d)
    (tokens : ∀ a ∈ domain, a < d) :
    render d (inputWord test value source target domain) =
      writeList unary (cap d test value source target domain) := by
  have hflat : (domain.flatMap unary).length ≤ domain.length * (d + 1) := by
    clear count
    induction domain with
    | nil => simp
    | cons a tail ih =>
      have ha : (unary a).length ≤ d + 1 := by
        simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
        exact Nat.succ_le_succ (tokens a (by simp)).le
      have ht := ih (fun b hb => tokens b (by simp [hb]))
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
  have hdom : (writeList unary domain).length ≤ (d + 1)^2 := by
    have hflat' := hflat.trans (Nat.mul_le_mul_right (d + 1) count)
    simp only [writeList, unary, List.length_append, List.length_replicate,
      List.length_singleton, List.append_assoc] at hflat' ⊢
    rw [pow_two, Nat.add_mul, Nat.one_mul]
    omega
  have hlen : (inputWord test value source target domain).length ≤ width d := by
    have h₁ := SavedLabelScan.fieldLength source
    have h₂ := SavedLabelScan.fieldLength target
    simp only [inputWord, List.length_append, List.length_singleton, unary, List.length_replicate,
      width]
    omega
  have hdomRead : readCounted readUnary (writeList unary domain) = some (domain, []) := by
    unfold readCounted writeList
    have hread : readUnary (unary domain.length ++ domain.flatMap unary) =
        some (domain.length, domain.flatMap unary) := readUnary_exact.mpr rfl
    simp only [hread, Option.bind_eq_bind, Option.bind_some]
    exact (readList_exact (read := readUnary) (write := unary)
      (fun {_ _ _} => readUnary_exact) domain (domain.flatMap unary) []).mpr (by simp)
  have hv (tail : Word) : readUnary (unary value ++ tail) = some (value, tail) :=
    readUnary_exact.mpr rfl
  have hl (label : Option (LabelSlots d)) (tail : Word) :
      readLabel d (writeLabel label ++ tail) = some (label, tail) := readLabel_exact.mpr rfl
  rw [render, ite_eq_left hlen]
  simp [applyCap, inputWord, List.append_assoc, hv, hl, hdomRead]

end RepinCap

namespace PinStreams

open TimeModelSpec (Word unary polyTime separatePair optionalPair pairWords readUnary)
open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (emit reply)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

theorem identityTime : polyTime (id : Word → Word) id id :=
  polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime

theorem firstTime : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
  FrameEncoding.ScopeMask.pairFirst id id

def consumeTag (f : Word → Word) (input : Word) : Word :=
  ((RetainedPair.nextArgument true input).map f).getD []

theorem consumeTagTime {f : Word → Word} (h : polyTime id id f) :
    polyTime id id (consumeTag f) := by
  have htime :=
    polyTime_comp (polyTime_comp RetainedPair.duplicateTime (RetainedPair.mapRight true h))
      RetainedPair.secondTime
  exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) htime

@[simp] theorem consumeTag_true (f : Word → Word) (tail : Word) :
    consumeTag f (true :: tail) = f tail := rfl

theorem consumeTag_optional {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (h : polyTime ea eb f) :
    polyTime (fun (p : Option α) => reply (p.map ea)) id (fun p => (p.map (eb ∘ f)).getD []) :=
  RetainedPair.reencode (id : Option α → Option α) (fun p => by cases p <;> rfl)
    (fun _ => rfl) (RetainedPair.runOptional h)

@[simp] theorem emit_stream (records : List Word) :
    emit (recordStream records) = true :: FrameWordScansSpec.writeCounted records :=
  RecordStream.emit_exact records

/-- Concatenate the payloads of an opaque record stream and prepend their
record count. The empty input is the valid empty stream. -/
def flattenCountedStream (input : Word) : Word :=
  consumeTag id (consumeTag CountedRecords.flatten (emit input))

theorem flattenCountedStreamTime : polyTime id id flattenCountedStream :=
  polyTime_comp (polyTime_comp (RetainedPair.forget FrameWordScans.emitTime)
    (consumeTagTime CountedRecords.flattenTime)) (consumeTagTime identityTime)

@[simp] theorem flattenCountedStream_exact (records : List Word) :
    flattenCountedStream (recordStream records) = unary records.length ++ records.flatten := by
  simp [flattenCountedStream, CountedRecords.flatten_writeCounted]

/-- Drop a leading unary count, preserving its following word. -/
def dropCount (input : Word) : Word := ((readUnary input).map Prod.snd).getD []

theorem dropCount_exact (n : Nat) (tail : Word) : dropCount (unary n ++ tail) = tail := by
  simp [dropCount, readUnary_exact.mpr (show unary n ++ tail = unary n ++ tail from rfl)]

/-- Flatten an opaque record stream while ignoring the additional record
count. The user-supplied transducer extracts the second field of a unary read. -/
def flattenStream (input : Word) : Word := dropCount (flattenCountedStream input)

@[simp] theorem flattenStream_exact (records : List Word) :
    flattenStream (recordStream records) = records.flatten := by
  simp [flattenStream, dropCount_exact]

theorem flattenStreamTime
    (hDrop : polyTime id id dropCount) : polyTime id id flattenStream :=
  polyTime_comp flattenCountedStreamTime hDrop

theorem dropCountTime_of_split
    (hSplit : polyTime id optionalPair
      (fun w => (readUnary w).map (fun (n, tail) => (unary n, tail)))) :
    polyTime id id dropCount := by
  have hOut := consumeTag_optional (eb := id) RetainedPair.secondTime
  have h := polyTime_comp (em := optionalPair) hSplit
    (RetainedPair.reencode (ec := optionalPair) (ed := id) (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) hOut)
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases r : readUnary input with
  | none => simp [dropCount, r]
  | some p => simp [dropCount, r]

end PinStreams

namespace ScopeProjection

open FrameEncoding
open TimeModelSpec (polyTime separatePair optionalPair readList)
open FrameEncodingSpec (frameReply)
open FrameWordScans (polyTime_comp recordStream)
open private readUnary_exact readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

def indexWord (p : Word × Word) : Word :=
  OrdinalSearch.result (OrdinalSearch.find (p.2 ++ p.1))

theorem indexWordTime : polyTime separatePair id indexWord := by
  have raw : polyTime id id
      (fun input => OrdinalSearch.result (OrdinalSearch.find input)) :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) OrdinalSearch.rawTime
  have sw : polyTime separatePair id (fun p : Word × Word => p.2 ++ p.1) :=
    polyTime_comp RetainedPair.swapTime RetainedPair.concatTime
  have h := polyTime_comp sw raw
  exact h

/-- Read one ambient coordinate and emit its new index or an empty report.
An empty report represents a deleted column. -/
def readIndex (store input : Word) : Option (Word × Word) :=
  (UnaryField.split input).map fun (key, tail) => (QueryDispatch.strip (indexWord (store, key)), tail)

theorem readIndexTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readIndex p.1 p.2) :=
  MappedPrefix.time UnaryField.split _ UnaryField.splitTime
    (polyTime_comp indexWordTime QueryDispatch.stripTime)

private def maskWord (p : Word × Word) : Word :=
  [(OrdinalSearch.find (p.2 ++ p.1)).isSome]

private theorem maskWordTime : polyTime separatePair id maskWord := by
  have hconstRaw := ControlSummary.boundedLookup 0 (fun _ : Word => [true]) [true]
    (fun _ _ => rfl) (fun _ => Or.inl (by simp))
  have hconst : polyTime unary id (fun _ : Nat => [true]) :=
    RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl) hconstRaw
  have hOption : polyTime OrdinalSearch.result id (fun x : Option Nat => (x.map fun _ => [true]).getD []) := by
    apply RetainedPair.reencode (id : Option Nat → Option Nat) ?_ ?_ (RetainedPair.runOptional hconst)
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
  have sw : polyTime separatePair id (fun p : Word × Word => p.2 ++ p.1) :=
    polyTime_comp RetainedPair.swapTime RetainedPair.concatTime
  have timed := polyTime_comp (polyTime_comp sw (polyTime_comp OrdinalSearch.rawTime hOption))
    (ControlSummary.replyOr_polyTime [false])
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ timed
  intro p
  change [(OrdinalSearch.find (p.2 ++ p.1)).isSome] =
    ControlSummary.replyOr [false] (((OrdinalSearch.find (p.2 ++ p.1)).map (fun _ => [true])).getD [])
  cases OrdinalSearch.find (p.2 ++ p.1) <;> rfl

/-- Read one ambient coordinate and record whether the output keeps it. -/
def readMask (store input : Word) : Option (Word × Word) :=
  (UnaryField.split input).map fun (key, tail) => (maskWord (store, key), tail)

theorem readMaskTime :
    polyTime separatePair optionalPair (fun p : Word × Word => readMask p.1 p.2) :=
  MappedPrefix.time UnaryField.split _ UnaryField.splitTime maskWordTime

private theorem strip_indexWord (p : Word × Word) :
    QueryDispatch.strip (indexWord p) =
      ((OrdinalSearch.find (p.2 ++ p.1)).map unary).getD [] := by
  unfold indexWord OrdinalSearch.result QueryDispatch.strip
  cases OrdinalSearch.find (p.2 ++ p.1) <;>
    rfl

theorem readIndex_bound (store input report tail : Word)
    (h : readIndex store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
  cases r : readUnary input with
  | none => simp [readIndex, UnaryField.split, r] at h
  | some pair =>
    obtain ⟨key, rest⟩ := pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (QueryDispatch.strip (indexWord (store, unary key)), rest) = some (report, tail)
        by simpa [readIndex, UnaryField.split, r] using h))
    have hlen := congrArg List.length (readUnary_exact.mp r)
    simp only [List.length_append] at hlen
    have keylen : (unary key).length = key + 1 := by simp [unary]
    have hb := OrdinalSearch.result_find_length (unary key ++ store)
    rw [strip_indexWord]
    simp only [List.length_append, Nat.one_mul] at hb ⊢
    cases f : OrdinalSearch.find (unary key ++ store) <;>
      simp [f, OrdinalSearch.result, frameReply] at hb ⊢ <;> omega

theorem readMask_bound (store input report tail : Word)
    (h : readMask store input = some (report, tail)) :
    tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
  cases r : readUnary input with
  | none => simp [readMask, UnaryField.split, r] at h
  | some pair =>
    obtain ⟨key, rest⟩ := pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (maskWord (store, unary key), rest) = some (report, tail)
        by simpa [readMask, UnaryField.split, r] using h))
    have hlen := congrArg List.length (readUnary_exact.mp r)
    simp only [maskWord, List.length_cons, List.length_nil, List.length_append] at hlen ⊢
    omega

theorem readIndex_written (positions : List Nat) (key : Nat) (tail : Word) :
    readIndex (writeList unary positions) (unary key ++ tail) =
      some (((positions.idxOf? key).map unary).getD [], tail) := by
  simp [readIndex, strip_indexWord, UnaryField.split_exact, OrdinalSearch.find_written]

theorem readMask_written (positions : List Nat) (key : Nat) (tail : Word) :
    readMask (writeList unary positions) (unary key ++ tail) =
      some ([(positions.idxOf? key).isSome], tail) := by
  simp [readMask, maskWord, UnaryField.split_exact, OrdinalSearch.find_written]

private def collectReports (readOne : Word → Word → Option (Word × Word)) (p : Word × Word) : Word :=
  ((TableScan.collect readOne (some p)).map Prod.snd).getD []

private theorem collectReports_time
    (readOne : Word → Word → Option (Word × Word))
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1))
    (ht : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2)) :
    polyTime separatePair id (collectReports readOne) := by
  have h := TableScan.collectTypedTime readOne 1 hbound
    (TableScan.stepStateTime readOne ht)
  have htag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have collect := polyTime_comp htag h
  have finish : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.runOptional RetainedPair.secondTime)
    · intro p; cases p <;> rfl
    · intro p; rfl
  exact polyTime_comp collect finish

private theorem collectReports_written (readOne : Word → Word → Option (Word × Word))
    (positions scope : List Nat) (report : Nat → Word)
    (readExact : ∀ key tail, readOne (writeList unary positions) (unary key ++ tail) =
      some (report key, tail)) :
    collectReports readOne (writeList unary positions, writeList unary scope) =
      recordStream (scope.map report) := by
  have fields : ∀ (xs : List Nat) (tail : Word),
      readList (readOne (writeList unary positions)) xs.length (xs.flatMap unary ++ tail) =
        some (xs.map report, tail) := by
    intro xs tail
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp [readList, List.append_assoc, readExact, ih]
  have h := fields scope []
  simp only [List.append_nil] at h
  have hscope : readUnary (writeList unary scope) = some (scope.length, scope.flatMap unary) :=
    readUnary_encode _ _
  simp [collectReports, TableScan.collect, hscope, h]

/-- Reindex all retained scope columns in occurrence order. The first
output is the counted projected scope. -/
def projectedScope (p : Word × Word) : Word :=
  flattenSelected (collectReports readIndex p)

theorem projectedScope_time : polyTime separatePair id projectedScope :=
  polyTime_comp (collectReports_time readIndex readIndex_bound readIndexTime) flattenSelected_time

private theorem filterReport_eq (indices : List (Option Nat)) :
    ((indices.map fun value => (value.map unary).getD []).filter fun word => !word.isEmpty) =
      (indices.filterMap id).map unary := by
  induction indices with
  | nil => rfl
  | cons val values ih =>
    cases val with
    | none => simpa [id] using ih
    | some j =>
      have hn : (unary j).isEmpty = false := by simp [unary]
      change (List.filter (fun w => !w.isEmpty)
        (unary j :: values.map (fun o => (o.map unary).getD []))) =
          unary j :: (values.filterMap id).map unary
      simp only [List.filter_cons, hn, Bool.not_false, ite_true, ih]

theorem projectedScope_written (positions scope : List Nat) :
    projectedScope (writeList unary positions, writeList unary scope) =
      writeList unary ((scope.filter positions.contains).map positions.idxOf) := by
  have idx : ∀ x : Nat, (positions.idxOf? x) =
      if positions.contains x then some (positions.idxOf x) else none := by
    intro x
    have defIdx : positions.idxOf x = (positions.idxOf? x).getD positions.length :=
      List.findIdx_eq_getD_findIdx?
    cases eq : positions.idxOf? x with
    | none =>
      have hx : x ∉ positions := List.idxOf?_eq_none_iff.mp eq
      simp [hx]
    | some j =>
      have hx : x ∈ positions := by
        by_contra no
        have noneEq := List.idxOf?_eq_none_iff.mpr no
        rw [eq] at noneEq
        contradiction
      simp [hx, defIdx, eq]
  have eqFilter : ((scope.map positions.idxOf?).filterMap id) =
      (scope.filter positions.contains).map positions.idxOf := by
    induction scope with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.filterMap_cons, id_eq, List.filter_cons, idx x]
      cases positions.contains x <;> simpa [id] using ih
  unfold projectedScope flattenSelected
  rw [collectReports_written readIndex positions scope _ (readIndex_written positions),
    CountedRecords.dropEmpty_recordStream]
  have strip (w : Word) : QueryDispatch.strip (true :: w) = w := by
    simp [QueryDispatch.strip, RetainedPair.nextArgument]
  rw [strip]
  have reports : (scope.map (fun x => ((positions.idxOf? x).map unary).getD [])) =
      ((scope.map positions.idxOf?).map fun o => (o.map unary).getD []) :=
    by simpa only [Function.comp_def] using
      (List.map_map (l := scope) (f := positions.idxOf?)
        (g := fun o : Option Nat => (o.map unary).getD [])).symm
  rw [reports, filterReport_eq, eqFilter, CountedRecords.flatten_writeCounted]
  simp only [List.cons_append, strip]
  simp [writeList, List.flatMap_def]
  
private def dropCount (input : Word) : Word :=
  ((UnaryField.split input).map Prod.snd).getD []

private theorem dropCountTime : polyTime id id dropCount := by
  have h : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.runOptional RetainedPair.secondTime)
    · intro p; cases p <;> rfl
    · intro p; rfl
  exact polyTime_comp UnaryField.splitTime h

/-- One bit for each original column, including the empty mask at a
nullary occurrence. -/
def projectedMask (p : Word × Word) : Word :=
  dropCount (flattenSelected (collectReports readMask p))

theorem projectedMask_time : polyTime separatePair id projectedMask := by
  have h := polyTime_comp (collectReports_time readMask readMask_bound readMaskTime)
    flattenSelected_time
  exact polyTime_comp h dropCountTime

theorem projectedMask_written (positions scope : List Nat) :
    projectedMask (writeList unary positions, writeList unary scope) =
      scope.map positions.contains := by
  let reports := scope.map fun key => [(positions.idxOf? key).isSome]
  have hfilter : reports.filter (fun w => !w.isEmpty) = reports := by
    rw [List.filter_eq_self]
    intro w h
    obtain ⟨key, _, rfl⟩ := List.mem_map.mp h
    rfl
  have hmask (key : Nat) : (positions.idxOf? key).isSome = positions.contains key := by
    cases h : positions.idxOf? key with
    | none =>
      have no := List.idxOf?_eq_none_iff.mp h
      simp [no]
    | some => simpa [h] using (List.isSome_idxOf? (l := positions) (a := key)).mp (by simp [h])
  have hflat : reports.flatten = scope.map positions.contains := by
    clear hfilter
    induction scope with
    | nil => rfl
    | cons a scope ih =>
      simpa [reports, hmask] using congrArg (List.cons (positions.contains a)) ih
  have hscan := collectReports_written readMask positions scope _ (readMask_written positions)
  unfold projectedMask flattenSelected
  rw [hscan, CountedRecords.dropEmpty_recordStream]
  have hstrip (w : Word) : QueryDispatch.strip (true :: w) = w := by
    simp [QueryDispatch.strip, RetainedPair.nextArgument]
  rw [hstrip, hfilter, CountedRecords.flatten_writeCounted]
  simp only [List.cons_append, hstrip, dropCount, UnaryField.split_exact, Option.map_some,
    Option.getD_some]
  exact hflat

section Occurrence

open FrameEncodingSpec (writeTable readTable)
open TimeModelSpec (pairWords)
open private readTable_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open Polynomial (C X)

variable {A : Type u} [Fintype A] [LinearOrder A]
variable (number : A ≃ Fin (Fintype.card A)) (k : Nat)

private def scopeAndMask (p : Word × Word) : Word :=
  separatePair (projectedScope p, projectedMask p)

private theorem scopeAndMaskTime : polyTime separatePair id scopeAndMask := by
  have h := RetainedPair.fanout (eb := (id : Word → Word)) (ec := id)
    projectedScope_time projectedMask_time
  exact RetainedPair.reencode (id : Word × Word → Word × Word)
    (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h

private def stageProject (p : Word × Word) : Option (Word × Word × Word) :=
  (TablePrefix.splitScope p.2).map fun (scope, rows) =>
    (projectedScope (p.1, scope), projectedMask (p.1, scope), rows)

private def stageEncoding (p : Word × Word × Word) : Word :=
  separatePair (separatePair (p.1, p.2.1), p.2.2)

private def taggedStage (p : Option (Word × Word × Word)) : Word := frameReply (p.map stageEncoding)

private theorem stageTime : polyTime separatePair taggedStage stageProject := by
  have ht := MappedPrefix.time TablePrefix.splitScope scopeAndMask
    TablePrefix.splitScopeTime scopeAndMaskTime
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ ht
  intro p
  unfold taggedStage stageProject MappedPrefix.readMapped
  simp only [id_eq]
  cases TablePrefix.splitScope p.2 with
  | none => rfl
  | some t => cases t; rfl

private def renderProject (p : Word × Word × Word) : Word :=
  p.1 ++ ComponentKernel.projectionRowsWord number k (pairWords p.2.1 p.2.2)

private theorem renderTime : polyTime stageEncoding id (renderProject number k) := by
  let view (p : Word × Word × Word) := ((p.1, p.2.1), p.2.2)
  have left : polyTime stageEncoding separatePair (fun p : Word × Word × Word => (p.1, p.2.1)) :=
    RetainedPair.reencode view (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.ScopeMask.pairFirst separatePair id)
  have pick : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    FrameEncoding.ScopeMask.pairFirst id id
  have hScope := polyTime_comp left pick
  have rest : polyTime stageEncoding separatePair (Prod.snd : Word × Word × Word → Word × Word) :=
    RetainedPair.reencode view (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapLeftEncoded RetainedPair.secondTime)
  have localTime : polyTime id id (ComponentKernel.projectionRowsWord number k) :=
    ⟨(ComponentKernel.projectionRowsRoutine number k).code,
      ⟨(ComponentKernel.projectionRowsRoutine number k).finiteAlphabet⟩⟩
  have payload := polyTime_comp (polyTime_comp rest TopicsUA.CSP.pairWords_polyTime) localTime
  have combined := RetainedPair.fanout (eb := (id : Word → Word)) (ec := id) hScope payload
  exact polyTime_comp combined RetainedPair.concatTime

/-- Project one encoded table, preserving even those whose projected
scope is empty. Only the scope mask and bounded row payload are passed
to the finite-alphabet row projector. -/
def projectOccurrence (p : Word × Word) : Word :=
  ((stageProject p).map (renderProject number k)).getD []

theorem projectOccurrence_time : polyTime separatePair id (projectOccurrence number k) := by
  have finish : polyTime taggedStage id
      (fun p : Option (Word × Word × Word) => (p.map (renderProject number k)).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word × Word) → Option (Word × Word × Word))
      ?_ ?_ (RetainedPair.runOptional (renderTime number k))
    · intro p; cases p <;> rfl
    · intro p; rfl
  exact polyTime_comp stageTime finish

theorem projectOccurrence_written (positions : List Nat) (T : TableRecord)
    (hscope : T.scope.length ≤ k)
    (hrows : (writeList (writeList unary) T.rows).length ≤
      ComponentKernel.projectionRowsBudget (Fintype.card A) k) :
    projectOccurrence number k (writeList unary positions, writeTable T) =
      writeTable (ComponentKernel.projectTableRecord number positions T) := by
  have hsplit : TablePrefix.splitScope (writeTable T) =
      some (writeList unary T.scope, writeList (writeList unary) T.rows) := by
    unfold TablePrefix.splitScope writeTable
    rw [readCounted_writeList (by intro _ _ _; exact readUnary_exact)]
    rfl
  unfold projectOccurrence stageProject
  simp only [hsplit, Option.map_some, Option.getD_some, renderProject,
    projectedScope_written, projectedMask_written]
  have hmask : (T.scope.map positions.contains).length ≤ k := by simpa using hscope
  rw [show pairWords (T.scope.map positions.contains) (writeList (writeList unary) T.rows) =
      ComponentKernel.projectionRowsInput (T.scope.map positions.contains) T.rows from rfl,
    ComponentKernel.projectionRowsWord_eq number k _ _ hmask hrows,
    ComponentKernel.projectMaskedRows_eq]
  rfl

/-- One complete original occurrence is consumed and its projected occurrence
is emitted as a marked report. The unread suffix stays in its own field. -/
def readProjectedTable (positions input : Word) : Option (Word × Word) :=
  (TablePrefix.split input).map fun (table, tail) => (projectOccurrence number k (positions, table), tail)

theorem readProjectedTable_time :
    polyTime separatePair optionalPair (fun p : Word × Word => readProjectedTable number k p.1 p.2) :=
  MappedPrefix.time TablePrefix.split _ TablePrefix.splitTime (projectOccurrence_time number k)

theorem readProjectedTable_written (positions : List Nat) (T : TableRecord) (tail : Word)
    (hscope : T.scope.length ≤ k)
    (hrows : (writeList (writeList unary) T.rows).length ≤
      ComponentKernel.projectionRowsBudget (Fintype.card A) k) :
    readProjectedTable number k (writeList unary positions) (writeTable T ++ tail) =
      some (writeTable (ComponentKernel.projectTableRecord number positions T), tail) := by
  unfold readProjectedTable TablePrefix.split
  have h : readTable (writeTable T ++ tail) = some (T, tail) := readTable_exact.mpr rfl
  simp only [h, Option.map_some, projectOccurrence_written number k positions T hscope hrows]

theorem readProjectedTable_bound :
    ∃ p : Polynomial Nat, ∀ store input report tail,
      readProjectedTable number k store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ p.eval (store.length + input.length + 1) := by
  have ht := readProjectedTable_time number k
  obtain ⟨bound, output⟩ := FrameWordScans.encodedOutputSize ht
  refine ⟨bound.comp (C 2 * X), ?_⟩
  intro store input report tail h
  have hs := output (store, input)
  change (optionalPair (readProjectedTable number k store input)).length ≤
    bound.eval (separatePair (store, input)).length at hs
  simp only [h, TimeModelSpec.optionalPair, List.length_cons, TopicsUA.CSP.separatePair_length] at hs
  have hb : 2 * store.length + 1 + input.length ≤
      (C 2 * X : Polynomial Nat).eval (store.length + input.length + 1) := by
    simp
    omega
  have hm := FrameWordScans.polynomial_eval_mono bound hb
  rw [Polynomial.eval_comp]
  have houtput : report.length ≤ bound.eval (2 * store.length + 1 + input.length) := by omega
  refine ⟨?_, houtput.trans hm⟩
  unfold readProjectedTable TablePrefix.split at h
  cases r : readTable input with
  | none => simp [r] at h
  | some p =>
    obtain ⟨table, suffix⟩ := p
    simp only [r, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    rw [readTable_exact.mp r, List.length_append]
    omega

end Occurrence

end ScopeProjection

end TopicsUA.CSP.ClassPinPreparationWords

namespace TopicsUA.CSP.ClassPinPreparationWords.NativePins

open ClassPinPreparationWordsSpec
open FiniteDecisionSpec
open FrameEncoding
open FrameEncodingSpec (recordOf frameWord writeList readCounted)
open TimeModelSpec (Word unary readUnary readList pairWords unpairWords separatePair optionalPair polyTime)
open FrameWordScans (polyTime_comp recordStream)
open PinStreams (identityTime firstTime consumeTag consumeTagTime)
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private domainReply_written readValues_exact BoundedPrefix.domainReply_bound
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

universe u

abbrev Reader := Word → Option (Word × Word)
abbrev Report := Word × Word → Word

def preserveSuffix (read : Reader) : Prop :=
  ∀ input field tail, read input = some (field, tail) → tail.length ≤ input.length

private theorem unarySuffix : preserveSuffix UnaryField.split := by
  intro input field tail h
  rw [UnaryField.split_sound h]
  simp

private theorem recordSuffix : preserveSuffix unpairWords := by
  intro input field tail h
  rw [(FrameWordScans.codec.2.2 _ _ _).mp h]
  simp [TopicsUA.CSP.pairWords_length]

def scan (read : Reader) (report : Report) (p : Word × Word) : Word :=
  PinStreams.flattenStream ((TableScan.collect (MappedPrefix.readMapped read report) (some p)).map
    Prod.snd |>.getD [])

theorem scanTime {read : Reader} {report : Report} (hread : polyTime id optionalPair read)
    (hbound : preserveSuffix read) (hreport : polyTime separatePair id report) :
    polyTime separatePair id (scan read report) := by
  have h := MappedPrefix.time read report hread hreport
  have hscan := PolynomialScan.collectTime _ (by
    intro store input report tail hp
    obtain ⟨⟨key, rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp hp
    cases he
    exact hbound _ _ _ hr) h
  have hStart : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) := by
    have hconst : polyTime (id : Word → Word) id (fun _ => [true]) := by
      apply ControlSummary.boundedLookup 0 _ [true] (fun _ _ => rfl)
      intro input
      simp
    have h := polyTime_comp (RetainedPair.fanout hconst identityTime) RetainedPair.concatTime
    exact RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) h
  have hEnd : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (eb := id) RetainedPair.secondTime)
  exact polyTime_comp (polyTime_comp (polyTime_comp hStart hscan) hEnd)
    (PinStreams.flattenStreamTime (PinStreams.dropCountTime_of_split UnaryField.splitTime))

private theorem mapped_readList {α : Type} (read : Reader) (report : Report) (write field : α → Word)
    (hread : ∀ a tail, read (write a ++ tail) = some (field a, tail))
    (store : Word) (xs : List α) (tail : Word) :
    readList (MappedPrefix.readMapped read report store) xs.length (xs.flatMap write ++ tail) =
      some (xs.map (fun x => report (store, field x)), tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [readList, MappedPrefix.readMapped, List.append_assoc, hread, ih]

theorem scan_exact {α : Type} (read : Reader) (report : Report) (write field : α → Word)
    (hread : ∀ a tail, read (write a ++ tail) = some (field a, tail))
    (store : Word) (xs : List α) :
    scan read report (store, writeList write xs) =
      xs.flatMap (fun x => report (store, field x)) := by
  have hlist := mapped_readList read report write field hread store xs []
  simp only [List.append_nil] at hlist
  simp only [scan, TableScan.collect, writeList, readUnary_encode, Option.bind_eq_bind, Option.bind_some, hlist,
    Option.map_some, Option.getD_some, PinStreams.flattenStream_exact]
  rfl

private def countedScan (report : Report) := scan unpairWords report

private theorem countedScanTime {report : Report} (ht : polyTime separatePair id report) :
    polyTime separatePair id (countedScan report) :=
  scanTime TopicsUA.CSP.unpairWords_polyTime recordSuffix ht

private theorem countedScan_exact (report : Report) (store : Word) (records : List Word) :
    countedScan report (store, FrameWordScansSpec.writeCounted records) =
      records.flatMap (fun x => report (store, x)) :=
  scan_exact unpairWords report (fun w => pairWords w []) id (by
    intro w tail
    apply (FrameWordScans.codec.2.2 _ _ _).mpr
    simp [TimeModelSpec.pairWords, List.append_assoc]) store records
 
private def ordinalScan (report : Report) := scan UnaryField.split report

private theorem ordinalScanTime {report : Report} (ht : polyTime separatePair id report) :
    polyTime separatePair id (ordinalScan report) :=
  scanTime UnaryField.splitTime unarySuffix ht

private theorem ordinalScan_exact (report : Report) (store : Word) (xs : List Nat) :
    ordinalScan report (store, writeList unary xs) = xs.flatMap (fun x => report (store, unary x)) :=
  scan_exact UnaryField.split report unary unary UnaryField.split_exact store xs

private def encodeCtx (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

private def withContext {α : Type} (ctx keep : α → Word) (f : Word × Word × Word → Word)
    (p : α) : Word :=
  ((unpairWords (ctx p)).map fun q => f (keep p, q.1, q.2)).getD []

private theorem withContextTime {α : Type} {e : α → Word} {ctx keep : α → Word}
    {f : Word × Word × Word → Word} (hctx : polyTime e id ctx) (hkeep : polyTime e id keep)
    (hf : polyTime encodeCtx id f) : polyTime e id (withContext ctx keep f) := by
  let opts (v : Option (Word × Word × Word)) := FrameWordScansSpec.reply (v.map encodeCtx)
  let pview := fun x : α => (keep x, unpairWords (ctx x))
  have ht := RetainedPair.fanout hkeep (polyTime_comp hctx TopicsUA.CSP.unpairWords_polyTime)
  have hpromote :
      polyTime e (fun p : Word × Option (Word × Word) =>
        separatePair (p.1, FrameEncodingSpec.frameReply (p.2.map separatePair))) pview :=
    RetainedPair.reencode id (fun _ => rfl) (fun p => by
      change separatePair (keep p, FrameEncodingSpec.frameReply (Option.map separatePair (unpairWords (ctx p)))) =
        separatePair (keep p, optionalPair (unpairWords (ctx p)))
      cases unpairWords (ctx p) <;> rfl) ht
  have hdecode : polyTime e opts (fun p =>
      (unpairWords (ctx p)).map fun (x, y) => (keep p, x, y)) := by
    apply RetainedPair.reencode id (fun _ => rfl) ?_
      (polyTime_comp hpromote (RetainedPair.promoteEncodedTime separatePair))
    intro p
    change opts ((unpairWords (ctx p)).map fun (x, y) => (keep p, x, y)) =
      optionalPair ((unpairWords (ctx p)).map fun q => (keep p, separatePair q))
    cases unpairWords (ctx p) <;> rfl
  unfold withContext
  simpa only [Function.comp_def, Option.map_map, id_eq] using
    polyTime_comp hdecode (PinStreams.consumeTag_optional hf)

private theorem withContext_exact {α : Type} (ctx keep : α → Word)
    (f : Word × Word × Word → Word) (p : α) (x y : Word)
    (he : ctx p = pairWords x y) : withContext ctx keep f p = f (keep p, x, y) := by
  simp [withContext, he, (FrameWordScans.codec.2.2 _ _ _).mpr
    (rfl : pairWords x y = pairWords x y)]

private theorem concatTime {α : Type} {e : α → Word} {f g : α → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) : polyTime e id (fun p => f p ++ g p) :=
  polyTime_comp (RetainedPair.fanout hf hg) RetainedPair.concatTime

private theorem pairTime {α : Type} {e : α → Word} {f g : α → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) : polyTime e id (fun p => pairWords (f p) (g p)) :=
  polyTime_comp (RetainedPair.fanout hf hg) TopicsUA.CSP.pairWords_polyTime

private theorem scanApplyTime {α : Type} {e : α → Word} {ctx seq : α → Word} {f : Report}
    (hctx : polyTime e id ctx) (hseq : polyTime e id seq) (hf : polyTime separatePair id f) :
    polyTime e id (fun p => f (ctx p, seq p)) :=
  polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) hctx hseq) hf

private theorem ctxFirstTime : polyTime encodeCtx id (fun p : Word × Word × Word => p.1) :=
  ScopeMask.pairFirst id separatePair

private theorem ctxMiddleTime : polyTime encodeCtx id (fun p : Word × Word × Word => p.2.1) :=
  polyTime_comp (ScopeMask.pairSecond id separatePair) firstTime

private theorem ctxLastTime : polyTime encodeCtx id (fun p : Word × Word × Word => p.2.2) :=
  polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime

private def valueReport (p : Word × Word) : Word := pairWords (p.1 ++ p.2) []

private theorem valueReportTime : polyTime separatePair id valueReport :=
  polyTime_comp RetainedPair.concatTime RetainedPair.frameReportTime

private def values (ordinal store : Word) : Word :=
  consumeTag id (IndexedDomains.lookup (ordinal, store))

private theorem valuesTime {α : Type} {e : α → Word} {i store : α → Word}
    (hi : polyTime e id i) (hs : polyTime e id store) :
    polyTime e id (fun p => values (i p) (store p)) :=
  polyTime_comp (scanApplyTime hi hs IndexedDomains.lookupTime) (consumeTagTime identityTime)

private def destinationBody (p : Word × Word × Word) : Word :=
  ordinalScan valueReport (p.2.1 ++ p.1, values p.1 p.2.2)

private def destinationReport := withContext Prod.fst Prod.snd destinationBody

private theorem destinationReportTime : polyTime separatePair id destinationReport :=
  withContextTime firstTime RetainedPair.secondTime
    (scanApplyTime (concatTime ctxMiddleTime ctxFirstTime) (valuesTime ctxFirstTime ctxLastTime)
      (ordinalScanTime valueReportTime))

private def seedBody₂ (p : Word × Word × Word) : Word :=
  ordinalScan destinationReport (pairWords p.1 p.2.1, p.2.2)

private def seedBody (p : Word × Word × Word) : Word :=
  withContext (fun q => q.2.1) (fun q => q.2.2 ++ q.1) seedBody₂ p

private def seedReport := withContext Prod.fst Prod.snd seedBody

private theorem seedReportTime : polyTime separatePair id seedReport :=
  withContextTime firstTime RetainedPair.secondTime
    (withContextTime ctxMiddleTime (concatTime ctxLastTime ctxFirstTime)
      (scanApplyTime (pairTime ctxFirstTime ctxMiddleTime) ctxLastTime
        (ordinalScanTime destinationReportTime)))

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

private def seedRecords (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Word :=
  boundedWordMap (BoundedPrefix.domainWidth (Fintype.card A)) (fun u =>
    match readCounted readUnary u with
    | some (dom, []) =>
      FrameWordScansSpec.writeCounted ((seedLookup number w (tokenDomain number dom)).map writeSlots)
    | _ => []) input

private theorem seedRecordsTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (seedRecords number w) := by
  let r := boundedWordMapRoutine (BoundedPrefix.domainWidth (Fintype.card A)) (fun u =>
    match readCounted readUnary u with
    | some (dom, []) =>
      FrameWordScansSpec.writeCounted ((seedLookup number w (tokenDomain number dom)).map writeSlots)
    | _ => [])
  exact ⟨r.code, ⟨r.finiteAlphabet⟩⟩

private def sourceBody (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (p : Word × Word × Word) : Word :=
  countedScan seedReport
    (pairWords (pairWords p.2.1 p.2.2) p.1,
      seedRecords number w (values p.1 p.2.1))

private def sourceReport (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) : Report :=
  withContext Prod.fst Prod.snd (sourceBody number w)

private theorem sourceReportTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime separatePair id (sourceReport number w) :=
  withContextTime firstTime RetainedPair.secondTime
    (scanApplyTime (pairTime (pairTime ctxMiddleTime ctxLastTime) ctxFirstTime)
      (polyTime_comp (valuesTime ctxFirstTime ctxMiddleTime) (seedRecordsTime number w))
      (countedScanTime seedReportTime))


private def ordinalWord (input : Word) : Word :=
  ((readUnary input).map (fun p => writeList unary (List.range p.1))).getD []

private theorem ordinalWordTime : polyTime id id ordinalWord := by
  let source (p : Nat × Word) := separatePair (unary p.1, p.2)
  let encode (p : Option (Nat × Word)) := FrameWordScansSpec.reply (p.map source)
  have hsplit : polyTime id encode readUnary := by
    apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ UnaryField.splitTime
    intro input
    change encode (readUnary input) = optionalPair (UnaryField.split input)
    cases h : readUnary input <;> simp [UnaryField.split, h, encode, source, FrameWordScansSpec.reply, TimeModelSpec.optionalPair]
  have hfirst : polyTime source unary (Prod.fst : Nat × Word → Nat) :=
    ScopeMask.pairFirst unary id
  have h := polyTime_comp hsplit (PinStreams.consumeTag_optional (polyTime_comp hfirst OrdinalRange.time))
  unfold ordinalWord
  simpa only [Function.comp_def] using h

private def storedPins (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (store : Word) : Word :=
  let range := ordinalWord store
  let framed := ordinalScan (sourceReport number w) (pairWords store range, range)
  PinStreams.flattenCountedStream framed

private theorem storedPinsTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (storedPins number w) :=
  polyTime_comp (scanApplyTime (pairTime identityTime ordinalWordTime) ordinalWordTime
    (ordinalScanTime (sourceReportTime number w))) PinStreams.flattenCountedStreamTime

/-- Compute the ordered pins from the frame's canonical counted domain prefix.
The tables only affect the later propagation, so the scanner keeps the frame
suffix opaque here. Failed domain decoding yields the empty word. -/
noncomputable def call (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (input : Word) : Word :=
  ((DomainHeader.paired (DomainHeader.closedTest number w) input).map
    (fun p => storedPins number w (DomainHeader.dropCounts p.1))).getD []

theorem time (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (call number w) := by
  have h := PinStreams.consumeTag_optional
    (polyTime_comp firstTime (polyTime_comp DomainHeader.dropCountsTime (storedPinsTime number w)))
  have h' : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map (fun p => storedPins number w (DomainHeader.dropCounts p.1))).getD []) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun _ => rfl) h
  exact polyTime_comp (DomainHeader.closedPairTime number w) h'

private def domainStore (ds : List (List Nat)) : Word :=
  FrameWordScansSpec.writeCounted (ds.map (writeList unary))

private def ordinals (ds : List (List Nat)) : Word :=
  writeList unary (List.range ds.length)

private theorem range_exact (ds : List (List Nat)) :
    ordinalWord (domainStore ds) = ordinals ds := by
  simp [ordinalWord, domainStore, ordinals, FrameWordScansSpec.writeCounted, readUnary_encode]

private theorem values_exact (ds : List (List Nat)) (i : Nat) (hi : i < ds.length) :
    values (unary i) (domainStore ds) = writeList unary ds[i] := by
  have hlookup := IndexedDomains.lookup_exact i (ds.map (writeList unary))
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some] at hlookup
  simp [values, domainStore, hlookup, FrameWordScansSpec.reply]

private theorem zipIdx_range (ds : List (List Nat)) :
    ds.zipIdx = (List.range ds.length).map fun i => (ds[i]?.getD [], i) := by
  apply List.ext_getElem
  · simp
  · intro i hl hr
    have hi : i < ds.length := by simpa using hl
    simp [List.getElem_zipIdx, List.getElem?_eq_getElem hi]

private theorem frame_flatMap {α : Type} (xs : List α) (f : α → List Word) :
    recordStream (xs.flatMap f) = xs.flatMap (recordStream ∘ f) := by
  simp only [recordStream, List.flatMap_assoc, Function.comp_def]

private def pinsAtSeed {d : Nat} (ds : List (List Nat)) (src : Nat) (seed : LabelSlots d) :
    List (PinIndex d) :=
  ds.zipIdx.flatMap fun (values, dst) => values.map fun a => ⟨(src, seed), dst, a⟩

private theorem destinationReport_exact {d : Nat} (ds : List (List Nat)) (src : Nat) (seed : LabelSlots d)
    (dst : Nat) (h : dst < ds.length) :
    destinationReport (pairWords (unary src ++ writeSlots seed) (domainStore ds), unary dst) =
      recordStream (ds[dst].map fun a => writePin ⟨(src, seed), dst, a⟩) := by
  unfold destinationReport
  rw [withContext_exact (α := Word × Word) Prod.fst _ _ _ _ _ rfl]
  simp only [destinationBody, values_exact ds dst h, ordinalScan_exact, valueReport, recordStream,
    List.flatMap_map, writePin, List.append_assoc]

private theorem seedReport_exact {d : Nat} (ds : List (List Nat)) (src : Nat) (seed : LabelSlots d) :
    seedReport (pairWords (pairWords (domainStore ds) (ordinals ds)) (unary src), writeSlots seed) =
      recordStream ((pinsAtSeed ds src seed).map writePin) := by
  unfold seedReport
  rw [withContext_exact (α := Word × Word) Prod.fst _ _ _ _ _ rfl]
  unfold seedBody
  rw [withContext_exact (α := Word × Word × Word) (fun p => p.2.1) _ _ _ _ _ rfl]
  simp only [seedBody₂, ordinals, ordinalScan_exact, pinsAtSeed, zipIdx_range ds, List.flatMap_map,
    Function.comp_def, List.map_flatMap, frame_flatMap]
  apply List.flatMap_congr
  intro dst hdst
  have h : dst < ds.length := List.mem_range.mp hdst
  rw [List.getElem?_eq_getElem h]
  simpa only [Option.getD_some, List.map_map, Function.comp_def] using
    destinationReport_exact ds src seed dst h

private def pinsAtSource (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (ds : List (List Nat)) (src : Nat) (dom : List Nat) : List (PinIndex (Fintype.card A)) :=
  (seedLookup number w (tokenDomain number dom)).flatMap (pinsAtSeed ds src)

private theorem seedRecords_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (dom : List Nat) (hc : FrameLocalTablesSpec.domainReply number w (writeList unary dom) = [true, true]) :
    seedRecords number w (writeList unary dom) =
      FrameWordScansSpec.writeCounted ((seedLookup number w (tokenDomain number dom)).map writeSlots) := by
  have hlen := BoundedPrefix.domainReply_bound number w hc
  have h := readCounted_writeList (read := readUnary) (write := unary)
    (fun {_ _ _} => readUnary_exact) dom []
  simp only [List.append_nil] at h
  simp [seedRecords, boundedWordMap, hlen, h]

private theorem sourceReport_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (ds : List (List Nat)) (i : Nat) (hi : i < ds.length)
    (hc : FrameLocalTablesSpec.domainReply number w (writeList unary ds[i]) = [true, true]) :
    sourceReport number w (pairWords (domainStore ds) (ordinals ds), unary i) =
      recordStream ((pinsAtSource number w ds i ds[i]).map writePin) := by
  unfold sourceReport
  rw [withContext_exact (α := Word × Word) Prod.fst _ _ _ _ _ rfl]
  simp only [sourceBody, values_exact ds i hi, seedRecords_exact number w _ hc, countedScan_exact,
    List.flatMap_map, Function.comp_def, pinsAtSource, List.map_flatMap, frame_flatMap]
  apply List.flatMap_congr
  intro seed _
  exact seedReport_exact ds i seed

private theorem storedPins_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (ds : List (List Nat)) (hc : ∀ dom ∈ ds,
      FrameLocalTablesSpec.domainReply number w (writeList unary dom) = [true, true]) :
    storedPins number w (domainStore ds) =
      writeList writePin (recordPins number w ⟨ds, []⟩) := by
  have hs :
      ordinalScan (sourceReport number w) (pairWords (domainStore ds) (ordinals ds), ordinals ds) =
        recordStream ((recordPins number w ⟨ds, []⟩).map writePin) := by
    rw [ordinals, ordinalScan_exact]
    change (List.range ds.length).flatMap _ =
      recordStream ((ds.zipIdx.flatMap (fun (dom, src) => pinsAtSource number w ds src dom)).map writePin)
    rw [zipIdx_range ds]
    simp only [List.flatMap_map, Function.comp_def, List.map_flatMap, frame_flatMap]
    apply List.flatMap_congr
    intro src hsrc
    have hi : src < ds.length := List.mem_range.mp hsrc
    simp only [List.getElem?_eq_getElem hi, Option.getD_some]
    exact sourceReport_exact number w ds src hi (hc _ (List.getElem_mem hi))
  simp [storedPins, range_exact, hs, writeList, List.flatMap_def]

theorem exact_frame {w : (Fin m → A) → A} (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    call number w (FrameEncodingSpec.frameWord number S) = writeList writePin (pinIndices number S) := by
  let R := recordOf number S
  have hClosed (dom : List Nat) (hmem : dom ∈ R.domains) :
      FrameLocalTablesSpec.domainReply number w (writeList unary dom) = [true, true] := by
    obtain ⟨x, _, hdom⟩ := List.mem_map.mp hmem
    exact hdom ▸ domainReply_written number S x
  have hRead : readCounted (readCounted readUnary) (FrameEncodingSpec.frameWord number S) =
      some (R.domains, writeList FrameEncodingSpec.writeTable R.tables) :=
    readCounted_writeList (by
      intro input ds tail
      exact readValues_exact ds input tail) _ _
  have hFilter : R.domains.all
      (fun dom => DomainHeader.closedTest number w (writeList unary dom)) = true := by
    rw [List.all_eq_true]
    intro dom hdom
    simp [DomainHeader.closedTest, hClosed dom hdom]
  simp only [call, DomainHeader.paired, DomainHeader.read_eq, hRead, Option.filter,
    hFilter, ite_true, Option.map_some, Option.getD_some, DomainHeader.dropCounts_encode]
  change storedPins number w (domainStore R.domains) = _
  rw [storedPins_exact number w R.domains hClosed, ← recordPins_eq S number]
  rfl

end TopicsUA.CSP.ClassPinPreparationWords.NativePins

namespace TopicsUA.CSP.ClassPinPreparationWords.InitialLabels

open FrameEncoding
open ClassPinPreparationWordsSpec (LabelSlots writeLabel)
open TimeModelSpec (Word unary polyTime separatePair pairWords readUnary)
open FrameEncodingSpec (writeList)
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (compareIdentifiers orderCode reply writeCounted)
open PinStreams (firstTime consumeTag identityTime consumeTagTime)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

/-- A finite decoding of the native unary comparison response. -/
private def equalOutput (input : Word) : Word :=
  boundedWordMap 3 (fun order => [order == true :: orderCode .eq]) (compareIdentifiers input)

private theorem equalOutputTime : polyTime id id equalOutput := by
  let r := boundedWordMapRoutine 3 (fun order => [order == true :: orderCode .eq])
  exact polyTime_comp (RetainedPair.forget FrameWordScans.compareIdentifiersTime) ⟨r.code, ⟨r.finiteAlphabet⟩⟩

private theorem equalOutput_exact (x y : Nat) : equalOutput (unary x ++ unary y) = [decide (x = y)] := by
  have hx : readUnary (unary x ++ unary y) = some (x, unary y) := readUnary_exact.mpr rfl
  have hy : readUnary (unary y) = some (y, []) := readUnary_exact.mpr (List.append_nil _).symm
  have h : compareIdentifiers (unary x ++ unary y) = true :: orderCode (compare x y) := by
    simp [compareIdentifiers, hx, hy, reply]
  rw [equalOutput, h]
  unfold boundedWordMap
  cases r : compare x y
  · have he : x ≠ y := by intro e; subst y; simp at r
    simp [orderCode, he]
  · simp [orderCode, (compare_eq_iff_eq.mp r)]
  · have he : x ≠ y := by intro e; subst y; simp at r
    simp [orderCode, he]

/-- Use the seed label only at its selected ordinal and otherwise emit the
absent-label field. Every field carries an opaque record delimiter. -/
private def choose (p : Word × Word × Word) : Word :=
  pairWords (RetainedPair.selectPayload (p.2.2, equalOutput (p.2.1 ++ p.1))) []

private theorem chooseTime : polyTime NativePins.encodeCtx id choose := by
  have hcmp := polyTime_comp (NativePins.concatTime NativePins.ctxMiddleTime NativePins.ctxFirstTime)
    equalOutputTime
  exact polyTime_comp (NativePins.scanApplyTime NativePins.ctxLastTime hcmp RetainedPair.selectPayloadTime)
    RetainedPair.frameReportTime

private def report := NativePins.withContext Prod.fst Prod.snd choose

private theorem reportTime : polyTime separatePair id report :=
  NativePins.withContextTime firstTime RetainedPair.secondTime chooseTime

private theorem report_exact {d : Nat} (src i : Nat) (seed : LabelSlots d) :
    report (pairWords (unary src) (writeLabel (some seed)), unary i) =
      pairWords (writeLabel (if src = i then some seed else none)) [] := by
  unfold report
  rw [NativePins.withContext_exact (α := Word × Word) Prod.fst _ _ _ _ _ rfl]
  by_cases he : src = i <;> simp [choose, equalOutput_exact, he, RetainedPair.selectPayload, writeLabel]

/-- The input carries unary source ordinal, source-label field, and unary
variable count. The result is the dense, ordinal-addressable label dictionary. -/
def dictionary (p : Word × Word × Word) : Word :=
  consumeTag id (FrameWordScansSpec.emit
    (NativePins.ordinalScan report (pairWords p.1 p.2.1, NativePins.ordinalWord p.2.2)))

theorem dictionaryTime : polyTime NativePins.encodeCtx id dictionary := by
  have h := NativePins.scanApplyTime (NativePins.pairTime NativePins.ctxFirstTime NativePins.ctxMiddleTime)
    (polyTime_comp NativePins.ctxLastTime NativePins.ordinalWordTime)
    (NativePins.ordinalScanTime reportTime)
  have time := polyTime_comp (polyTime_comp h (RetainedPair.forget FrameWordScans.emitTime))
    (consumeTagTime identityTime)
  exact RetainedPair.reencode (id : Word × Word × Word → Word × Word × Word)
    (fun _ => rfl) (fun _ => rfl) time

theorem dictionary_exact {d : Nat} (src n : Nat) (seed : LabelSlots d) :
    dictionary (unary src, writeLabel (some seed), unary n) =
      writeCounted ((List.range n).map (fun x => writeLabel (if src = x then some seed else none))) := by
  have hcount : readUnary (unary n) = some (n, []) := readUnary_exact.mpr (List.append_nil _).symm
  unfold dictionary
  simp only [NativePins.ordinalWord, hcount, Option.map_some, Option.getD_some, NativePins.ordinalScan_exact,
    report_exact]
  rw [show (List.range n).flatMap (fun x => pairWords (writeLabel (if src = x then some seed else none)) []) =
      recordStream ((List.range n).map (fun x => writeLabel (if src = x then some seed else none))) by
        simp [recordStream, List.flatMap_map]]
  simp [PinStreams.emit_stream]

end TopicsUA.CSP.ClassPinPreparationWords.InitialLabels

namespace TopicsUA.CSP.ClassPinPreparationWords.RepinHeader

open private tagged mapTime taggedPair triple taggedState from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinScopeReachWords

open FrameEncoding
open TimeModelSpec (Word polyTime optionalPair separatePair pairWords unpairWords)

private def encodePair {α β : Type} (ea : α → Word) (eb : β → Word) (p : α × β) : Word :=
  separatePair (ea p.1, eb p.2)

private theorem swapEncodedTime {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (encodePair ea eb) (encodePair eb ea) (fun p => (p.2, p.1)) :=
  RetainedPair.reencode (fun p : α × β => (ea p.1, eb p.2)) (fun _ => rfl) (fun _ => rfl)
    RetainedPair.swapTime

private theorem promoteRightTime {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (encodePair ea (tagged eb)) (tagged (encodePair ea eb))
      (fun p => p.2.map fun b => (p.1, b)) := by
  apply RetainedPair.reencode (fun p : α × Option β => (ea p.1, p.2)) (fun _ => rfl) ?_
    (RetainedPair.promoteEncodedTime eb)
  intro p
  cases p.2 <;> rfl

private theorem promoteLeftTime {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (encodePair (tagged ea) eb) (tagged (encodePair ea eb))
      (fun p => p.1.map fun a => (a, p.2)) := by
  have h₁ := swapEncodedTime (tagged ea) eb
  have h₂ := promoteRightTime eb ea
  have h₃ := mapTime (swapEncodedTime eb ea)
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp h₁ h₂) h₃
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro ⟨a, b⟩
  cases a <;> rfl

private def both {α β : Type} (p : Option α × Option β) : Option (α × β) := do
  let a ← p.1
  let b ← p.2
  pure (a, b)

private theorem bothTime {α β : Type} (ea : α → Word) (eb : β → Word) :
    polyTime (encodePair (tagged ea) (tagged eb)) (tagged (encodePair ea eb)) both := by
  have h := bindTime (promoteRightTime (tagged ea) eb) (promoteLeftTime ea eb)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  rintro ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem mapPairEncodedTime {α β γ δ : Type} {ea : α → Word} {eb : β → Word}
    {ec : γ → Word} {ed : δ → Word} {f : α → γ} {g : β → δ}
    (hf : polyTime ea ec f) (hg : polyTime eb ed g) :
    polyTime (encodePair ea eb) (encodePair ec ed) (fun p => (f p.1, g p.2)) := by
  have hleft := FrameWordScans.polyTime_comp (ScopeMask.pairFirst ea eb) hf
  have hright := FrameWordScans.polyTime_comp (ScopeMask.pairSecond ea eb) hg
  have h := RetainedPair.fanout (eb := ec) (ec := ed) hleft hright
  exact RetainedPair.reencode id (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h

private def readBoth (left right : Word → Option (Word × Word)) (p : Word × Word) :
    Option ((Word × Word) × (Word × Word)) :=
  both (left p.1, right p.2)

private theorem readBothTime {left right : Word → Option (Word × Word)}
    (hl : polyTime id optionalPair left) (hr : polyTime id optionalPair right) :
    polyTime separatePair (tagged (encodePair separatePair separatePair)) (readBoth left right) := by
  rw [← taggedPair] at hl hr
  exact FrameWordScans.polyTime_comp (mapPairEncodedTime hl hr)
    (bothTime separatePair separatePair)

private def withContext (left right : Word → Option (Word × Word))
    (p : Word × Word × Word) : Option (Word × (Word × Word) × (Word × Word)) :=
  (readBoth left right p.2).map fun q => (p.1, q)

private theorem withContextTime {left right : Word → Option (Word × Word)}
    (hl : polyTime id optionalPair left) (hr : polyTime id optionalPair right) :
    polyTime triple (tagged (encodePair id (encodePair separatePair separatePair)))
      (withContext left right) := by
  let branch (p : Word × Word × Word) := (p.1, readBoth left right p.2)
  have hright := (readBothTime hl hr)
  have h := RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) hright
  have hbranch : polyTime triple (encodePair id (tagged (encodePair separatePair separatePair))) branch :=
    RetainedPair.reencode id (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h
  exact FrameWordScans.polyTime_comp hbranch
    (promoteRightTime id (encodePair separatePair separatePair))

private def zipRender (report : Word → Word → Word → Word)
    (p : Word × (Word × Word) × (Word × Word)) : Word × Word :=
  (report p.1 p.2.1.1 p.2.2.1, pairWords p.2.1.2 p.2.2.2)

private theorem zipRenderTime {report : Word → Word → Word → Word}
    (hreport : polyTime triple id (fun p => report p.1 p.2.1 p.2.2)) :
    polyTime (encodePair id (encodePair separatePair separatePair)) separatePair
      (zipRender report) := by
  let fields := encodePair separatePair separatePair
  let enc := encodePair (id : Word → Word) fields
  have hfield := ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)
  have htail := ScopeMask.pairSecond (id : Word → Word) (id : Word → Word)
  have hfront : polyTime fields separatePair (fun p => (p.1.1, p.2.1)) :=
    mapPairEncodedTime hfield hfield
  have hrear : polyTime fields separatePair (fun p => (p.1.2, p.2.2)) :=
    mapPairEncodedTime htail htail
  have hshape : polyTime enc triple (fun p => (p.1, p.2.1.1, p.2.2.1)) :=
    mapPairEncodedTime (RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl)
      (FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)) hfront
  have hvalue : polyTime enc id (fun p => report p.1 p.2.1.1 p.2.2.1) :=
    FrameWordScans.polyTime_comp hshape hreport
  have hpick : polyTime enc fields Prod.snd :=
    ScopeMask.pairSecond (id : Word → Word) fields
  have hbuild : polyTime enc id (fun p => pairWords p.2.1.2 p.2.2.2) :=
    FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hpick hrear) TopicsUA.CSP.pairWords_polyTime
  exact RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hvalue hbuild

/-- Read one field from each residual stream, pass them to the report kernel,
and thread the two unused suffixes to the next zip iteration. -/
def zipRead (left right : Word → Option (Word × Word)) (report : Word → Word → Word → Word)
    (store input : Word) : Option (Word × Word) := do
  let (l, r) ← unpairWords input
  let (leftField, leftTail) ← left l
  let (rightField, rightTail) ← right r
  pure (report store leftField rightField, pairWords leftTail rightTail)

theorem zipReadTime {left right : Word → Option (Word × Word)}
    {report : Word → Word → Word → Word}
    (hl : polyTime id optionalPair left) (hr : polyTime id optionalPair right)
    (hreport : polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))
      id (fun p => report p.1 p.2.1 p.2.2)) :
    polyTime separatePair optionalPair (fun p => zipRead left right report p.1 p.2) := by
  have hunpair := readTailTime TopicsUA.CSP.unpairWords_polyTime
  rw [← taggedState] at hunpair
  have h := bindTime hunpair (withContextTime hl hr)
  have hfinal := FrameWordScans.polyTime_comp h (mapTime (zipRenderTime hreport))
  rw [taggedPair] at hfinal
  apply RetainedPair.reencode id (fun _ => rfl) ?_ hfinal
  intro p
  cases hu : unpairWords p.2 with
  | none => simp [zipRead, hu, readTail]
  | some q =>
    obtain ⟨l, r⟩ := q
    cases hlr : left l with
    | none => simp [zipRead, hu, readTail, withContext, readBoth, both, hlr]
    | some v =>
      obtain ⟨lv, ls⟩ := v
      cases hrr : right r with
      | none => simp [zipRead, hu, readTail, withContext, readBoth, both, hlr, hrr]
      | some w =>
        obtain ⟨rv, rs⟩ := w
        simp [zipRead, hu, readTail, withContext, readBoth, both, hlr, hrr, zipRender]

end TopicsUA.CSP.ClassPinPreparationWords.RepinHeader

namespace TopicsUA.CSP.ClassPinPreparationWords.RepinHeader

open private tagged mapTime taggedPair triple taggedState from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinScopeReachWords

open FrameEncoding
open TimeModelSpec (Word polyTime optionalPair separatePair pairWords unpairWords readUnary readList unary)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def zipHeader (p : Word × Word × Word) : Option (Word × Word) :=
  (UnaryField.split p.2.1).map fun (count, leftTail) => (p.1, count ++ pairWords leftTail p.2.2)

private theorem zipHeaderTime : polyTime triple optionalPair zipHeader := by
  let storeRight : Word × Word → Word := separatePair
  let all := encodePair storeRight separatePair
  have hdict : polyTime triple storeRight (fun p => (p.1, p.2.2)) :=
    mapPairEncodedTime (RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl)
      (FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime))
      RetainedPair.secondTime
  have hpick : polyTime triple separatePair (fun p => p.2) :=
    ScopeMask.pairSecond (id : Word → Word) separatePair
  have hleft := FrameWordScans.polyTime_comp hpick
    (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hs := UnaryField.splitTime
  rw [← taggedPair] at hs
  have hsplit := FrameWordScans.polyTime_comp hleft hs
  let dispatch (p : Word × Word × Word) := ((p.1, p.2.2), UnaryField.split p.2.1)
  have hdispatch : polyTime triple (encodePair storeRight (tagged separatePair)) dispatch :=
    RetainedPair.reencode id (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (eb := storeRight) (ec := tagged separatePair) hdict hsplit)
  have hprom := FrameWordScans.polyTime_comp hdispatch (promoteRightTime storeRight separatePair)
  have hkeep : polyTime all id (fun p => p.1.1) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairFirst storeRight separatePair)
      (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hright : polyTime all id (fun p => p.1.2) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairFirst storeRight separatePair) RetainedPair.secondTime
  have hcount : polyTime all id (fun p => p.2.1) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairSecond storeRight separatePair)
      (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hleftTail : polyTime all id (fun p => p.2.2) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairSecond storeRight separatePair) RetainedPair.secondTime
  have hpaired := FrameWordScans.polyTime_comp (RetainedPair.fanout (eb := (id : Word → Word))
    (ec := (id : Word → Word)) hleftTail hright) TopicsUA.CSP.pairWords_polyTime
  have hbody := FrameWordScans.polyTime_comp (RetainedPair.fanout (eb := (id : Word → Word))
    (ec := (id : Word → Word)) hcount hpaired) RetainedPair.concatTime
  have hrender := (RetainedPair.fanout (eb := (id : Word → Word))
    (ec := (id : Word → Word)) hkeep hbody)
  have h := FrameWordScans.polyTime_comp hprom (mapTime hrender)
  rw [taggedPair] at h
  apply RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro p
  cases hs : UnaryField.split p.2.1 with
  | none => simp [zipHeader, dispatch, hs]
  | some q => cases q; simp [zipHeader, dispatch, hs]

/-- Use the first stream's unary count to map paired fields.
The outcome retains any trailing fields on both streams. -/
def zipScan (left right : Word → Option (Word × Word)) (report : Word → Word → Word → Word)
    (p : Word × Word × Word) : TableScan.ScanState :=
  SavedLabelScan.scanPrefix (zipRead left right report) (zipHeader p)

theorem zipScanTime {left right : Word → Option (Word × Word)}
    {report : Word → Word → Word → Word} (c : Nat)
    (hl : polyTime id optionalPair left) (hr : polyTime id optionalPair right)
    (hleft : ∀ input field tail, left input = some (field, tail) →
      tail.length ≤ input.length ∧ field.length ≤ input.length)
    (hright : ∀ input field tail, right input = some (field, tail) →
      tail.length ≤ input.length ∧ field.length ≤ input.length)
    (hreport : polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))
      id (fun p => report p.1 p.2.1 p.2.2))
    (hbound : ∀ store l r, (report store l r).length ≤ c * (store.length + l.length + r.length + 1)) :
    polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))
      TableScan.encodeState (zipScan left right report) := by
  apply FrameWordScans.polyTime_comp zipHeaderTime
  apply SavedLabelScan.scanPrefixTime _ c ?_ (zipReadTime hl hr hreport)
  intro store input field tail hs
  unfold zipRead at hs
  cases hu : unpairWords input with
  | none => simp [hu] at hs
  | some p =>
    obtain ⟨l, r⟩ := p
    cases hL : left l with
    | none => simp [hu, hL] at hs
    | some p =>
      obtain ⟨lf, lt⟩ := p
      cases hR : right r with
      | none => simp [hu, hL, hR] at hs
      | some p =>
        obtain ⟨rf, rt⟩ := p
        simp [hu, hL, hR] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨hlt, hlf⟩ := hleft l lf lt hL
        obtain ⟨hrt, hrf⟩ := hright r rf rt hR
        have hpair := (TopicsUA.CSP.unpairWords_exact input l r).mp hu
        simp only [← hpair, TopicsUA.CSP.pairWords_length]
        exact ⟨by omega, (hbound store lf rf).trans (Nat.mul_le_mul_left c (by omega))⟩

theorem zipRead_exact {left right : Word → Option (Word × Word)}
    (report : Word → Word → Word → Word) (store l r lf rf lt rt : Word)
    (hL : left l = some (lf, lt)) (hR : right r = some (rf, rt)) :
    zipRead left right report store (pairWords l r) =
      some (report store lf rf, pairWords lt rt) := by
  simp [zipRead, hL, hR]

private theorem readZipList {X Y : Type} {left right : Word → Option (Word × Word)}
    (writeL : X → Word) (writeR : Y → Word)
    (hleft : ∀ f t, left (writeL f ++ t) = some (writeL f, t))
    (hright : ∀ f t, right (writeR f ++ t) = some (writeR f, t))
    (report : Word → Word → Word → Word) (store lt rt : Word)
    (xs : List (X × Y)) :
    readList (zipRead left right report store) xs.length
      (pairWords (xs.flatMap (writeL ∘ Prod.fst) ++ lt) (xs.flatMap (writeR ∘ Prod.snd) ++ rt)) =
      some (xs.map (fun p => report store (writeL p.1) (writeR p.2)), pairWords lt rt) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨l, r⟩ := p
    let lrest := xs.flatMap (writeL ∘ Prod.fst) ++ lt
    let rrest := xs.flatMap (writeR ∘ Prod.snd) ++ rt
    have hstep := zipRead_exact report store (writeL l ++ lrest) (writeR r ++ rrest)
      (writeL l) (writeR r) lrest rrest (hleft l lrest) (hright r rrest)
    rw [show ((l, r) :: xs).flatMap (writeL ∘ Prod.fst) ++ lt =
      writeL l ++ lrest by simp [lrest, List.append_assoc],
      show ((l, r) :: xs).flatMap (writeR ∘ Prod.snd) ++ rt =
      writeR r ++ rrest by simp [rrest, List.append_assoc]]
    simp [readList, hstep, ih, lrest, rrest]

theorem zipScan_exact {X Y : Type} {left right : Word → Option (Word × Word)}
    (writeL : X → Word) (writeR : Y → Word)
    (hleft : ∀ f t, left (writeL f ++ t) = some (writeL f, t))
    (hright : ∀ f t, right (writeR f ++ t) = some (writeR f, t))
    (report : Word → Word → Word → Word) (store lt rt : Word)
    (xs : List (X × Y)) :
    zipScan left right report
        (store, unary xs.length ++ (xs.flatMap (writeL ∘ Prod.fst) ++ lt),
          xs.flatMap (writeR ∘ Prod.snd) ++ rt) =
      some (store, FrameWordScans.recordStream (xs.map (fun p => report store (writeL p.1) (writeR p.2))),
        pairWords lt rt) := by
  simp [zipScan, zipHeader, UnaryField.split_exact, SavedLabelScan.scanPrefix, readUnary_encode,
    readZipList writeL writeR hleft hright]

end TopicsUA.CSP.ClassPinPreparationWords.RepinHeader

namespace TopicsUA.CSP.ClassPinPreparationWords.RepinCap

open ClassPinPreparationWordsSpec
open FrameEncoding
open FrameEncodingSpec (writeList)
open TimeModelSpec (Word polyTime separatePair unary readUnary)
open FrameWordScansSpec (compareIdentifiers orderCode)
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem constantTime (w : Word) : polyTime id id (fun _ : Word => w) :=
  ControlSummary.boundedLookup 0 (fun _ => w) w (fun _ _ => rfl)
    (fun _ => by by_cases h : w = [] <;> simp [h])

private theorem selfTime : polyTime (id : Word → Word) id id := by
  exact FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime

private theorem appendTime {α : Type} {ea : α → Word} {f g : α → Word}
    (hf : polyTime ea id f) (hg : polyTime ea id g) :
    polyTime ea id (fun a => f a ++ g a) :=
  FrameWordScans.polyTime_comp (RetainedPair.fanout (eb := (id : Word → Word))
    (ec := (id : Word → Word)) hf hg) RetainedPair.concatTime

private def contextField (n : Nat) (ctx : Word) : Word :=
  QueryDispatch.strip (RecordStream.lookup (unary n, ctx))

private theorem fieldTime (n : Nat) : polyTime id id (contextField n) := by
  have pair := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    (constantTime (unary n)) selfTime
  exact FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp pair RecordStream.lookupTime) QueryDispatch.stripTime

private def labelField (p : Word × Word) : Word :=
  ControlSummary.replyOr [false] (QueryDispatch.strip (RecordStream.lookup p))

private theorem labelFieldTime : polyTime separatePair id labelField := by
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp
    RecordStream.lookupTime QueryDispatch.stripTime) (ControlSummary.replyOr_polyTime [false])

private def equalReply (w : Word) : Word := [w == [true, false, true]]

private theorem equalReplyTime : polyTime id id equalReply :=
  ControlSummary.boundedLookup 3 equalReply [false] (fun w h => by
    have hn : w ≠ [true, false, true] := by
      intro e
      rw [e] at h
      simp at h
    simp [equalReply, hn]) (fun _ => Or.inl (by simp [equalReply]))

private def sameOrdinal (p : Word × Word) : Word :=
  equalReply (compareIdentifiers (p.1 ++ p.2))

private theorem sameOrdinalTime : polyTime separatePair id sameOrdinal := by
  have hc := RetainedPair.forget FrameWordScans.compareIdentifiersTime
  have h := FrameWordScans.polyTime_comp RetainedPair.concatTime hc
  have hr := FrameWordScans.polyTime_comp h equalReplyTime
  exact hr

private theorem sameOrdinal_exact (i j : Nat) :
    sameOrdinal (unary i, unary j) = [decide (i = j)] := by
  have hj : readUnary (unary j) = some (j, []) := readUnary_exact.mpr (by simp)
  simp only [sameOrdinal, compareIdentifiers, readUnary_encode, Option.bind_eq_bind,
    Option.bind_some, hj]
  cases h : compare i j with
  | lt =>
    have e : i ≠ j := ((Nat.compare_eq_lt.mp h).ne)
    simp [equalReply, e, orderCode, FrameWordScansSpec.reply]
  | eq =>
    have e : i = j := Nat.compare_eq_eq.mp h
    simp [equalReply, e, orderCode, FrameWordScansSpec.reply]
  | gt =>
    have e : i ≠ j := ((Nat.compare_eq_gt.mp h).ne')
    simp [equalReply, e, orderCode, FrameWordScansSpec.reply]

/-- Store the selected value, tested ordinal, and all label records so
their encoded fields may be located without restricting ordinal widths. -/
def context {d : Nat} (value tested : Nat) (labels : List (Option (LabelSlots d))) : Word :=
  FrameWordScans.recordStream [unary value, unary tested,
    FrameWordScans.recordStream (labels.map writeLabel)]

def capReport (d : Nat) (ctx original domain : Word) : Word :=
  let value := contextField 0 ctx
  let tested := contextField 1 ctx
  let labels := contextField 2 ctx
  render d (sameOrdinal (tested, original) ++ value ++
    labelField (tested, labels) ++ labelField (original, labels) ++ domain)

theorem capReportTime (d : Nat) :
    polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))
      id (fun p => capReport d p.1 p.2.1 p.2.2) := by
  let enc (p : Word × Word × Word) := separatePair (p.1, separatePair p.2)
  have hctx : polyTime enc id (fun p => p.1) :=
    ScopeMask.pairFirst (id : Word → Word) separatePair
  have hfst : polyTime enc id (fun p => p.2.1) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairSecond (id : Word → Word) separatePair)
      (ScopeMask.pairFirst (id : Word → Word) (id : Word → Word))
  have hsnd : polyTime enc id (fun p => p.2.2) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairSecond (id : Word → Word) separatePair)
      RetainedPair.secondTime
  have hval := FrameWordScans.polyTime_comp hctx (fieldTime 0)
  have htested := FrameWordScans.polyTime_comp hctx (fieldTime 1)
  have hlabels := FrameWordScans.polyTime_comp hctx (fieldTime 2)
  have hsrc := FrameWordScans.polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) htested hlabels)
    labelFieldTime
  have hdst := FrameWordScans.polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hfst hlabels)
    labelFieldTime
  have heq := FrameWordScans.polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) htested hfst)
    sameOrdinalTime
  have hwords := appendTime (appendTime (appendTime (appendTime heq hval) hsrc) hdst) hsnd
  exact FrameWordScans.polyTime_comp hwords (renderTime d)

private theorem labelField_exact {d : Nat} (i : Nat) (labels : List (Option (LabelSlots d))) :
    labelField (unary i, FrameWordScans.recordStream (labels.map writeLabel)) =
      writeLabel (labels[i]?).join := by
  unfold labelField
  rw [RecordStream.lookup_exact, List.getElem?_map]
  cases h : labels[i]? with
  | none => rfl
  | some f =>
    cases f <;>
      simp [FrameWordScansSpec.reply, QueryDispatch.strip, RetainedPair.nextArgument,
        ControlSummary.replyOr, writeLabel]

theorem capReport_exact {d : Nat} (value tested original : Nat) (valueLt : value < d)
    (labels : List (Option (LabelSlots d))) (domain : List Nat) (count : domain.length ≤ d)
    (tokens : ∀ a ∈ domain, a < d) :
    capReport d (context value tested labels) (unary original) (writeList unary domain) =
      writeList unary
        (cap d (decide (tested = original)) value (labels[tested]?).join
          (labels[original]?).join domain) := by
  have hval : contextField 0 (context value tested labels) = unary value := by
    simp [contextField, context, RecordStream.lookup_exact, FrameWordScansSpec.reply,
      QueryDispatch.strip, RetainedPair.nextArgument]
  have htested : contextField 1 (context value tested labels) = unary tested := by
    simp [contextField, context, RecordStream.lookup_exact, FrameWordScansSpec.reply,
      QueryDispatch.strip, RetainedPair.nextArgument]
  have hlabels : contextField 2 (context value tested labels) =
      FrameWordScans.recordStream (labels.map writeLabel) := by
    simp [contextField, context, RecordStream.lookup_exact, FrameWordScansSpec.reply,
      QueryDispatch.strip, RetainedPair.nextArgument]
  simp only [capReport, hval, htested, hlabels, sameOrdinal_exact, labelField_exact]
  exact render_exact _ _ valueLt _ _ _ count tokens

end TopicsUA.CSP.ClassPinPreparationWords.RepinCap

namespace TopicsUA.CSP.ClassPinPreparationWords.RepinCap

open FrameEncoding ClassPinPreparationWordsSpec
open FrameEncodingSpec (writeList readCounted)
open TimeModelSpec (Word polyTime separatePair unary readUnary pairWords)
open private ShortWord shortWord_finite from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameLocalTables
open private readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private noncomputable def maxCapLength (d : Nat) : Nat :=
  letI : Finite (ShortWord (width d)) := shortWord_finite _
  letI : Fintype (ShortWord (width d)) := Fintype.ofFinite _
  Finset.univ.sup fun w : ShortWord (width d) => (render d w.val).length

private theorem render_length (d : Nat) (input : Word) :
    (render d input).length ≤ maxCapLength d := by
  by_cases h : input.length ≤ width d
  · letI : Finite (ShortWord (width d)) := shortWord_finite _
    letI : Fintype (ShortWord (width d)) := Fintype.ofFinite _
    unfold maxCapLength
    exact Finset.le_sup
      (f := fun w : ShortWord (width d) => (render d w.val).length) (Finset.mem_univ ⟨input, h⟩)
  · simp [render, h]

theorem capReport_length (d : Nat) (ctx ordinal domain : Word) :
    (capReport d ctx ordinal domain).length ≤ maxCapLength d :=
  render_length d _

private theorem splitDomain_exact (domain : List Nat) (tail : Word) :
    TablePrefix.splitScope (writeList unary domain ++ tail) = some (writeList unary domain, tail) := by
  have h : readCounted readUnary (writeList unary domain ++ tail) = some (domain, tail) :=
    (readValues_exact domain _ _).mpr rfl
  simp [TablePrefix.splitScope, h]

private theorem splitDomain_sound {input field tail : Word} (h : TablePrefix.splitScope input = some (field, tail)) :
    input = field ++ tail := by
  obtain ⟨⟨xs, rest⟩, hread, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact (readValues_exact xs _ _).mp hread

/-- Iterate the cap update over retained ordinals and raw domain blocks.
The first input includes its list count. The second contains the raw domain
blocks without their outer count, followed by the table list. -/
def scanCaps (d : Nat) (p : Word × Word × Word) : TableScan.ScanState :=
  RepinHeader.zipScan UnaryField.split TablePrefix.splitScope (capReport d) p

theorem scanCapsTime (d : Nat) :
    polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))
      TableScan.encodeState (scanCaps d) := by
  refine RepinHeader.zipScanTime (maxCapLength d) UnaryField.splitTime TablePrefix.splitScopeTime
    ?_ ?_ (capReportTime d) ?_
  · intro input field tail h
    rw [UnaryField.split_sound h]
    simp
  · intro input field tail h
    rw [splitDomain_sound h]
    simp
  · intro store l r
    exact (capReport_length d store l r).trans (Nat.le_mul_of_pos_right _ (by omega))

theorem scanCaps_exact {d : Nat} (value tested : Nat) (valueLt : value < d)
    (labels : List (Option (LabelSlots d))) (vars : List (Nat × List Nat))
    (fits : ∀ p ∈ vars, p.2.length ≤ d ∧ ∀ a ∈ p.2, a < d)
    (leftTail rightTail : Word) :
    scanCaps d (context value tested labels,
      writePositionList (vars.map Prod.fst) ++ leftTail,
      vars.flatMap (writeList unary ∘ Prod.snd) ++ rightTail) =
      some (context value tested labels,
        FrameWordScans.recordStream (vars.map (fun p => writeList unary
          (cap d (decide (tested = p.1)) value (labels[tested]?).join
            (labels[p.1]?).join p.2))),
        pairWords leftTail rightTail) := by
  have hwrite : writePositionList (vars.map Prod.fst) ++ leftTail =
      unary vars.length ++ (vars.flatMap (unary ∘ Prod.fst) ++ leftTail) := by
    simp [writePositionList, writeList, List.flatMap_map, List.append_assoc, Function.comp_def]
  rw [hwrite, scanCaps, RepinHeader.zipScan_exact unary (writeList unary)
    UnaryField.split_exact splitDomain_exact]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and, and_true]
  apply congrArg FrameWordScans.recordStream
  apply List.map_congr_left
  intro p hp
  exact capReport_exact value tested p.1 valueLt labels p.2 (fits p hp).1 (fits p hp).2

end TopicsUA.CSP.ClassPinPreparationWords.RepinCap


namespace TopicsUA.CSP.ClassPinPreparationWords

open FrameEncoding
open TimeModelSpec (Word unary readUnary readList pairWords separatePair optionalPair polyTime)
open FrameEncodingSpec (FrameRecord TableRecord readTable writeList writeTable frameReply recordOf)
open FiniteDecisionSpec (Frame arityBounded)
open FrameWordScans (polyTime_comp recordStream)
open private readUnary_exact readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private truePrefixTime domainReply_written stream_roundTrip from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

namespace ProjectionScan

theorem collectReportsTime {readOne : Word → Word → Option (Word × Word)}
    (h : polyTime optionalPair optionalPair (TableScan.collect readOne)) :
    polyTime separatePair id
      (fun p : Word × Word => ((TableScan.collect readOne (some p)).map Prod.snd).getD []) := by
  have htag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have hfinish : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      ?_ ?_ (RetainedPair.runOptional RetainedPair.secondTime)
    · intro p; cases p <;> rfl
    · intro p; rfl
  exact polyTime_comp (polyTime_comp htag h) hfinish

/-- Turn consecutively framed reports into ordinary counted fields. -/
def counted (stream : Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (QueryDispatch.strip (FrameWordScansSpec.emit stream)))

theorem countedTime : polyTime id id counted := by
  have hemit : polyTime id id FrameWordScansSpec.emit := RetainedPair.forget FrameWordScans.emitTime
  have hdrop := polyTime_comp hemit QueryDispatch.stripTime
  have hflat := polyTime_comp hdrop CountedRecords.flattenTime
  exact polyTime_comp hflat QueryDispatch.stripTime

theorem counted_written (fields : List Word) :
    counted (recordStream fields) = writeList id fields := by
  unfold counted FrameWordScansSpec.emit
  rw [stream_roundTrip fields _ (recordStream_length_ge fields)]
  have hstrip (w : Word) : QueryDispatch.strip (true :: w) = w := by
    simp [QueryDispatch.strip, RetainedPair.nextArgument]
  simp only [Option.map_some, FrameWordScansSpec.reply, hstrip, CountedRecords.flatten_writeCounted,
    List.cons_append, writeList, List.flatMap_def, List.map_id]

end ProjectionScan

namespace FrameProjection

/-- Gather the selected domains in the order of the original positions. -/
def domainsWord (p : Word × Word) : Word :=
  QueryDispatch.strip (IndexedDomains.gather (p.1, DomainHeader.dropCounts p.2))

theorem domainsWordTime : polyTime separatePair id domainsWord := by
  have h := polyTime_comp (RetainedPair.mapRight false DomainHeader.dropCountsTime)
    IndexedDomains.gatherTime
  exact polyTime_comp h QueryDispatch.stripTime

private theorem lookupDomain (ds : List (List Nat)) (i : Nat) :
    IndexedDomains.readReply (IndexedDomains.lookup
      (unary i, FrameWordScansSpec.writeCounted (ds.map (writeList unary)))) =
      ds[i]?.map (writeList unary) := by
  simp [IndexedDomains.lookup_exact, List.getElem?_map]

private theorem gatherDomains (ds : List (List Nat)) (positions : List Nat)
    (h : ∀ i ∈ positions, i < ds.length) :
    IndexedDomains.tableInput (FrameWordScansSpec.writeCounted (ds.map (writeList unary))) positions [] =
      some (writeList (writeList unary) (positions.filterMap (fun i => ds[i]?))) := by
  have hMapped : (positions.mapM fun i => IndexedDomains.readReply
      (IndexedDomains.lookup (unary i, FrameWordScansSpec.writeCounted (ds.map (writeList unary))))) =
      some ((positions.filterMap (fun i => ds[i]?)).map (writeList unary)) := by
    induction positions with
    | nil => rfl
    | cons i rest ih =>
      have hi := h i (by simp)
      have hRest : ∀ j ∈ rest, j < ds.length := fun j hj => h j (by simp [hj])
      have hr := ih hRest
      simp only [lookupDomain] at hr
      simp [List.mapM_cons, lookupDomain, hr, hi]
  have hcount : (positions.filterMap (fun i => ds[i]?)).length = positions.length := by
    clear hMapped
    induction positions with
    | nil => rfl
    | cons i rest ih =>
      have hi := h i (by simp)
      have hRest : ∀ j ∈ rest, j < ds.length := fun j hj => h j (by simp [hj])
      simp [hi, ih hRest]
  simp [IndexedDomains.tableInput, hMapped, writeList, hcount, List.flatMap_def]

theorem domainsWord_written (ds : List (List Nat)) (positions : List Nat)
    (h : ∀ i ∈ positions, i < ds.length) :
    domainsWord (writeList unary positions, DomainHeader.encode ds) =
      writeList (writeList unary) (positions.filterMap (fun i => ds[i]?)) := by
  simp [domainsWord, DomainHeader.dropCounts_encode, IndexedDomains.gather_scope, gatherDomains ds positions h,
    QueryDispatch.strip, RetainedPair.nextArgument, FrameWordScansSpec.reply]

section Tables

universe u

variable {A : Type u} [Fintype A] [LinearOrder A]
variable (number : A ≃ Fin (Fintype.card A)) (k : Nat)

def projectedTableWords (p : Word × Word) : Word :=
  ProjectionScan.counted
    (((TableScan.collect (ScopeProjection.readProjectedTable number k) (some p)).map Prod.snd).getD [])

theorem projectedTableWordsTime : polyTime separatePair id (projectedTableWords number k) := by
  obtain ⟨_, hb⟩ := ScopeProjection.readProjectedTable_bound number k
  have h := PolynomialScan.collectTime (ScopeProjection.readProjectedTable number k)
    (fun store input report tail h => (hb store input report tail h).1)
    (ScopeProjection.readProjectedTable_time number k)
  have hcollect := ProjectionScan.collectReportsTime h
  exact polyTime_comp hcollect ProjectionScan.countedTime

private theorem projectedTableList (positions : List Nat) (tables : List TableRecord) (tail : Word)
    (h : ∀ T ∈ tables, T.scope.length ≤ k ∧
      (writeList (writeList unary) T.rows).length ≤
        ComponentKernel.projectionRowsBudget (Fintype.card A) k) :
    readList (ScopeProjection.readProjectedTable number k (writeList unary positions)) tables.length
      (tables.flatMap writeTable ++ tail) =
      some (tables.map (writeTable ∘ ComponentKernel.projectTableRecord number positions), tail) := by
  induction tables with
  | nil => rfl
  | cons T tables ih =>
    obtain ⟨ha, hr⟩ := h T (by simp)
    have hrest : ∀ T ∈ tables, T.scope.length ≤ k ∧
        (writeList (writeList unary) T.rows).length ≤
          ComponentKernel.projectionRowsBudget (Fintype.card A) k :=
      fun T ht => h T (by simp [ht])
    simp [readList, List.append_assoc, ScopeProjection.readProjectedTable_written number k positions T _ ha hr,
      ih hrest]

theorem projectedTableWords_written (positions : List Nat) (tables : List TableRecord)
    (h : ∀ T ∈ tables, T.scope.length ≤ k ∧
      (writeList (writeList unary) T.rows).length ≤
        ComponentKernel.projectionRowsBudget (Fintype.card A) k) :
    projectedTableWords number k (writeList unary positions, writeList writeTable tables) =
      writeList writeTable (tables.map (ComponentKernel.projectTableRecord number positions)) := by
  have hparse : readUnary (writeList writeTable tables) = some (tables.length, tables.flatMap writeTable) :=
    readUnary_encode _ _
  have hlist := projectedTableList number k positions tables [] h
  simp only [List.append_nil] at hlist
  simp only [projectedTableWords, TableScan.collect, hparse, hlist, Option.bind_eq_bind,
    Option.bind_some, Option.map_some, Option.getD_some, ProjectionScan.counted_written]
  simp [writeList, List.flatMap_def, List.map_map, Function.comp_def]

end Tables

section Frames

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private def arguments (p : Word × Word × Word) : Word :=
  separatePair (separatePair (p.1, p.2.1), p.2.2)

private noncomputable def parts (p : Word × Word) : Option (Word × Word × Word) :=
  (DomainHeader.paired (DomainHeader.closedTest number w) p.2).map
    fun (domainStore, rawTables) => (p.1, domainStore, rawTables)

private def taggedArgs (p : Option (Word × Word × Word)) : Word := frameReply (p.map arguments)

private theorem partsTime : polyTime separatePair taggedArgs (parts number w) := by
  have hpair : polyTime separatePair id (fun p : Word × Word => separatePair p) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
  have h := MappedPrefix.time (DomainHeader.paired (DomainHeader.closedTest number w))
    separatePair (DomainHeader.closedPairTime number w) hpair
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  unfold taggedArgs parts MappedPrefix.readMapped
  simp only [id_eq]
  cases DomainHeader.paired (DomainHeader.closedTest number w) p.2 with
  | none => rfl
  | some q => cases q; rfl

private def projected (p : Word × Word × Word) : Word :=
  domainsWord (p.1, p.2.1) ++ projectedTableWords number k (p.1, p.2.2)

private theorem projectedTime : polyTime arguments id (projected number k) := by
  let view (p : Word × Word × Word) := ((p.1, p.2.1), p.2.2)
  have hd : polyTime arguments separatePair (fun p : Word × Word × Word => (p.1, p.2.1)) :=
    RetainedPair.reencode view (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.ScopeMask.pairFirst separatePair id)
  have left : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    FrameEncoding.ScopeMask.pairFirst id id
  have ht : polyTime arguments separatePair (fun p : Word × Word × Word => (p.1, p.2.2)) :=
    RetainedPair.reencode view (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapLeftEncoded left)
  have hfan := RetainedPair.fanout (eb := (id : Word → Word)) (ec := id)
    (polyTime_comp hd domainsWordTime) (polyTime_comp ht (projectedTableWordsTime number k))
  exact polyTime_comp hfan RetainedPair.concatTime

/-- Project a complete frame with an explicit list of retained ambient
ordinals. The domain and occurrence reports are concatenated in frame order. -/
noncomputable def frameWord (p : Word × Word) : Word :=
  ((parts number w p).map (projected number k)).getD []

theorem frameWordTime : polyTime separatePair id (frameWord number w k) := by
  have hproject : polyTime taggedArgs id
      (fun p : Option (Word × Word × Word) => (p.map (projected number k)).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word × Word) → Option (Word × Word × Word))
      ?_ ?_ (RetainedPair.runOptional (projectedTime number k))
    · intro p; cases p <;> rfl
    · intro p; rfl
  exact polyTime_comp (partsTime number w) hproject

theorem frameWord_exact (S : Frame.{u,0} w) (hS : arityBounded k S) (positions : List Nat)
    (hpos : ∀ i ∈ positions, i < (recordOf number S).domains.length) :
    frameWord number w k (writeList unary positions, FrameEncodingSpec.frameWord number S) =
      FrameEncodingSpec.writeRecord (ComponentKernel.projectFrameRecord number positions (recordOf number S)) := by
  let record := recordOf number S
  have readDomains : FrameEncodingSpec.readCounted (FrameEncodingSpec.readCounted readUnary)
      (FrameEncodingSpec.writeRecord record) = some (record.domains, writeList writeTable record.tables) := by
    exact ComponentKernel.projection_readCounted_write
      (ComponentKernel.projection_readCounted_write readUnary_encode) _ _
  have closed : record.domains.all (fun d => DomainHeader.closedTest number w (writeList unary d)) = true := by
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hd
    unfold DomainHeader.closedTest
    rw [domainReply_written number S x]
    rfl
  have hParts : parts number w (writeList unary positions, FrameEncodingSpec.frameWord number S) =
      some (writeList unary positions, DomainHeader.encode record.domains,
        writeList writeTable record.tables) := by
    unfold parts DomainHeader.paired
    rw [DomainHeader.read_eq]
    rw [show FrameEncodingSpec.frameWord number S = FrameEncodingSpec.writeRecord record from rfl,
      readDomains]
    simp
    exact List.all_eq_true.mp closed
  have good : ∀ T ∈ record.tables, T.scope.length ≤ k ∧
      (writeList (writeList unary) T.rows).length ≤
        ComponentKernel.projectionRowsBudget (Fintype.card A) k := by
    intro T hT
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hT
    exact ⟨by simpa using hS P hP, ComponentKernel.encodedRows_budget number P (hS P hP)⟩
  unfold frameWord
  rw [hParts]
  simp only [Option.map_some, Option.getD_some, projected,
    domainsWord_written record.domains positions hpos,
    projectedTableWords_written number k positions record.tables good]
  rfl

end Frames

end FrameProjection

end TopicsUA.CSP.ClassPinPreparationWords


namespace TopicsUA.CSP.ClassPinPreparationWords.FrameProjection

open FrameEncoding
open TimeModelSpec (Word unary readUnary readList pairWords separatePair optionalPair polyTime)
open FrameEncodingSpec (FrameRecord recordOf writeList)
open FiniteDecisionSpec (Frame arityBounded)
open ClassPinPreparationWordsSpec (writeOptional writeComponent componentRecord writePositionList)
open FrameWordScans (polyTime_comp)
open private truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private noncomputable def componentPayload (p : Word × Word) : Word :=
  pairWords p.1 (frameWord number w k p)

private theorem componentPayloadTime : polyTime separatePair id (componentPayload number w k) := by
  have hpos : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    FrameEncoding.ScopeMask.pairFirst id id
  have hv := RetainedPair.fanout (eb := (id : Word → Word)) (ec := id) hpos (frameWordTime number w k)
  exact polyTime_comp hv TopicsUA.CSP.pairWords_polyTime

/-- Finish a component call after reachability has produced both the retained
original ordinals and the original unmodified frame word. -/
noncomputable def finishComponent (input : Option (Word × Word)) : Word :=
  writeOptional id (input.map (componentPayload number w k))

theorem finishComponentTime : polyTime optionalPair id (finishComponent number w k) := by
  have hpos := polyTime_comp (componentPayloadTime number w k) truePrefixTime
  have h := RetainedPair.runOptional hpos
  have h' := polyTime_comp h (ControlSummary.replyOr_polyTime [false])
  apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word)) ?_ ?_ h'
  · intro p; cases p <;> rfl
  · intro p; cases p <;> rfl

theorem finishComponent_exact (S : Frame.{u,0} w) (hS : arityBounded k S) (x : S.Variable) :
    let positions := ComponentKernel.recordComponentPositions (recordOf number S) (S.vars.idxOf x)
    finishComponent number w k
      (some (writePositionList positions, FrameEncodingSpec.frameWord number S)) =
      writeOptional writeComponent (some (componentRecord number S x)) := by
  dsimp only
  let R := recordOf number S
  let positions := ComponentKernel.recordComponentPositions R (S.vars.idxOf x)
  have bounds : ∀ i ∈ positions, i < R.domains.length := by
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  have hp := frameWord_exact number w k S hS positions bounds
  change writeOptional id (some (pairWords (writeList unary positions)
      (frameWord number w k (writeList unary positions, FrameEncodingSpec.frameWord number S)))) = _
  have hc : ComponentKernel.recordComponent number R (S.vars.idxOf x) =
      componentRecord number S x := ComponentKernel.recordComponent_eq number S x
  rw [hp, ← hc]
  rfl

end TopicsUA.CSP.ClassPinPreparationWords.FrameProjection

namespace TopicsUA.CSP.ClassPinPreparationWords.PinTransport

open FrameEncoding
open FrameEncodingSpec (TableRecord writeList writeTable)
open ClassPinPreparationWordsSpec (LabelSlots writeLabel writeSlots)
open TimeModelSpec (Word unary readUnary polyTime separatePair optionalPair)
open FrameWordScans (polyTime_comp)
open PinStreams (consumeTag consumeTagTime identityTime firstTime)
open private readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

abbrev Argument := Word × Word × Word × Word

/-- Word encodings of the source ordinal, destination ordinal, source label,
and one table occurrence, supplied in separate fields. -/
def input (p : Argument) : Word :=
  separatePair (p.1, NativePins.encodeCtx p.2)

private theorem sourceTime : polyTime input id (fun p : Argument => p.1) :=
  ScopeMask.pairFirst id NativePins.encodeCtx

private theorem restTime : polyTime input NativePins.encodeCtx (Prod.snd : Argument → Word × Word × Word) :=
  ScopeMask.pairSecond id NativePins.encodeCtx

private theorem targetTime : polyTime input id (fun p : Argument => p.2.1) :=
  polyTime_comp restTime NativePins.ctxFirstTime

private theorem labelTime : polyTime input id (fun p : Argument => p.2.2.1) := by
  have h := polyTime_comp restTime NativePins.ctxMiddleTime
  exact h

private theorem tableTime : polyTime input id (fun p : Argument => p.2.2.2) := by
  have h := polyTime_comp restTime NativePins.ctxLastTime
  exact h

private def scope (word : Word) : Word :=
  ((TablePrefix.splitScope word).map Prod.fst).getD []

private theorem scopeTime : polyTime id id scope := by
  have hfirst : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun o => by cases o <;> rfl) (fun _ => rfl)
      (PinStreams.consumeTag_optional firstTime)
  exact polyTime_comp TablePrefix.splitScopeTime hfirst

private def rows (word : Word) : Word :=
  ((TablePrefix.splitScope word).map Prod.snd).getD []

private theorem rowsTime : polyTime id id rows := by
  have hsecond : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun o => by cases o <;> rfl) (fun _ => rfl)
      (PinStreams.consumeTag_optional RetainedPair.secondTime)
  exact polyTime_comp TablePrefix.splitScopeTime hsecond

private theorem splitScope_exact (T : TableRecord) :
    TablePrefix.splitScope (writeTable T) =
      some (writeList unary T.scope, writeList (writeList unary) T.rows) := by
  have h := (readValues_exact T.scope (writeTable T) (writeList (writeList unary) T.rows)).mpr rfl
  simp [TablePrefix.splitScope, h]

private def lookupColumn (ordinal table : Word) : Word :=
  OrdinalSearch.result (OrdinalSearch.find (ordinal ++ scope table))

private theorem lookupColumnTime {α : Type} {e : α → Word} {i t : α → Word}
    (hi : polyTime e id i) (ht : polyTime e id t) :
    polyTime e id (fun p => lookupColumn (i p) (t p)) := by
  have h := polyTime_comp (NativePins.concatTime hi (polyTime_comp ht scopeTime))
    OrdinalSearch.rawTime
  exact RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) h

private theorem lookupColumn_exact (i : Nat) (T : TableRecord) :
    lookupColumn (unary i) (writeTable T) = OrdinalSearch.result (T.scope.idxOf? i) := by
  simp [lookupColumn, scope, splitScope_exact, OrdinalSearch.find_written]

private def guard (payload witness : Word) : Word :=
  RetainedPair.selectPayload (payload, [witness.headD false])

private theorem guardTime {α : Type} {e : α → Word} {payload witness : α → Word}
    (hp : polyTime e id payload) (hw : polyTime e id witness) :
    polyTime e id (fun p => guard (payload p) (witness p)) := by
  have hh : polyTime id id (fun w : Word => [w.headD false]) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) ReportBits.headTime
  exact NativePins.scanApplyTime hp (polyTime_comp hw hh) RetainedPair.selectPayloadTime

private def localArgument (p : Argument) : Word :=
  consumeTag id (lookupColumn p.1 p.2.2.2) ++
    consumeTag id (lookupColumn p.2.1 p.2.2.2) ++
    rows p.2.2.2 ++ consumeTag id p.2.2.1

private theorem localArgumentTime : polyTime input id localArgument := by
  have hsource := polyTime_comp (lookupColumnTime sourceTime tableTime) (consumeTagTime identityTime)
  have htarget := polyTime_comp (lookupColumnTime targetTime tableTime) (consumeTagTime identityTime)
  have hrows := polyTime_comp tableTime rowsTime
  have hlabel := polyTime_comp labelTime (consumeTagTime identityTime)
  exact NativePins.concatTime (NativePins.concatTime (NativePins.concatTime hsource htarget) hrows) hlabel

/-- Compute one possible transported label. Each column must occur and the
source must be present. Malformed local rows also produce an absent label. -/
def execute (d k : Nat) (p : Argument) : Word :=
  let payload := ControlSummary.replyOr [false] (LabelKernel.rowTransportWord d k (localArgument p))
  guard (guard (guard payload (lookupColumn p.1 p.2.2.2))
    (lookupColumn p.2.1 p.2.2.2)) p.2.2.1

theorem time (d k : Nat) : polyTime input id (execute d k) := by
  let r := LabelKernel.rowTransportRoutine d k
  have hr : polyTime id id (LabelKernel.rowTransportWord d k) := ⟨r.code, ⟨r.finiteAlphabet⟩⟩
  have hp := polyTime_comp localArgumentTime (polyTime_comp hr (ControlSummary.replyOr_polyTime [false]))
  exact guardTime (guardTime (guardTime hp (lookupColumnTime sourceTime tableTime))
    (lookupColumnTime targetTime tableTime)) labelTime

private theorem guard_present (payload tail : Word) :
    guard payload (true :: tail) = payload := rfl

private theorem guard_absent (payload tail : Word) :
    guard payload (false :: tail) = [false] := rfl

theorem execute_exact {d k : Nat} (T : TableRecord) (x y : Nat)
    (source : Option (LabelSlots d)) (hscope : T.scope.length ≤ k)
    (hrows : (writeList (writeList unary) T.rows).length ≤ ComponentKernel.projectionRowsBudget d k) :
    execute d k (unary x, unary y, writeLabel source, writeTable T) =
      writeLabel (LabelKernel.tryRecordEdge d T x y source) := by
  unfold execute LabelKernel.tryRecordEdge LabelKernel.recordEdge LabelKernel.edgeRows
  simp only [lookupColumn_exact]
  cases source with
  | none =>
    simp [writeLabel, guard_absent]
  | some f =>
    cases hx : T.scope.idxOf? x <;> cases hy : T.scope.idxOf? y
    · simp [writeLabel, OrdinalSearch.result, FrameEncodingSpec.frameReply, guard, RetainedPair.selectPayload]
    · simp [writeLabel, OrdinalSearch.result, FrameEncodingSpec.frameReply, guard, RetainedPair.selectPayload]
    · simp [writeLabel, OrdinalSearch.result, FrameEncodingSpec.frameReply, guard, RetainedPair.selectPayload]
    · rename_i i j
      have hi : i < k := ((List.idxOf?_eq_some_iff.mp hx).choose).trans_le hscope
      have hj : j < k := ((List.idxOf?_eq_some_iff.mp hy).choose).trans_le hscope
      have he :
          localArgument (unary x, unary y, writeLabel (some f), writeTable T) =
            LabelKernel.rowTransportInput i j T.rows f := by
        simp [localArgument, lookupColumn_exact, hx, hy, OrdinalSearch.result,
          FrameEncodingSpec.frameReply, rows, splitScope_exact, writeLabel,
          LabelKernel.rowTransportInput, List.append_assoc]
      simp only [he, LabelKernel.rowTransportWord_exact _ _ hi hj hrows, OrdinalSearch.result,
        FrameEncodingSpec.frameReply, Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [show LabelKernel.rowsEdgeMask d i j T.rows = (fun a b =>
        (T.rows.filterMap fun r => do
          let v ← r[i]?
          let w ← r[j]?
          pure (v, w)).contains (a.val, b.val)) from rfl]
      rw [guard_present, guard_present, show writeLabel (some f) = true :: writeSlots f from rfl,
        guard_present]
      have positive (o : Option (LabelSlots d)) : (writeLabel o).isEmpty = false := by
        cases o <;> rfl
      simp only [ControlSummary.replyOr, positive, Bool.false_eq_true, ite_false]
      rfl

end TopicsUA.CSP.ClassPinPreparationWords.PinTransport

namespace TopicsUA.CSP.ClassPinPreparationWords

open ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncoding
open FrameEncodingSpec (FrameRecord TableRecord recordOf frameWord writeList)
open TimeModelSpec (Word unary readUnary pairWords unpairWords separatePair optionalPair polyTime)
open FrameWordScans (polyTime_comp)
open private projectTable_scope_le tableRecord_scope_sorted from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
universe u

section ComponentCall

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private def reachedAndEntry (p : Word × Word) : Word × Word :=
  (ScopeGraph.reachWord (pairWords p.1 p.2), p.1)

private theorem reachedAndEntryTime : polyTime separatePair separatePair reachedAndEntry :=
  RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    (polyTime_comp TopicsUA.CSP.pairWords_polyTime ScopeGraph.reachWord_time)
    (FrameEncoding.ScopeMask.pairFirst id id)

/-- Keep the original frame for projection after the selected scope search. -/
noncomputable def nativeComponent (input : Word) : Word :=
  FrameProjection.finishComponent number w k ((unpairWords input).map reachedAndEntry)

theorem nativeComponent_time : polyTime id id (nativeComponent number w k) := by
  have hmap : polyTime optionalPair optionalPair (Option.map reachedAndEntry) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime reachedAndEntryTime)
  exact polyTime_comp (polyTime_comp TopicsUA.CSP.unpairWords_polyTime hmap)
    (FrameProjection.finishComponentTime number w k)

theorem nativeComponent_exact (S : Frame.{u,0} w) (hS : arityBounded k S) (x : S.Variable) :
    nativeComponent number w k (pairWords (FrameEncodingSpec.frameWord number S) (unary (S.vars.idxOf x))) =
      writeOptional writeComponent (some (componentRecord number S x)) := by
  simp only [nativeComponent, TopicsUA.CSP.unpairWords_pair, Option.map_some, reachedAndEntry]
  rw [ClassPinScopeReachWords.reachWord_exact, ← ComponentKernel.recordComponentPositions_eq]
  exact FrameProjection.finishComponent_exact number w k S hS x

end ComponentCall

/-- The finite-alphabet transition proofs bound the five output words as well. -/
theorem polynomialSize_of_polyTime (ops : Operations)
    (roots : polyTime id id ops.roots) (component : polyTime id id ops.component)
    (pins : polyTime id id ops.pins) (prepare : polyTime id id ops.prepare)
    (repin : polyTime id id ops.repin) : ops.PolynomialSize := by
  obtain ⟨p₁, h₁⟩ := FrameWordScans.encodedOutputSize roots
  obtain ⟨p₂, h₂⟩ := FrameWordScans.encodedOutputSize component
  obtain ⟨p₃, h₃⟩ := FrameWordScans.encodedOutputSize pins
  obtain ⟨p₄, h₄⟩ := FrameWordScans.encodedOutputSize prepare
  obtain ⟨p₅, h₅⟩ := FrameWordScans.encodedOutputSize repin
  refine ⟨p₁ + p₂ + p₃ + p₄ + p₅, fun input => ?_⟩
  have b₁ := h₁ input
  have b₂ := h₂ input
  have b₃ := h₃ input
  have b₄ := h₄ input
  have b₅ := h₅ input
  simp only [id_eq] at b₁ b₂ b₃ b₄ b₅
  simp only [Polynomial.eval_add]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

namespace SavedRepin

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The slot and row bounds depend only on the fixed carrier and arity. -/
def tableBudget (d k : Nat) : Nat :=
  max (d + 1 + d * d) (ComponentKernel.projectionRowsBudget d k)

theorem preparedDomains_fit (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (r : FailedPin S.D (Fintype.card A)) :
    ∀ xs ∈ (preparedRecord number S r).projection.domains,
      xs.length ≤ Fintype.card A ∧ ∀ a ∈ xs, a < Fintype.card A := by
  intro xs hxs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hxs
  constructor
  · simp only [List.length_map]
    have hlen : ((S.retained Subtype.val r.tables).values x).length =
        Fintype.card ((S.retained Subtype.val r.tables).D x) := by
      simp [Frame.values, Finset.length_sort]
    rw [hlen]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  · intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact (number _).isLt

theorem preparedRetained_length (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (r : FailedPin S.D (Fintype.card A)) :
    (preparedRecord number S r).retained.length =
      (preparedRecord number S r).projection.domains.length := by
  let U := reached r.labels
  let P := S.retained (fun x : U => x.val) r.tables
  have hl : (preparedRecord number S r).retained.length = (U.sort (· ≤ ·)).length :=
    List.length_map _
  have hr : (preparedRecord number S r).projection.domains.length = P.vars.length :=
    List.length_map _
  rw [hl, hr]
  change (U.sort (· ≤ ·)).length = ((Finset.univ : Finset ↥U).sort (· ≤ ·)).length
  simpa only [List.length_map] using
    (congrArg List.length (LabelKernel.sortedSubtypeKeys (S := S) U)).symm

theorem savedCaps_length (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (r : FailedPin S.D (Fintype.card A)) (a : Nat) :
    (savedCaps (preparedRecord number S r) a).length =
      (preparedRecord number S r).retained.length := by
  simp [savedCaps, preparedRetained_length number S r]

/-- Bounds needed by the occurrence renderer on a genuine saved preparation. -/
theorem renderingBounds (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    {k : Nat} (hS : arityBounded k S) (p : Pin S.D (Fintype.card A))
    (r : FailedPin S.D (Fintype.card A)) (hp : preparePin S.vars S.tables p = some r)
    (a : S.D r.tested.val) :
    let saved := preparedRecord number S r
    let caps := savedCaps saved (number a.val).val
    let budget := tableBudget (Fintype.card A) k
    (∀ cap ∈ caps, (writeList unary cap).length ≤ budget) ∧
      (∀ T ∈ saved.projection.tables, T.scope.Pairwise (· < ·) ∧ T.scope.length ≤ k ∧
        (∀ i ∈ T.scope, i < saved.retained.length ∧ i < caps.length) ∧
        (writeList (writeList unary) T.rows).length ≤ budget) := by
  let q := r.repin a
  let P := RepinKernel.queryProjection q
  let saved := preparedRecord number S r
  let caps := savedCaps saved (number a.val).val
  let d := Fintype.card A
  let budget := tableBudget d k
  change (∀ cap ∈ caps, (writeList unary cap).length ≤ budget) ∧
    (∀ T ∈ (recordOf number P).tables, T.scope.Pairwise (· < ·) ∧ T.scope.length ≤ k ∧
      (∀ i ∈ T.scope, i < saved.retained.length ∧ i < caps.length) ∧
      (writeList (writeList unary) T.rows).length ≤ budget)
  have ht : r.tables = S.tables.map (projectTable (reached r.labels)) := by
    dsimp only [preparePin] at hp
    split at hp
    · cases hp
      rfl
    · contradiction
  have hP : arityBounded k P := by
    intro T hT
    change T ∈ r.tables at hT
    rw [ht] at hT
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
    exact (projectTable_scope_le S (reached r.labels) U).trans (hS U hU)
  have hv : saved.retained.length = P.vars.length := by
    have he := preparedRetained_length number S r
    change saved.retained.length = (recordOf number P).domains.length at he
    simpa only [recordOf, List.length_map] using he
  have hc : caps.length = saved.retained.length := savedCaps_length number S r _
  constructor
  · intro cap hcap
    have hcanonical : caps = RepinKernel.encodedCaps number q := savedCaps_exact number S r a
    rw [hcanonical] at hcap
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hcap
    have hlen : (RepinKernel.encodedCap number (q.caps x)).length ≤ d := by
      rw [RepinKernel.encodedCap, List.length_map, Finset.length_sort]
      exact (Finset.card_le_univ _).trans
        (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
    refine (WordLengths.writeList_length_le _ _ d ?_).trans
      ((Nat.add_le_add (Nat.add_le_add_right hlen 1)
        (Nat.mul_le_mul_right d hlen)).trans (le_max_left _ _))
    intro token htoken
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp htoken
    have hv := (number v.val).isLt
    simp [unary, RepinKernel.token]
    omega
  · intro T hT
    obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hT
    refine ⟨tableRecord_scope_sorted number P U, ?_, ?_, ?_⟩
    · simpa using hP U hU
    · intro i hi
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi
      have hx : x ∈ P.vars := by simp [Frame.vars]
      rw [hc, hv]
      exact ⟨List.idxOf_lt_length_of_mem hx, List.idxOf_lt_length_of_mem hx⟩
    · exact (ComponentKernel.encodedRows_budget number U (hP U hU)).trans (le_max_right _ _)

end SavedRepin

end TopicsUA.CSP.ClassPinPreparationWords

namespace TopicsUA.CSP.ClassPinPreparationWords.NativePrepare

open ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open FrameEncoding
open FrameEncodingSpec (FrameRecord TableRecord writeList writeTable writeRecord recordOf)
open FrameWordScans (polyTime_comp)
open FrameWordScansSpec (writeCounted)
open TimeModelSpec (Word polyTime optionalPair separatePair unary readUnary pairWords unpairWords
  decisionBit)
open PinStreams (identityTime firstTime)
open private readUnary_exact readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private domainReply_written readValues_exact truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

universe u

private def pairEncoding {α β : Type} (ea : α → Word) (eb : β → Word) (p : α × β) : Word :=
  separatePair (ea p.1, eb p.2)

private theorem pairTime {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : α → γ} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (pairEncoding eb ec) (fun x => (f x, g x)) :=
  RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

private theorem asWordTime {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (hf : polyTime ea eb f) : polyTime ea id (fun x => eb (f x)) :=
  RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl) hf

private def pairPayload {α : Type} (encode : α → Word) (o : Option α) : Word :=
  (o.map (fun p => true :: encode p)).getD []

private theorem takeOption {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (hf : polyTime ea eb f) :
    polyTime (pairPayload ea) id (fun o : Option α => (o.map (fun p => eb (f p))).getD []) :=
  RetainedPair.runOptional hf

private theorem takeFirstTime : polyTime optionalPair id (fun p : Option (Word × Word) =>
    (p.map Prod.fst).getD []) :=
  RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun p => by cases p <;> rfl) (fun _ => rfl) (takeOption firstTime)

private theorem takeSecondTime : polyTime optionalPair id (fun p : Option (Word × Word) =>
    (p.map Prod.snd).getD []) :=
  RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun p => by cases p <;> rfl) (fun _ => rfl) (takeOption RetainedPair.secondTime)

private def firstUnary (input : Word) : Word := (UnaryField.split input |>.map Prod.fst).getD []
private def afterUnary (input : Word) : Word := (UnaryField.split input |>.map Prod.snd).getD []

private theorem firstUnaryTime : polyTime id id firstUnary :=
  polyTime_comp UnaryField.splitTime takeFirstTime

private theorem afterUnaryTime : polyTime id id afterUnary :=
  polyTime_comp UnaryField.splitTime takeSecondTime

@[simp] private theorem firstUnary_exact (n : Nat) (tail : Word) :
    firstUnary (unary n ++ tail) = unary n := by simp [firstUnary, UnaryField.split_exact]

@[simp] private theorem afterUnary_exact (n : Nat) (tail : Word) :
    afterUnary (unary n ++ tail) = tail := by simp [afterUnary, UnaryField.split_exact]

private def seedParts (d : Nat) (pin : Word) : Option (Word × Word) :=
  SavedLabelScan.readField d (true :: afterUnary pin)

private theorem seedPartsTime (d : Nat) : polyTime id optionalPair (seedParts d) :=
  polyTime_comp (polyTime_comp afterUnaryTime truePrefixTime) (SavedLabelScan.readFieldTime d)

private def seedField (d : Nat) (pin : Word) : Word := ((seedParts d pin).map Prod.fst).getD []

private theorem seedFieldTime (d : Nat) : polyTime id id (seedField d) :=
  polyTime_comp (seedPartsTime d) takeFirstTime

private def testedField (d : Nat) (pin : Word) : Word :=
  firstUnary (((seedParts d pin).map Prod.snd).getD [])

private theorem testedFieldTime (d : Nat) : polyTime id id (testedField d) :=
  polyTime_comp (polyTime_comp (seedPartsTime d) takeSecondTime) firstUnaryTime

private theorem seedParts_exact {d : Nat} (pin : PinIndex d) :
    seedParts d (writePin pin) =
      some (writeLabel (some pin.seed.2), unary pin.tested ++ unary pin.value) := by
  rw [seedParts, show writePin pin =
    unary pin.seed.1 ++ (writeSlots pin.seed.2 ++ (unary pin.tested ++ unary pin.value)) by
    simp [writePin, List.append_assoc], afterUnary_exact]
  exact SavedLabelScan.readField_writeLabel (some pin.seed.2) _

private theorem seedSource_exact {d : Nat} (pin : PinIndex d) :
    firstUnary (writePin pin) = unary pin.seed.1 := by
  simp [writePin, List.append_assoc]

private theorem seedField_exact {d : Nat} (pin : PinIndex d) :
    seedField d (writePin pin) = writeLabel (some pin.seed.2) := by
  simp [seedField, seedParts_exact]

private theorem testedField_exact {d : Nat} (pin : PinIndex d) :
    testedField d (writePin pin) = unary pin.tested := by
  simp [testedField, seedParts_exact]

section Input

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)

private noncomputable def entryParts (input : Word) : Option (Word × Word) :=
  DomainHeader.paired (DomainHeader.closedTest number w) input

private theorem entryPartsTime : polyTime id optionalPair (entryParts number w) :=
  DomainHeader.closedPairTime number w

private theorem entryParts_exact (S : Frame.{u,0} w) :
    entryParts number w (FrameEncodingSpec.frameWord number S) =
      some (DomainHeader.encode (recordOf number S).domains,
        writeList writeTable (recordOf number S).tables) := by
  let R := recordOf number S
  have hread : FrameEncodingSpec.readCounted (FrameEncodingSpec.readCounted readUnary)
      (FrameEncodingSpec.writeRecord R) = some (R.domains, writeList writeTable R.tables) :=
    readCounted_writeList (fun {_ ds _} => readValues_exact ds _ _) _ _
  have htest : R.domains.all (fun dom => DomainHeader.closedTest number w (writeList unary dom)) = true := by
    apply List.all_eq_true.mpr
    intro dom hdom
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hdom
    unfold DomainHeader.closedTest
    rw [domainReply_written number S x]
    rfl
  unfold entryParts DomainHeader.paired
  rw [DomainHeader.read_eq, show FrameEncodingSpec.frameWord number S = FrameEncodingSpec.writeRecord R from rfl, hread]
  simp only [Option.filter, htest, ite_true, Option.map_some]
  rfl

private noncomputable def variableCount (input : Word) : Nat :=
  (((readUnary (DomainHeader.dropCounts (((entryParts number w input).map Prod.fst).getD []))).map Prod.fst)).getD 0

private theorem countAloneTime :
    polyTime id unary (fun input : Word => ((readUnary input).map Prod.fst).getD 0) := by
  have ht := polyTime_comp firstUnaryTime (ControlSummary.replyOr_polyTime (unary 0))
  apply RetainedPair.reencode (ed := unary) (id : Word → Word) (fun _ => rfl) ?_ ht
  intro input
  cases hr : readUnary input with
  | none => simp [firstUnary, UnaryField.split, hr, ControlSummary.replyOr]
  | some p => obtain ⟨n, tail⟩ := p
              simp [firstUnary, UnaryField.split, hr, ControlSummary.replyOr, unary]

private theorem variableCountTime : polyTime id unary (variableCount number w) :=
  polyTime_comp (polyTime_comp (polyTime_comp (entryPartsTime number w) takeFirstTime)
    DomainHeader.dropCountsTime) countAloneTime

private noncomputable def occurrences (input : Word) : Word :=
  (((entryParts number w input).map Prod.snd).getD [])

private theorem occurrencesTime : polyTime id id (occurrences number w) :=
  polyTime_comp (entryPartsTime number w) takeSecondTime

private theorem variableCount_exact (S : Frame.{u,0} w) :
    variableCount number w (FrameEncodingSpec.frameWord number S) = (recordOf number S).domains.length := by
  simp [variableCount, entryParts_exact number w S, DomainHeader.dropCounts_encode,
    writeCounted, readUnary_encode]

private theorem occurrences_exact (S : Frame.{u,0} w) :
    occurrences number w (FrameEncodingSpec.frameWord number S) = writeList writeTable (recordOf number S).tables := by
  simp [occurrences, entryParts_exact number w S]

end Input

private def transport (d : Nat) : ClassPinLabelSweepWordsSpec.Transport (LabelSlots d) :=
  fun x y old T => LabelKernel.tryRecordEdge d T x y old

private theorem encoding (d : Nat) :
    ClassPinLabelSweepWordsSpec.LabelEncoding (SavedLabelScan.fieldWidth d) (writeLabel (d := d)) := by
  refine ⟨by simp [SavedLabelScan.fieldWidth], rfl, fun label => ⟨rfl, ?_⟩⟩
  exact SavedLabelScan.fieldLength (some label)

private theorem edgeTime (d k : Nat) :
    polyTime ClassPinLabelSweepWordsSpec.edgeInput id (PinTransport.execute d k) :=
  RetainedPair.reencode (id : ClassPinLabelSweepWordsSpec.EdgeArgument → _)
    (fun _ => rfl) (fun _ => rfl) (PinTransport.time d k)

private theorem stages_exact {d : Nat} (R : FrameRecord) (seed : Nat × LabelSlots d)
    (fuel : Nat) :
    ClassPinLabelSweepWordsSpec.stages (transport d) R.domains.length R.tables
      ((List.range R.domains.length).map (fun x => if seed.1 = x then some seed.2 else none)) fuel =
    LabelKernel.recordLabelStages d R seed fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [ClassPinLabelSweepWordsSpec.stages, ih]
    rfl

section Sweep

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private noncomputable def startSweep (p : Word × Word) : Nat × ClassPinLabelSweepWordsSpec.Context :=
  let n := variableCount number w p.1
  (n, writeList unary (List.range n), occurrences number w p.1,
    InitialLabels.dictionary (firstUnary p.2, seedField (Fintype.card A) p.2, unary n))

private theorem startSweepTime :
    polyTime separatePair ClassPinLabelSweepWordsSpec.iterationInput (startSweep number w) := by
  have hn := polyTime_comp firstTime (variableCountTime number w)
  have hv := polyTime_comp hn OrdinalRange.time
  have ht := polyTime_comp firstTime (occurrencesTime number w)
  have hsrc := polyTime_comp RetainedPair.secondTime firstUnaryTime
  have hseed := polyTime_comp RetainedPair.secondTime (seedFieldTime (Fintype.card A))
  have hinit := pairTime hsrc (pairTime hseed hn)
  have hinit' : polyTime separatePair NativePins.encodeCtx
      (fun p : Word × Word => (firstUnary p.2, seedField (Fintype.card A) p.2,
        unary (variableCount number w p.1))) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hinit
  have hold := polyTime_comp hinit' InitialLabels.dictionaryTime
  have hctx := pairTime hv (pairTime ht hold)
  have encodeCtx : polyTime separatePair ClassPinLabelSweepWordsSpec.contextInput
      (fun p : Word × Word => (writeList unary (List.range (variableCount number w p.1)),
        occurrences number w p.1, InitialLabels.dictionary
          (firstUnary p.2, seedField (Fintype.card A) p.2, unary (variableCount number w p.1)))) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) hctx
  have h := NativePins.concatTime (asWordTime hn) (asWordTime encodeCtx)
  exact RetainedPair.reencode (f := fun p : Word × Word =>
    unary ((variableCount number w ∘ Prod.fst) p) ++ ClassPinLabelSweepWordsSpec.contextInput
      (writeList unary (List.range (variableCount number w p.1)),
        occurrences number w p.1, InitialLabels.dictionary
          (firstUnary p.2, seedField (Fintype.card A) p.2, unary (variableCount number w p.1))))
    (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h

private noncomputable def labels (p : Word × Word) : Word :=
  ClassPinLabelSweepWords.iterate (SavedLabelScan.fieldWidth (Fintype.card A))
    (PinTransport.execute (Fintype.card A) k) (startSweep number w p)

private theorem labelsTime : polyTime separatePair id (labels number w k) :=
  polyTime_comp (startSweepTime number w)
    (ClassPinLabelSweepWords.iterateTime _ (edgeTime (Fintype.card A) k))

private theorem labels_exact (S : Frame.{u,0} w) (hS : arityBounded k S)
    (p : PinIndex (Fintype.card A)) :
    labels number w k (FrameEncodingSpec.frameWord number S, writePin p) =
      writeCounted ((LabelKernel.recordLabelRun (Fintype.card A) (recordOf number S) p.seed).map
        writeLabel) := by
  let R := recordOf number S
  let d := Fintype.card A
  have he : startSweep number w (FrameEncodingSpec.frameWord number S, writePin p) =
      (R.domains.length, ClassPinLabelSweepWordsSpec.canonicalContext writeLabel
        R.domains.length R.tables ((List.range R.domains.length).map
          (fun x => if p.seed.1 = x then some p.seed.2 else none))) := by
    simp [startSweep, variableCount_exact number w S, occurrences_exact number w S,
      seedSource_exact, seedField_exact, InitialLabels.dictionary_exact,
      ClassPinLabelSweepWordsSpec.canonicalContext, R, Function.comp_def]
  have hedge : ∀ x < R.domains.length, ∀ y < R.domains.length, ∀ T ∈ R.tables,
      ∀ source : Option (LabelSlots d),
      PinTransport.execute d k (unary x, unary y, writeLabel source, writeTable T) =
        writeLabel (transport d x y source T) := by
    intro x _ y _ T hT source
    obtain ⟨P, hP, rfl⟩ := List.mem_map.mp hT
    exact PinTransport.execute_exact _ x y source (by simpa using hS P hP)
      (ComponentKernel.encodedRows_budget number P (hS P hP))
  unfold labels
  rw [he, ClassPinLabelSweepWords.iterate_exact _ _ writeLabel (transport d) (encoding d) _ _ hedge,
    stages_exact R p.seed]
  rfl

end Sweep

private def present (p : Word × Word) : Bool :=
  (QueryDispatch.strip (IndexedDomains.lookup (p.2, p.1))).headD false

private theorem presentTime : polyTime separatePair decisionBit present :=
  polyTime_comp (polyTime_comp (polyTime_comp RetainedPair.swapTime IndexedDomains.lookupTime)
    QueryDispatch.stripTime) ReportBits.headTime

private theorem present_exact {d : Nat} (labels : List (Option (LabelSlots d))) (i : Nat) :
    present (writeCounted (labels.map writeLabel), unary i) = (labels[i]?).join.isSome := by
  rw [present, IndexedDomains.lookup_exact, List.getElem?_map]
  cases hi : labels[i]? with
  | none => rfl
  | some l => cases l <;> rfl

private def flattenLabels (w : Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten w)

private theorem flattenLabelsTime : polyTime id id flattenLabels :=
  polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime

private theorem flattenLabels_exact {d : Nat} (labels : List (Option (LabelSlots d))) :
    flattenLabels (writeCounted (labels.map writeLabel)) = writeList writeLabel labels := by
  rw [flattenLabels, CountedRecords.flatten_writeCounted]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, writeList, List.flatMap_def]

section Finish

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

private noncomputable def retained (p : Word × Word) : Word :=
  ScopeGraph.filterOrdinals present
    (labels number w k p, writeList unary (List.range (variableCount number w p.1)))

private theorem retainedTime : polyTime separatePair id (retained number w k) := by
  have hv := asWordTime (polyTime_comp
    (polyTime_comp firstTime (variableCountTime number w)) OrdinalRange.time)
  have harg : polyTime separatePair separatePair (fun p : Word × Word =>
      (labels number w k p, writeList unary (List.range (variableCount number w p.1)))) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      (labelsTime number w k) hv
  exact polyTime_comp harg (ScopeGraph.filterOrdinals_time presentTime)

private theorem retained_exact (S : Frame.{u,0} w) (hS : arityBounded k S)
    (p : PinIndex (Fintype.card A)) :
    retained number w k (FrameEncodingSpec.frameWord number S, writePin p) =
      writeList unary (LabelKernel.retainedPositions (Fintype.card A) (recordOf number S).domains.length
        (LabelKernel.recordLabelRun (Fintype.card A) (recordOf number S) p.seed)) := by
  rw [retained, labels_exact number w k S hS p, variableCount_exact number w S,
    ScopeGraph.filterOrdinals_written]
  simp only [present_exact, LabelKernel.retainedPositions]

private noncomputable def success (p : Word × Word) : Bool :=
  present (labels number w k p, testedField (Fintype.card A) p.2)

private theorem successTime : polyTime separatePair decisionBit (success number w k) := by
  have hp := polyTime_comp RetainedPair.secondTime (testedFieldTime (Fintype.card A))
  have harg := RetainedPair.fanout (labelsTime number w k) hp
  exact polyTime_comp harg presentTime

private noncomputable def output (p : Word × Word) : Word :=
  let kept := retained number w k p
  let vector := flattenLabels (labels number w k p)
  let projection := FrameProjection.frameWord number w k (kept, p.1)
  true :: (p.2 ++ vector ++ kept ++ projection)

private theorem outputTime : polyTime separatePair id (output number w k) := by
  have hproject := polyTime_comp (pairTime (retainedTime number w k) firstTime)
    (FrameProjection.frameWordTime number w k)
  have hvector := polyTime_comp (labelsTime number w k) flattenLabelsTime
  have h := NativePins.concatTime
    (NativePins.concatTime (NativePins.concatTime RetainedPair.secondTime hvector)
      (retainedTime number w k)) hproject
  exact polyTime_comp h truePrefixTime

private noncomputable def run (p : Word × Word) : Word :=
  RetainedPair.selectPayload (output number w k p, decisionBit (success number w k p))

private theorem runTime : polyTime separatePair id (run number w k) := by
  have h := RetainedPair.fanout (outputTime number w k) (successTime number w k)
  exact polyTime_comp h RetainedPair.selectPayloadTime

/-- Run the checked ordered propagation and serialize the successful preparation. -/
noncomputable def call (input : Word) : Word :=
  ControlSummary.replyOr [false] (((unpairWords input).map (run number w k)).getD [])

theorem time : polyTime id id (call number w k) := by
  have hr : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map (run number w k)).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (takeOption (runTime number w k))
  exact polyTime_comp (polyTime_comp TopicsUA.CSP.unpairWords_polyTime hr)
    (ControlSummary.replyOr_polyTime [false])

theorem exact_frame (S : Frame.{u,0} w) (hS : arityBounded k S)
    (pin : Pin S.D (Fintype.card A)) :
    call number w k (pairWords (FrameEncodingSpec.frameWord number S) (writePin (pinIndex number pin))) =
      writeOptional writePrepared ((preparePin S.vars S.tables pin).map (preparedRecord number S)) := by
  let R := recordOf number S
  let d := Fintype.card A
  let p := pinIndex number pin
  let stored := LabelKernel.recordLabelRun d R p.seed
  let kept := LabelKernel.retainedPositions d R.domains.length stored
  have hp : p.tested < R.domains.length := by
    have hx : pin.2.1 ∈ S.vars := by simp [Frame.vars]
    simpa [p, R, pinIndex, recordOf] using List.idxOf_lt_length_iff.mpr hx
  have hkept (i : Nat) (hi : i ∈ kept) : i < R.domains.length :=
    List.mem_range.mp (List.mem_filter.mp hi).1
  have hmem : kept.contains p.tested = (stored[p.tested]?).join.isSome := by
    simp [kept, LabelKernel.retainedPositions, hp]
  have hproject := FrameProjection.frameWord_exact number w k S hS kept hkept
  have he := LabelKernel.computePrepared_exact number S
    (fun R positions => ComponentKernel.projectFrameRecord number positions R)
    (fun U => ComponentKernel.projectFrameRecord_eq number S U) pin
  rw [← he]
  simp only [call, TopicsUA.CSP.unpairWords_pair, Option.map_some, Option.getD_some]
  change ControlSummary.replyOr [false] (run number w k
    (FrameEncodingSpec.frameWord number S, writePin p)) =
    writeOptional writePrepared (LabelKernel.computePrepared
      (fun R positions => ComponentKernel.projectFrameRecord number positions R) R p)
  have hs : success number w k (FrameEncodingSpec.frameWord number S, writePin p) =
      kept.contains p.tested := by
    rw [success, labels_exact number w k S hS p, testedField_exact, present_exact]
    exact hmem.symm
  have ho : output number w k (FrameEncodingSpec.frameWord number S, writePin p) =
      writeOptional writePrepared (some
        ⟨p, stored, kept, ComponentKernel.projectFrameRecord number kept R⟩) := by
    rw [output, retained_exact number w k S hS p, labels_exact number w k S hS p, flattenLabels_exact]
    change (true :: (writePin p ++ writeList writeLabel stored ++ writeList unary kept ++
      FrameProjection.frameWord number w k (writeList unary kept, FrameEncodingSpec.frameWord number S))) = _
    rw [hproject]
    rfl
  rw [run, hs, ho]
  change ControlSummary.replyOr [false] (RetainedPair.selectPayload
    (writeOptional writePrepared (some ⟨p, stored, kept, ComponentKernel.projectFrameRecord number kept R⟩),
      decisionBit (kept.contains p.tested))) =
    writeOptional writePrepared (if kept.contains p.tested then some
      ⟨p, stored, kept, ComponentKernel.projectFrameRecord number kept R⟩ else none)
  cases h : kept.contains p.tested <;> rfl

end Finish
end TopicsUA.CSP.ClassPinPreparationWords.NativePrepare

namespace TopicsUA.CSP.ClassPinPreparationWords.RepinIngress

open ClassPinPreparationWordsSpec
open FrameEncoding
open FrameEncodingSpec (FrameRecord writeTable writeList frameReply readCounted)
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (readSeparatePair writeCounted emit)
open TimeModelSpec (Word unary readUnary readList separatePair optionalPair pairWords unpairWords polyTime)
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private truePrefixTime readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

private def tagged {X : Type} (e : X → Word) (out : Option X) : Word :=
  frameReply (out.map e)

private def trio (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

private theorem taggedState : tagged trio = TableScan.encodeState := by
  funext p
  cases p with
  | none => rfl
  | some q => rcases q with ⟨a, b, c⟩; rfl

private theorem taggedPair : tagged separatePair = optionalPair := by
  funext p
  cases p <;> rfl

private theorem mapTime {X Y : Type} {e : X → Word} {f : Y → Word} {g : X → Y}
    (hg : polyTime e f g) : polyTime (tagged e) (tagged f) (Option.map g) := by
  apply RetainedPair.reencode id ?_ ?_ (RetainedPair.mapOptionalTime hg)
  · intro p; cases p <;> rfl
  · intro p; cases p <;> rfl

private theorem bindTime {X Y Z : Type} {a : X → Word} {b : Y → Word} {c : Z → Word}
    {f : X → Option Y} {g : Y → Option Z}
    (hf : polyTime a (tagged b) f) (hg : polyTime b (tagged c) g) :
    polyTime a (tagged c) (fun x => (f x).bind g) := by
  have hrun : polyTime (tagged b) (tagged c) (fun x => x.bind g) := by
    apply RetainedPair.reencode id (eb := (id : Word → Word)) ?_ ?_
      (RetainedPair.runOptional hg)
    · intro p; cases p <;> rfl
    · intro p; cases p <;> rfl
  exact polyTime_comp hf hrun

private theorem fanoutTime {X Y Z : Type} {e : X → Word} {a : Y → Word}
    {b : Z → Word} {f : X → Y} {g : X → Z}
    (hf : polyTime e a f) (hg : polyTime e b g) :
    polyTime e (fun p : Y × Z => separatePair (a p.1, b p.2)) (fun p => (f p, g p)) :=
  RetainedPair.reencode id (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout hf hg)

private theorem appendTime {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun x => f x ++ g x) :=
  polyTime_comp (fanoutTime hf hg) RetainedPair.concatTime

private theorem idTime : polyTime (id : Word → Word) id id :=
  PinStreams.identityTime

private theorem emptyTime : polyTime (id : Word → Word) id (fun _ => ([] : Word)) :=
  ControlSummary.boundedLookup 0 (fun _ => []) [] (fun _ _ => rfl) (fun _ => Or.inr rfl)

private theorem pinHead_pair {d : Nat} {input head tail : Word}
    (h : RepinHeader.pinHead d input = some (head, tail)) :
    ∃ value tested, head = separatePair (value, tested) := by
  unfold RepinHeader.pinHead at h
  obtain ⟨⟨saved, value⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨first, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨second, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨kept, hkeep, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨pos, rest⟩, _, e⟩ := Option.map_eq_some_iff.mp hkeep
  cases e
  obtain ⟨⟨oldValue, suffix⟩, _, e⟩ := Option.map_eq_some_iff.mp h
  cases e
  exact ⟨second.1, pos, rfl⟩

private abbrev Header := (Word × Word) × Word × Word

private def headerWire (p : Header) : Word :=
  separatePair (separatePair p.1, separatePair p.2)

private def header (d : Nat) (input : Word) : Option Header := do
  let (code, labels, rest) ← RepinHeader.read d input
  let fields ← readSeparatePair code
  pure (fields, labels, rest)

private theorem headerTime (d : Nat) : polyTime id (tagged headerWire) (header d) := by
  apply RetainedPair.reencode id (fun _ => rfl) ?_ (RepinHeader.readTime d)
  intro input
  cases h : RepinHeader.read d input with
  | none => simp [header, h, tagged, frameReply, TableScan.encodeState]
  | some p =>
    obtain ⟨code, labels, rest⟩ := p
    have hp : ∃ unused, RepinHeader.pinHead d input = some (code, unused) := by
      unfold RepinHeader.read SavedLabelScan.scanLabels SavedLabelScan.scanPrefix at h
      obtain ⟨⟨store, tail⟩, hhead, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨count, unread⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨reports, last⟩, _, e⟩ := Option.bind_eq_some_iff.mp h
      cases e
      exact ⟨tail, hhead⟩
    obtain ⟨_, hp⟩ := hp
    obtain ⟨value, tested, rfl⟩ := pinHead_pair hp
    have hs := (FrameWordScans.separatePairCodec (separatePair (value, tested)) value tested).mpr rfl
    simp [header, h, hs, tagged, headerWire, frameReply, TableScan.encodeState, TableScan.state]

private def contextFields (p : Header) : Word × Word :=
  (recordStream [p.1.1, p.1.2, p.2.1], p.2.2)

private theorem contextFieldsTime : polyTime headerWire separatePair contextFields := by
  have hf := ScopeMask.pairFirst separatePair separatePair
  have hs := ScopeMask.pairSecond separatePair separatePair
  have value := polyTime_comp hf (ScopeMask.pairFirst id id)
  have tested := polyTime_comp hf RetainedPair.secondTime
  have labels := polyTime_comp hs (ScopeMask.pairFirst id id)
  have rest := polyTime_comp hs RetainedPair.secondTime
  have pack := appendTime (polyTime_comp value RetainedPair.frameReportTime)
    (appendTime (polyTime_comp tested RetainedPair.frameReportTime)
      (polyTime_comp labels RetainedPair.frameReportTime))
  refine RetainedPair.reencode (id : Header → Header) (fun _ => rfl) ?_ (fanoutTime pack rest)
  intro p
  simp [contextFields, recordStream]

private def splitRetained (p : Header) : TableScan.ScanState :=
  RepinHeader.readTail TablePrefix.splitScope (contextFields p)

private theorem splitRetainedTime : polyTime headerWire TableScan.encodeState splitRetained :=
  polyTime_comp contextFieldsTime (RepinHeader.readTailTime TablePrefix.splitScopeTime)

private def rawInputs (p : Word × Word × Word) : Word × Word × Word :=
  (p.1, p.2.1, PinStreams.dropCount p.2.2)

private theorem rawInputsTime : polyTime trio trio rawInputs := by
  have h := RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl)
    (RetainedPair.mapRightEncoded false id some (fun _ => rfl)
      (PinStreams.dropCountTime_of_split UnaryField.splitTime))
  exact RetainedPair.reencode id (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h

private def countRecords (stream : Word) : Word :=
  QueryDispatch.strip (emit stream)

private theorem countRecordsTime : polyTime id id countRecords :=
  polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime

@[simp] private theorem countRecords_exact (ws : List Word) :
    countRecords (recordStream ws) = writeCounted ws := by
  simp [countRecords,
    QueryDispatch.strip, RetainedPair.nextArgument]

private def markOrdinals (input : Word) : Word :=
  countRecords (((SavedLabelScan.scanPrefix (fun _ => UnaryField.split) (some ([], input))).map
    (fun p => p.2.1)).getD [])

private theorem markOrdinalsTime : polyTime id id markOrdinals := by
  have hpair : polyTime id separatePair (fun w : Word => (([] : Word), w)) :=
    fanoutTime emptyTime idTime
  have tag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have hReader : polyTime separatePair optionalPair
      (fun p : Word × Word => UnaryField.split p.2) :=
    polyTime_comp (g := UnaryField.split) RetainedPair.secondTime UnaryField.splitTime
  have hScan := SavedLabelScan.scanPrefixTime (fun _ => UnaryField.split) 1
    (fun store input field tail h => by
      rw [UnaryField.split_sound h]
      simp only [List.length_append, Nat.one_mul]
      omega)
    hReader
  have hstream : polyTime trio id (fun p : Word × Word × Word => p.2.1) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) (ScopeMask.pairFirst id id)
  have hpick : polyTime TableScan.encodeState id (fun p : TableScan.ScanState =>
      (p.map (fun q => q.2.1)).getD []) := by
    apply RetainedPair.reencode id ?_ (fun _ => rfl) (RetainedPair.runOptional hstream)
    intro p
    cases p <;> rfl
  exact polyTime_comp (polyTime_comp (polyTime_comp (polyTime_comp hpair tag) hScan) hpick)
    countRecordsTime

private theorem markOrdinals_exact (xs : List Nat) :
    markOrdinals (writeList unary xs) = writeCounted (xs.map unary) := by
  have read (tail : Word) :
      readList UnaryField.split xs.length (xs.flatMap unary ++ tail) =
      some (xs.map unary, tail) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp [readList, List.append_assoc, UnaryField.split_exact, ih]
  have hs := read []
  simp only [List.append_nil] at hs
  simp [markOrdinals, SavedLabelScan.scanPrefix, writeList, readUnary_encode, hs]

private def scanKeep (d : Nat) (p : Word × Word × Word) : Option (Word × Word × Word) :=
  (RepinCap.scanCaps d (rawInputs p)).map fun q => (markOrdinals p.2.1, q.2)

private theorem scanKeepTime (d : Nat) : polyTime trio (tagged trio) (scanKeep d) := by
  have hret := polyTime_comp (polyTime_comp (ScopeMask.pairSecond id separatePair)
    (ScopeMask.pairFirst id id)) markOrdinalsTime
  have hc := polyTime_comp rawInputsTime (RepinCap.scanCapsTime d)
  have hfields : polyTime trio separatePair (Prod.snd : Word × Word × Word → Word × Word) :=
    ScopeMask.pairSecond id separatePair
  have hscan : polyTime trio (tagged separatePair)
      (fun p => (RepinCap.scanCaps d (rawInputs p)).map Prod.snd) := by
    rw [← taggedState] at hc
    apply RetainedPair.reencode id (fun _ => rfl) ?_ (polyTime_comp hc (mapTime hfields))
    intro p
    rfl
  have hpair := fanoutTime hret hscan
  have hp := polyTime_comp hpair (RetainedPair.promoteEncodedTime separatePair)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ hp
  intro p
  cases h : RepinCap.scanCaps d (rawInputs p) with
  | none => simp [scanKeep, h, tagged, frameReply, TimeModelSpec.optionalPair]
  | some q => rcases q with ⟨a,b,c⟩; simp [scanKeep, h, tagged, trio, frameReply, Function.comp_def, TimeModelSpec.optionalPair]

private def finalize (p : Word × Word × Word) : TableScan.ScanState :=
  (unpairWords p.2.2).map fun pair => (p.1, countRecords p.2.1, pair.2)

private theorem finalizeTime : polyTime trio (tagged trio) finalize := by
  have hfirst : polyTime trio id (fun p : Word × Word × Word => p.1) :=
    ScopeMask.pairFirst id separatePair
  have hmid := polyTime_comp
    (polyTime_comp (ScopeMask.pairSecond id separatePair) (ScopeMask.pairFirst id id))
    countRecordsTime
  have hlast := polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime
  have hrest := polyTime_comp hlast TopicsUA.CSP.unpairWords_polyTime
  have htable : polyTime trio (tagged id)
      (fun p : Word × Word × Word => (unpairWords p.2.2).map Prod.snd) := by
    rw [← taggedPair] at hrest
    exact polyTime_comp hrest (mapTime RetainedPair.secondTime)
  have hctx : polyTime trio id (fun p : Word × Word × Word => separatePair (p.1, countRecords p.2.1)) :=
    RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) (fanoutTime hfirst hmid)
  have hp := polyTime_comp (fanoutTime hctx htable)
    (RetainedPair.promoteEncodedTime id)
  have hresult : polyTime trio (tagged (fun p : (Word × Word) × Word =>
      separatePair (separatePair p.1, p.2)))
      (fun p => (unpairWords p.2.2).map fun q => ((p.1, countRecords p.2.1), q.2)) := by
    apply RetainedPair.reencode id (fun _ => rfl) ?_ hp
    intro p
    cases h : unpairWords p.2.2 <;> simp [h, tagged, frameReply, TimeModelSpec.optionalPair]
  have ht : polyTime (fun p : (Word × Word) × Word => separatePair (separatePair p.1, p.2))
      trio (fun p => (p.1.1, p.1.2, p.2)) := by
    have hf := ScopeMask.pairFirst separatePair id
    have a := polyTime_comp hf (ScopeMask.pairFirst id id)
    have b := polyTime_comp hf RetainedPair.secondTime
    have c := ScopeMask.pairSecond separatePair id
    exact fanoutTime a (fanoutTime b c)
  apply RetainedPair.reencode id (fun _ => rfl) ?_ (polyTime_comp hresult (mapTime ht))
  intro p
  simp [finalize, Function.comp_def, Option.map_map]

/-- Stage the original retained ordinals, caps, and unchanged projected
occurrences for the native repin table renderer. -/
def stage (d : Nat) (input : Word) : TableScan.ScanState := do
  let h ← header d input
  let fields ← splitRetained h
  let caps ← scanKeep d fields
  finalize caps

theorem stageTime (d : Nat) : polyTime id TableScan.encodeState (stage d) := by
  have hsplit := splitRetainedTime
  rw [← taggedState] at hsplit ⊢
  exact bindTime (headerTime d) (bindTime hsplit (bindTime (scanKeepTime d) finalizeTime))

private theorem header_exact {d : Nat} (saved : PreparedRecord d) (value : Nat) :
    header d (pairWords (writePrepared saved) (unary value)) =
      some ((unary value, unary saved.pin.tested),
        recordStream (saved.labels.map writeLabel),
        writePositionList saved.retained ++ FrameEncodingSpec.writeRecord saved.projection) := by
  have pair := (FrameWordScans.separatePairCodec
    (separatePair (unary value, unary saved.pin.tested)) (unary value) (unary saved.pin.tested)).mpr rfl
  simp [header, RepinHeader.read_exact, pair]

private theorem retainedSplit_exact (positions : List Nat) (tail : Word) :
    TablePrefix.splitScope (writePositionList positions ++ tail) =
      some (writePositionList positions, tail) := by
  have input : readCounted readUnary (writeList unary positions ++ tail) = some (positions, tail) :=
    (readValues_exact positions _ _).mpr rfl
  simp only [TablePrefix.splitScope, writePositionList, input, Option.map_some]

theorem stage_exact {d : Nat} (saved : PreparedRecord d) (value : Nat) (hv : value < d)
    (hlen : saved.retained.length = saved.projection.domains.length)
    (hfits : ∀ domain ∈ saved.projection.domains, domain.length ≤ d ∧ ∀ a ∈ domain, a < d) :
    stage d (pairWords (writePrepared saved) (unary value)) =
      some (writeCounted (saved.retained.map unary),
        writeCounted ((SavedRepin.savedCaps saved value).map (writeList unary)),
        writeList writeTable saved.projection.tables) := by
  let positions := saved.retained
  let domains := saved.projection.domains
  let tables := writeList writeTable saved.projection.tables
  let vars := positions.zip domains
  have idx : vars.map Prod.fst = positions := List.map_fst_zip hlen.le
  have ds : vars.map Prod.snd = domains := List.map_snd_zip hlen.ge
  have fmt : vars.flatMap (writeList unary ∘ Prod.snd) = domains.flatMap (writeList unary) := by
    simpa [List.flatMap_map, Function.comp_def] using congrArg (List.flatMap (writeList unary)) ds
  have fit : ∀ v ∈ vars, v.2.length ≤ d ∧ ∀ a ∈ v.2, a < d :=
    fun v hv => hfits v.2 (List.of_mem_zip hv).2
  have scan := RepinCap.scanCaps_exact value saved.pin.tested hv saved.labels vars fit [] tables
  rw [idx, fmt, List.append_nil] at scan
  have caps_eq :
      vars.map (fun p => writeList unary
        (RepinCap.cap d (decide (saved.pin.tested = p.1)) value (saved.labels[saved.pin.tested]?).join
          (saved.labels[p.1]?).join p.2)) =
      (SavedRepin.savedCaps saved value).map (writeList unary) := by
    unfold SavedRepin.savedCaps
    rw [List.map_map]
    apply List.map_congr_left
    intro q _
    simp only [RepinCap.cap, Function.comp_apply]
    have hs : RepinCap.slot d = LabelKernel.slotLabel d := rfl
    simp [hs]
  rw [caps_eq] at scan
  unfold stage
  rw [header_exact]
  have split : splitRetained
      ((unary value, unary saved.pin.tested), recordStream (saved.labels.map writeLabel),
        writePositionList positions ++ FrameEncodingSpec.writeRecord saved.projection) =
      some (RepinCap.context value saved.pin.tested saved.labels, writePositionList positions,
        FrameEncodingSpec.writeRecord saved.projection) := by
    simp [splitRetained, RepinHeader.readTail, contextFields, RepinCap.context, retainedSplit_exact]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [split]
  simp only [Option.bind_some, scanKeep, rawInputs]
  have drop : PinStreams.dropCount (FrameEncodingSpec.writeRecord saved.projection) =
      domains.flatMap (writeList unary) ++ tables := by
    change PinStreams.dropCount ((unary domains.length ++ domains.flatMap (writeList unary)) ++ tables) = _
    rw [List.append_assoc, PinStreams.dropCount_exact]
  rw [drop, scan]
  simp [finalize, writePositionList, markOrdinals_exact, TopicsUA.CSP.unpairWords_pair, tables, positions]

end TopicsUA.CSP.ClassPinPreparationWords.RepinIngress

namespace TopicsUA.CSP.ClassPinPreparationWords.RepinFinish

open FrameEncoding
open FrameEncodingSpec (TableRecord FrameRecord writeTable writeList)
open ClassPinPreparationWordsSpec (RepinResult writeOptional writeRepin)
open FrameWordScans (polyTime_comp)
open FrameWordScansSpec (writeCounted)
open TimeModelSpec (Word unary decisionBit pairWords unpairWords separatePair optionalPair polyTime)
open private truePrefixTime readTable_exact readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private scan scanTime renderWord_arguments renderFields renderWord
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ClassPinRepinTableWords

universe u

set_option backward.isDefEq.respectTransparency false

private abbrev Triple := Word × Word × Word
private def triple (p : Triple) : Word := separatePair (p.1, separatePair p.2)

private theorem pairOf {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e separatePair (fun p => (f p, g p)) :=
  RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hf hg

private theorem combine {X : Type} {e : X → Word} {f g : X → Word}
    {h : Word × Word → Word} (hf : polyTime e id f) (hg : polyTime e id g)
    (hh : polyTime separatePair id h) : polyTime e id (fun p => h (f p, g p)) :=
  polyTime_comp (pairOf hf hg) hh

private theorem appendOf {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) : polyTime e id (fun p => f p ++ g p) :=
  combine hf hg RetainedPair.concatTime

private theorem encodedPair {X : Type} {e : X → Word} {f g : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) :
    polyTime e id (fun p => separatePair (f p, g p)) :=
  RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) (pairOf hf hg)

private theorem firstTime : polyTime triple id (fun p => p.1) :=
  ScopeMask.pairFirst id separatePair

private theorem rightTime : polyTime triple separatePair (fun p => p.2) :=
  ScopeMask.pairSecond id separatePair

private theorem middleTime : polyTime triple id (fun p => p.2.1) :=
  polyTime_comp rightTime (ScopeMask.pairFirst id id)

private theorem lastTime : polyTime triple id (fun p => p.2.2) :=
  polyTime_comp rightTime RetainedPair.secondTime

private theorem makeTriple {X : Type} {e : X → Word} {f g h : X → Word}
    (hf : polyTime e id f) (hg : polyTime e id g) (hh : polyTime e id h) :
    polyTime e triple (fun p => (f p, g p, h p)) :=
  RetainedPair.reencode id (fun _ => rfl) (fun _ => rfl) (encodedPair hf (encodedPair hg hh))

private theorem fixed (w : Word) : polyTime id id (fun _ : Word => w) :=
  ControlSummary.boundedLookup 0 (fun _ => w) w (fun _ _ => rfl) (fun _ => by
    by_cases h : w = [] <;> simp [h])

private theorem fixInput {X : Type} (e : X → Word) (w : Word) :
    polyTime e id (fun _ : X => w) :=
  RetainedPair.reencode e (fun _ => rfl) (fun _ => rfl) (fixed w)

private def fromOptional {X : Type} (f : X → Word) (o : Option X) : Word :=
  (o.map f).getD []

private theorem fromOptionalTime {X : Type} {e : X → Word} {f : X → Word}
    (hf : polyTime e id f) :
    polyTime (fun o : Option X => FrameEncodingSpec.frameReply (o.map e)) id (fromOptional f) :=
  RetainedPair.reencode id (fun o => by cases o <;> rfl) (fun _ => rfl)
    (RetainedPair.runOptional (eb := id) hf)

private theorem runPairOptional {f : Word × Word → Word} (hf : polyTime separatePair id f) :
    polyTime optionalPair id (fromOptional f) :=
  RetainedPair.reencode id (fun o => by cases o <;> rfl) (fun _ => rfl) (fromOptionalTime hf)

private def flattenMarked (w : Word) : Word := QueryDispatch.strip (CountedRecords.flatten w)

private theorem flattenMarkedTime : polyTime id id flattenMarked :=
  polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime

private theorem flattenMarked_exact {X : Type} (put : X → Word) (xs : List X) :
    flattenMarked (writeCounted (xs.map put)) = writeList put xs := by
  rw [flattenMarked, CountedRecords.flatten_writeCounted]
  simp [writeList, List.flatMap_def, QueryDispatch.strip, RetainedPair.nextArgument]

private def prependDomain (p : Word × Word) : Word :=
  fromOptional (fun t : Triple => true :: t.2.1 ++ t.1 ++ t.2.2)
    (RepinHeader.readTail UnaryField.split p)

private theorem prependDomainTime : polyTime separatePair id prependDomain := by
  have h : polyTime triple id (fun t : Triple => true :: t.2.1 ++ t.1 ++ t.2.2) :=
    polyTime_comp (appendOf (appendOf middleTime firstTime) lastTime) truePrefixTime
  have hrun : polyTime TableScan.encodeState id
      (fromOptional (fun t : Triple => true :: t.2.1 ++ t.1 ++ t.2.2)) :=
    RetainedPair.reencode id (fun o => by cases o <;> rfl) (fun _ => rfl) (fromOptionalTime h)
  exact polyTime_comp (RepinHeader.readTailTime UnaryField.splitTime) hrun

private theorem prependDomain_exact (retained : List Nat) (caps : List (List Nat)) :
    prependDomain (writeList unary retained, writeList (writeList unary) caps) =
      writeList (writeList unary) (retained :: caps) := by
  have h : UnaryField.split (writeList (writeList unary) caps) =
      some (unary caps.length, caps.flatMap (writeList unary)) := UnaryField.split_exact _ _
  rw [prependDomain, RepinHeader.readTail, h]
  change true :: unary caps.length ++ writeList unary retained ++ caps.flatMap (writeList unary) = _
  simp [writeList, unary, List.replicate_succ, List.append_assoc]

private def tablePair (k budget : Nat) (p : Triple) : Word × Word :=
  (scan (RepinTables.readKey k) (p.1, p.2.2), scan (RepinTables.readRaw k budget) p.2)

private theorem tablePairTime (k budget : Nat) : polyTime triple separatePair (tablePair k budget) := by
  have harg : polyTime triple separatePair (fun p : Triple => (p.1, p.2.2)) :=
    pairOf firstTime lastTime
  obtain ⟨c, hc⟩ := RepinTables.readRaw_bound k budget
  have hkey := polyTime_comp harg
    (scanTime _ (k + 2) (RepinTables.readKeyTime k) (RepinTables.readKey_bound k))
  have hraw := polyTime_comp rightTime (scanTime _ c (RepinTables.readRawTime k budget) hc)
  exact pairOf hkey hraw

private theorem tablePair_exact (k budget : Nat) (retained : List Nat) (caps : List (List Nat))
    (tables : List TableRecord)
    (hcap : ∀ cap ∈ caps, (writeList unary cap).length ≤ budget)
    (htables : ∀ T ∈ tables, T.scope.Pairwise (· < ·) ∧ T.scope.length ≤ k ∧
      (∀ i ∈ T.scope, i < retained.length ∧ i < caps.length) ∧
      (writeList (writeList unary) T.rows).length ≤ budget) :
    tablePair k budget (writeCounted (retained.map unary), writeCounted (caps.map (writeList unary)),
        writeList writeTable tables) =
      (writeList writeTable (tables.map (ClassPinRepinTableWordsSpec.keyTable retained)),
        writeList writeTable (tables.map (ClassPinRepinTableWordsSpec.rawTable caps))) := by
  have h := RepinTables.render_exact k budget retained caps tables hcap htables
  rw [RepinTables.render, renderWord_arguments] at h
  unfold renderFields at h
  have hread (p : Word × Word) : FrameWordScansSpec.readSeparatePair (separatePair p) = some p :=
    (FrameWordScans.separatePairCodec _ _ _).mpr rfl
  have dec := congrArg FrameWordScansSpec.readSeparatePair h
  rw [hread, hread] at dec
  exact Option.some.inj dec

private def keyFrame (p : Triple) : Word :=
  prependDomain (flattenMarked p.1, p.2.1) ++ p.2.2

private theorem keyFrameTime : polyTime triple id keyFrame := by
  have hleft := polyTime_comp firstTime flattenMarkedTime
  have hhead := combine hleft middleTime prependDomainTime
  exact appendOf hhead lastTime

private def inputs (k budget : Nat) (p : Triple) : Triple :=
  let (key, raw) := tablePair k budget p
  (keyFrame (p.1, flattenMarked p.2.1, key), flattenMarked p.2.1, raw)

private theorem inputsTime (k budget : Nat) : polyTime triple triple (inputs k budget) := by
  have hc := polyTime_comp middleTime flattenMarkedTime
  have hp := tablePairTime k budget
  have hk := polyTime_comp hp (ScopeMask.pairFirst id id)
  have hr := polyTime_comp hp RetainedPair.secondTime
  have hkey := polyTime_comp (makeTriple firstTime hc hk) keyFrameTime
  exact makeTriple hkey hc hr

private theorem inputs_exact (k budget : Nat) (retained : List Nat) (caps : List (List Nat))
    (tables : List TableRecord)
    (hcap : ∀ cap ∈ caps, (writeList unary cap).length ≤ budget)
    (htables : ∀ T ∈ tables, T.scope.Pairwise (· < ·) ∧ T.scope.length ≤ k ∧
      (∀ i ∈ T.scope, i < retained.length ∧ i < caps.length) ∧
      (writeList (writeList unary) T.rows).length ≤ budget) :
    inputs k budget (writeCounted (retained.map unary), writeCounted (caps.map (writeList unary)),
        writeList writeTable tables) =
      (FrameEncodingSpec.writeRecord ⟨retained :: caps, tables.map (ClassPinRepinTableWordsSpec.keyTable retained)⟩,
        writeList (writeList unary) caps,
        writeList writeTable (tables.map (ClassPinRepinTableWordsSpec.rawTable caps))) := by
  rw [inputs, tablePair_exact k budget retained caps tables hcap htables]
  simp only [keyFrame, flattenMarked_exact, prependDomain_exact, FrameEncodingSpec.writeRecord]

private def rejectionBit (b : Bool) : Word := if b then [] else [true]

private theorem rejectionBitTime : polyTime decisionBit id rejectionBit := by
  let f (w : Word) := if w = [false] then [true] else []
  have h : polyTime id id f :=
    ControlSummary.boundedLookup 1 f [] (by intro w hw; simp [f, show w ≠ [false] by
      intro e; simp [e] at hw]) (by intro w; simp [f])
  exact RetainedPair.reencode decisionBit (fun _ => rfl) (by intro b; cases b <;> rfl) h

private def allReports (report : Word × Word → Word) (reader : NativePins.Reader)
    (input : Word) : Word :=
  [!(NativePins.scan reader report ([], input)).headD false]

private theorem allReportsTime {report : Word × Word → Word} {reader : NativePins.Reader}
    (hReader : polyTime id optionalPair reader) (hbound : NativePins.preserveSuffix reader)
    (hReport : polyTime separatePair id report) : polyTime id id (allReports report reader) := by
  let negate (w : Word) := if w = [true] then [false] else [true]
  have hneg : polyTime id id negate := ControlSummary.boundedLookup 1 negate [true]
    (by intro w hw; simp [negate, show w ≠ [true] by intro e; simp [e] at hw])
    (by intro w; simp [negate]; split <;> simp)
  have hb : polyTime decisionBit id (fun b => [!b]) :=
    RetainedPair.reencode decisionBit (fun _ => rfl) (by intro b; cases b <;> rfl) hneg
  exact polyTime_comp
    (polyTime_comp (pairOf (fixed []) PinStreams.identityTime)
      (NativePins.scanTime hReader hbound hReport))
    (polyTime_comp ReportBits.headTime hb)

private theorem allReports_exact {X : Type} (put : X → Word) (reader : NativePins.Reader)
    (hread : ∀ x tail, reader (put x ++ tail) = some (put x, tail))
    (report : Word × Word → Word) (test : X → Bool) (values : List X)
    (hreport : ∀ x, report ([], put x) = rejectionBit (test x)) :
    allReports report reader (writeList put values) = [values.all test] := by
  rw [allReports, NativePins.scan_exact reader report put put hread]
  congr 1
  induction values with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, hreport]
    cases h : test x with
    | false => simp [h, rejectionBit]
    | true => simpa [h, rejectionBit] using ih

private theorem domainPrefix_exact (xs : List Nat) (tail : Word) :
    TablePrefix.splitScope (writeList unary xs ++ tail) = some (writeList unary xs, tail) := by
  simp [TablePrefix.splitScope, (readValues_exact xs _ _).mpr rfl]

private theorem tablePrefix_exact (T : TableRecord) (tail : Word) :
    TablePrefix.split (writeTable T ++ tail) = some (writeTable T, tail) := by
  simp [TablePrefix.split, readTable_exact.mpr (show writeTable T ++ tail = _ from rfl)]

private theorem domainPrefix_suffix : NativePins.preserveSuffix TablePrefix.splitScope := by
  intro w field tail hr
  obtain ⟨⟨xs, rest⟩, hread, hp⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have he := (readValues_exact xs w rest).mp hread
  rw [he, List.length_append]
  omega

private theorem tablePrefix_suffix : NativePins.preserveSuffix TablePrefix.split := by
  intro w field tail hr
  obtain ⟨⟨T, rest⟩, hread, hp⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  rw [readTable_exact.mp hread, List.length_append]
  omega

private abbrev isRowPresent (p : Word × Word) : Word := rejectionBit (p.2.headD false)

private theorem isRowPresentTime : polyTime separatePair id isRowPresent :=
  polyTime_comp (polyTime_comp RetainedPair.secondTime ReportBits.headTime) rejectionBitTime

private def rowReport (p : Word × Word) : Word :=
  fromOptional isRowPresent (TablePrefix.splitScope p.2)

private theorem rowReportTime : polyTime separatePair id rowReport := by
  have hs := polyTime_comp RetainedPair.secondTime TablePrefix.splitScopeTime
  exact polyTime_comp hs (runPairOptional isRowPresentTime)

private theorem rowReport_exact (T : TableRecord) :
    rowReport ([], writeTable T) = rejectionBit (!T.rows.isEmpty) := by
  unfold rowReport
  rw [FrameEncodingSpec.writeTable, domainPrefix_exact]
  change rejectionBit ((writeList (writeList unary) T.rows).headD false) = _
  cases T.rows <;> rfl

private def rowStatus : Word → Word := allReports rowReport TablePrefix.split

private theorem rowStatusTime : polyTime id id rowStatus :=
  allReportsTime TablePrefix.splitTime tablePrefix_suffix rowReportTime

private theorem rowStatus_exact (tables : List TableRecord) :
    rowStatus (writeList writeTable tables) = [tables.all (fun T => !T.rows.isEmpty)] :=
  allReports_exact writeTable TablePrefix.split tablePrefix_exact rowReport _ tables rowReport_exact

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}

private def closureReport (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (p : Word × Word) : Word :=
  rejectionBit (CapClosureKernel.closureWord number w p.2)

private theorem closureReportTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime separatePair id (closureReport number w) := by
  let r := CapClosureKernel.closureRoutine number w
  have h : polyTime id decisionBit (CapClosureKernel.closureWord number w) :=
    ⟨r.code, ⟨r.finiteAlphabet⟩⟩
  have hh := polyTime_comp RetainedPair.secondTime h
  exact polyTime_comp hh rejectionBitTime

private def closureStatus (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    Word → Word :=
  allReports (closureReport number w) TablePrefix.splitScope

private theorem closureStatusTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime id id (closureStatus number w) :=
  allReportsTime TablePrefix.splitScopeTime domainPrefix_suffix (closureReportTime number w)

private theorem closureStatus_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (caps : List (List Nat)) :
    closureStatus number w (writeList (writeList unary) caps) =
      [caps.all (fun cap => decide (FiniteDecisionSpec.Frame.operationClosed (w := w)
        (RepinKernel.decodeCap number cap)))] :=
  allReports_exact (writeList unary) TablePrefix.splitScope domainPrefix_exact
    (closureReport number w) _ caps (fun x => by
      simp [closureReport, CapClosureKernel.closureWord_exact])

private def decodeSingleton : Word → Word
  | [true, capsPresent, rowsPresent] => [true, capsPresent && rowsPresent]
  | _ => [false]

private theorem decodeSingletonTime : polyTime id id decodeSingleton := by
  apply ControlSummary.boundedLookup 3 decodeSingleton [false]
  · rintro (_ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tls⟩⟩⟩⟩) h <;> simp_all [decodeSingleton]
  · rintro (_ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, tls⟩⟩⟩⟩) <;>
      (try cases b) <;> simp [decodeSingleton]

private def singletonBits (p : Triple) : Word :=
  decodeSingleton (CapSummary.capStatus p.2.1 ++ rowStatus p.2.2)

private theorem singletonBitsTime : polyTime triple id singletonBits := by
  let r := CapSummary.routine
  have hCaps : polyTime id id CapSummary.capStatus := ⟨r.code, ⟨r.finiteAlphabet⟩⟩
  exact polyTime_comp
    (appendOf (polyTime_comp middleTime hCaps) (polyTime_comp lastTime rowStatusTime))
    decodeSingletonTime

private def rawBits (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (p : Triple) : Word :=
  RetainedPair.selectPayload (true :: p.2.1 ++ p.2.2, closureStatus number w p.2.1)

private theorem rawBitsTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime triple id (rawBits number w) :=
  combine (polyTime_comp (appendOf middleTime lastTime) truePrefixTime)
    (polyTime_comp middleTime (closureStatusTime number w)) RetainedPair.selectPayloadTime

private def assemble (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (p : Triple) : Word :=
  pairWords p.1 (singletonBits p ++ rawBits number w p)

private theorem assembleTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) :
    polyTime triple id (assemble number w) :=
  combine firstTime (appendOf singletonBitsTime (rawBitsTime number w)) TopicsUA.CSP.pairWords_polyTime

/-- Complete the two repin table streams with their domains and local answers. -/
noncomputable def finish (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k budget : Nat) (input : TableScan.ScanState) : Word :=
  ControlSummary.replyOr [false]
    (fromOptional (fun p => true :: assemble number w (inputs k budget p)) input)

theorem finishTime (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k budget : Nat) : polyTime TableScan.encodeState id (finish number w k budget) := by
  have h := fromOptionalTime (polyTime_comp
    (polyTime_comp (inputsTime k budget) (assembleTime number w)) truePrefixTime)
  have hrun : polyTime TableScan.encodeState id
      (fromOptional (fun p => true :: assemble number w (inputs k budget p))) :=
    RetainedPair.reencode id (fun o => by cases o <;> rfl) (fun _ => rfl) h
  exact polyTime_comp hrun (ControlSummary.replyOr_polyTime [false])

private theorem keyTable_eq (retained : List Nat) (T : TableRecord) :
    ClassPinRepinTableWordsSpec.keyTable retained T = SavedRepin.ambientKeyTable retained T := rfl

private theorem rawTable_eq (caps : List (List Nat)) (T : TableRecord) :
    ClassPinRepinTableWordsSpec.rawTable caps T = RepinKernel.cappedOccurrence caps T := by
  simp only [ClassPinRepinTableWordsSpec.rawTable, RepinKernel.cappedOccurrence]
  congr 1
  apply List.filter_congr
  intro row _
  unfold ClassPinRepinTableWordsSpec.rowFits
  rw [← RepinKernel.rowPasses_localCaps]
  unfold RepinKernel.rowPasses RepinKernel.localCaps
  rw [Bool.beq_comm, ← List.zip_swap _ row, List.all_map]
  rfl

private theorem all_cappedRows (caps : List (List Nat)) (tables : List TableRecord) :
    (tables.map (RepinKernel.cappedOccurrence caps)).all (fun T => !T.rows.isEmpty) =
      tables.all (fun T => T.rows.any (RepinKernel.rowAllowed caps T)) := by
  simp only [List.all_map, Function.comp_def, RepinKernel.cappedOccurrence]
  apply List.all_congr rfl
  intro T
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

private theorem assemble_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (retained : List Nat) (caps : List (List Nat)) (tables : List TableRecord) :
    assemble number w
      (FrameEncodingSpec.writeRecord ⟨retained :: caps, tables.map (SavedRepin.ambientKeyTable retained)⟩,
        writeList (writeList unary) caps,
        writeList writeTable (tables.map (RepinKernel.cappedOccurrence caps))) =
      writeRepin ⟨⟨retained :: caps, tables.map (SavedRepin.ambientKeyTable retained)⟩,
        RepinKernel.evalSingleton caps tables, RepinKernel.computeRaw number w caps tables⟩ := by
  simp only [assemble, writeRepin, singletonBits, rawBits, CapSummary.capStatus_exact,
    rowStatus_exact, all_cappedRows, closureStatus_exact, RepinKernel.evalSingleton,
    RepinKernel.computeRaw]
  generalize caps.all (fun cap => decide (cap.length ≤ 1)) = singleton
  generalize caps.all (fun cap => decide (FiniteDecisionSpec.Frame.operationClosed (w := w)
    (RepinKernel.decodeCap number cap))) = closed
  cases singleton <;> cases closed <;>
    simp [decodeSingleton, RetainedPair.selectPayload, writeOptional, FrameEncodingSpec.writeRecord]

theorem finish_exact (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A)
    (k budget : Nat) (retained : List Nat) (caps : List (List Nat)) (tables : List TableRecord)
    (hcap : ∀ cap ∈ caps, (writeList unary cap).length ≤ budget)
    (htables : ∀ T ∈ tables, T.scope.Pairwise (· < ·) ∧ T.scope.length ≤ k ∧
      (∀ i ∈ T.scope, i < retained.length ∧ i < caps.length) ∧
      (writeList (writeList unary) T.rows).length ≤ budget) :
    finish number w k budget
      (some (writeCounted (retained.map unary), writeCounted (caps.map (writeList unary)),
        writeList writeTable tables)) =
      writeOptional writeRepin (some ⟨⟨retained :: caps, tables.map (SavedRepin.ambientKeyTable retained)⟩,
        RepinKernel.evalSingleton caps tables, RepinKernel.computeRaw number w caps tables⟩) := by
  simp only [finish, fromOptional, Option.map_some, Option.getD_some, ControlSummary.replyOr,
    List.isEmpty_cons, Bool.false_eq_true, ite_false, writeOptional,
    inputs_exact k budget retained caps tables hcap htables]
  rw [show ClassPinRepinTableWordsSpec.keyTable retained = SavedRepin.ambientKeyTable retained
      from funext (keyTable_eq retained),
    show ClassPinRepinTableWordsSpec.rawTable caps = RepinKernel.cappedOccurrence caps
      from funext (rawTable_eq caps)]
  exact congrArg (List.cons true) (assemble_exact number w retained caps tables)

end TopicsUA.CSP.ClassPinPreparationWords.RepinFinish

namespace TopicsUA.CSP.ClassPinPreparationWords

open ClassPinPreparationWordsSpec
open FiniteDecisionSpec IrreducibilityQueriesSpec
open TimeModelSpec (Word pairWords unary polyTime)
universe u

section AssembleRepin

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat}
variable (number : A ≃ Fin (Fintype.card A)) (w : (Fin m → A) → A) (k : Nat)

/-- Read the saved labels and caps, then render the key and the local query. -/
noncomputable def nativeRepin (input : Word) : Word :=
  RepinFinish.finish number w k (SavedRepin.tableBudget (Fintype.card A) k)
    (RepinIngress.stage (Fintype.card A) input)

theorem nativeRepin_time : polyTime id id (nativeRepin number w k) :=
  FrameWordScans.polyTime_comp (RepinIngress.stageTime (Fintype.card A))
    (RepinFinish.finishTime number w k (SavedRepin.tableBudget (Fintype.card A) k))

theorem nativeRepin_exact (S : Frame.{u,0} w) (hS : arityBounded k S)
    (p : Pin S.D (Fintype.card A)) (r : FailedPin S.D (Fintype.card A))
    (hp : preparePin S.vars S.tables p = some r) (a : S.D r.tested.val) :
    nativeRepin number w k
        (pairWords (writePrepared (preparedRecord number S r)) (unary (number a.val).val)) =
      writeOptional writeRepin (some (repinResult number S r a)) := by
  let saved := preparedRecord number S r
  let caps := SavedRepin.savedCaps saved (number a.val).val
  let budget := SavedRepin.tableBudget (Fintype.card A) k
  have hs := RepinIngress.stage_exact saved (number a.val).val (number a.val).isLt
    (SavedRepin.preparedRetained_length number S r) (SavedRepin.preparedDomains_fit number S r)
  obtain ⟨hc, ht⟩ := SavedRepin.renderingBounds number S hS p r hp a
  have hf := RepinFinish.finish_exact number w k budget saved.retained caps saved.projection.tables hc ht
  unfold nativeRepin
  rw [hs, hf]
  exact congrArg (fun result => writeOptional writeRepin (some result))
    (SavedRepin.computeRepin_exact number S r a)

end AssembleRepin

set_option maxHeartbeats 600000 in
theorem preparationWords : ClassPinPreparationWordsSpec.PreparationWordsStatement.{u} := by
  intro A _ _ m w number k
  let ops : Operations := {
    roots := ClassPinScopeReachWords.componentRootsWord
    component := nativeComponent number w k
    pins := NativePins.call number w
    prepare := NativePrepare.call number w k
    repin := nativeRepin number w k
  }
  have roots : polyTime id id ops.roots := ClassPinScopeReachWords.componentRootsWord_time
  have component : polyTime id id ops.component := nativeComponent_time number w k
  have pins : polyTime id id ops.pins := NativePins.time number w
  have prepare : polyTime id id ops.prepare := NativePrepare.time number w k
  have repin : polyTime id id ops.repin := nativeRepin_time number w k
  refine ⟨ops, ?_, polynomialSize_of_polyTime ops roots component pins prepare repin,
    nativeTime_of_polyTime ops roots component pins prepare repin⟩
  intro S hS
  dsimp only [ops]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ClassPinScopeReachWords.componentRootsWord_exact number S
  · exact nativeComponent_exact number w k S hS
  · exact NativePins.exact_frame number S
  · intro p _
    exact NativePrepare.exact_frame number w k S hS p
  · intro p _
    exact nativeRepin_exact number w k S hS p

end TopicsUA.CSP.ClassPinPreparationWords
