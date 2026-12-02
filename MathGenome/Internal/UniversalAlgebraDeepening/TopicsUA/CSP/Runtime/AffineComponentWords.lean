import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineComponentWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec TimeModelSpec FrameEncodingSpec FiniteDecisionSpec
open Affine

universe u

section WordCorrectness

open private readUnary_exact splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readCounted_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

theorem readRoot_exact {r : Root} {input rest : Word} :
    readRoot input = some (r, rest) ↔ input = writeRoot r ++ rest := by
  obtain ⟨i, a⟩ := r
  unfold readRoot writeRoot
  constructor
  · intro h
    obtain ⟨⟨j, tail⟩, hj, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨b, suffix⟩, hb, hp⟩ := Option.bind_eq_some_iff.mp h
    cases hp
    rw [readUnary_exact.mp hj, readUnary_exact.mp hb, List.append_assoc]
  · rintro rfl
    rw [List.append_assoc, readUnary_exact.mpr rfl]
    change (readUnary (unary a ++ rest)).bind (fun (b, suffix) => some ((i, b), suffix)) =
      some ((i, a), rest)
    rw [readUnary_exact.mpr rfl]
    rfl

theorem readMask_exact (mask : List (List Bool)) (input rest : Word) :
    readMask input = some (mask, rest) ↔ input = writeMask mask ++ rest := by
  unfold readMask writeMask
  apply readCounted_exact
  intro w bits tail
  constructor
  · intro h
    obtain ⟨⟨n, suffix⟩, hunary, hbits⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := splitPrefix_exact.mp hbits
    rw [readUnary_exact.mp hunary, List.append_assoc]
  · rintro rfl
    rw [List.append_assoc]
    change (readUnary (unary bits.length ++ (bits ++ tail))).bind
      (fun (n, rest) => splitPrefix n rest) = some (bits, tail)
    rw [readUnary_exact.mpr rfl]
    exact splitPrefix_exact.mpr ⟨rfl, rfl⟩

theorem wordCorrect_of_records (hs : ScopeRecordCorrectStatement.{u})
    (hv : ValueRecordCorrectStatement.{u}) : WordCorrectStatement.{u} := by
  intro A _ _ m w number S
  have hvalue := hv number S
  have hf : readRecord (frameWord number S) = some (recordOf number S) :=
    FrameEncoding.recordRoundTrip.1 _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro root
    have hroot : readUnary (unary (S.vars.idxOf root)) = some (S.vars.idxOf root, []) :=
      readUnary_exact.mpr (List.append_nil _).symm
    have hscope := (hs number S root).2
    change retainedWord (pairWords (frameWord number S) (unary (S.vars.idxOf root))) = _
    change frameReply (do
      let (frame, query) ← unpairWords (pairWords (frameWord number S) (unary (S.vars.idxOf root)))
      let (ordinal, []) ← readUnary query | none
      let R ← readRecord frame
      let (kept, C) ← retainedRecord R ordinal
      pure (pairWords (writeRecord C) (writeList unary kept))) = _
    cases h : LearningSpec.uses S.tables root <;>
      simp [unpairWords_pair, hroot, hf, hscope, h, frameReply]
    rfl
  · simpa [linkedWord, AffineComponentWordsSpec.linkedWord, hf] using
      congrArg decisionBit hvalue.2.1
  · simpa [rootsWord, AffineComponentWordsSpec.rootsWord, hf] using
      congrArg (fun rs => frameReply (some (writeList writeRoot rs))) hvalue.1
  · intro U root
    have hroot := readRoot_exact.mpr (rfl : writeRoot (encodeRoot number S root) ++
      writeMask (orderedMask S U) = _)
    have hmask : readMask (writeMask (orderedMask S U)) = some (orderedMask S U, []) :=
      (readMask_exact _ _ _).mpr (List.append_nil _).symm
    have hc := hvalue.2.2.2 U root
    change capsWord (pairWords (frameWord number S)
      (writeRoot (encodeRoot number S root) ++ writeMask (orderedMask S U))) = _
    simp [capsWord, AffineComponentWordsSpec.capsWord, hroot, hmask, hf, hc]

end WordCorrectness

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec

/-- List scanning and the finite-set rounds have identical visited sets. -/
theorem reachList_toFinset {X : Type} [DecidableEq X]
    (vertices : List X) (edge : X → X → Bool) (root : X) (rounds : Nat) :
    (reachRounds vertices edge root rounds).toFinset =
      LinkedComponentsSpec.reachRounds vertices.toFinset edge root rounds := by
  induction rounds with
  | zero => simp [AffineComponentWordsSpec.reachRounds, LinkedComponentsSpec.reachRounds]
  | succ rounds ih =>
    ext a
    simp only [AffineComponentWordsSpec.reachRounds, LinkedComponentsSpec.reachRounds, LinkedComponentsSpec.reachRound,
      List.mem_toFinset, List.mem_filter, Finset.mem_filter, Bool.or_eq_true, List.any_eq_true,
      Bool.and_eq_true, List.contains_iff_mem, ← ih]

open private TopicsUA.CSP.LinkedComponents.reachRoundsScan_set from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents in
/-- The sequential scan has the same visited set as the costed finite-set scan. -/
theorem reachList_toFinset_scan {X : Type} [DecidableEq X]
    (vertices : List X) (edge : X → X → LinkedComponentsSpec.Scan)
    (root : X) (rounds : Nat) :
    (reachRounds vertices (fun a b => (edge a b).1) root rounds).toFinset =
      (LinkedComponentsSpec.reachRoundsScan vertices.toFinset edge root rounds).1 := by
  rw [TopicsUA.CSP.LinkedComponents.reachRoundsScan_set, reachList_toFinset]

/-- Each successor visited list is a sublist of the original vertex enumeration. -/
theorem reachRounds_succ_sublist {X : Type} [DecidableEq X]
    (vertices : List X) (edge : X → X → Bool) (root : X) (rounds : Nat) :
    (reachRounds vertices edge root (rounds + 1)).Sublist vertices :=
  List.filter_sublist

theorem reachRounds_length {X : Type} [DecidableEq X]
    (vertices : List X) (edge : X → X → Bool) (root : X) (rounds : Nat) :
    (reachRounds vertices edge root rounds).length ≤ max 1 vertices.length := by
  cases rounds with
  | zero => exact le_max_left _ _
  | succ rounds => exact (reachRounds_succ_sublist vertices edge root rounds).length_le.trans (le_max_right _ _)

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open FiniteDecisionSpec FrameEncodingSpec AffineComponentWordsSpec Affine
open LinkedComponentsSpec (valueAdjacent componentBlocks)
open private valueAdjacencyScan_result reachRoundsScan_set from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Consistency.LinkedComponents

universe u
variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] [LinearOrder A] in
private theorem variable_mem (S : Frame.{u,0} w) (x : S.Variable) :
    x ∈ S.vars :=
  (Finset.mem_sort _).mpr (Finset.mem_univ x)

omit [Fintype A] [LinearOrder A] in
private theorem ordinal_injective (S : Frame.{u,0} w) :
    Function.Injective S.vars.idxOf :=
  fun x _ h => (List.idxOf_inj (variable_mem S x)).mp h

omit [LinearOrder A] in
private theorem encodeRoot_injective (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    Function.Injective (encodeRoot number S) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  have hx : x = y := ordinal_injective S (congrArg Prod.fst h)
  subst y
  have ha : a = b := Subtype.ext (number.injective (Fin.ext (congrArg Prod.snd h)))
  subst b
  rfl

private theorem idxOf_map_injective {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (xs : List X) (x : X) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp
    · simp [List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ (fun he => h (hf he)), ih]

private def encodeTable (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
    (ofLex (tableKey T)).2.map (fun r => r.map (fun a => (number a).val))⟩

private theorem scope_ord_mem (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (x : S.Variable) :
    S.vars.idxOf x ∈ (encodeTable number S T).scope ↔ x ∈ T.scope := by
  change S.vars.idxOf x ∈ (T.scope.sort (· ≤ ·)).map S.vars.idxOf ↔ _
  simp only [List.mem_map, Finset.mem_sort]
  exact ⟨fun ⟨y, hy, e⟩ => ordinal_injective S e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem scope_subtype_sort {X : Type*} [LinearOrder X] (s : Finset X) :
    ((Finset.univ : Finset s).sort (· ≤ ·)).map Subtype.val = s.sort (· ≤ ·) := by
  change ((Finset.univ : Finset s).sort (· ≤ ·)).map (Function.Embedding.subtype _) = _
  let f : s ↪ X := Function.Embedding.subtype _
  have hmap : (Finset.univ : Finset s).map f = s := by
    ext x
    simp [Finset.mem_map, f]
  exact (Finset.map_sort f Finset.univ (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl)).trans (congrArg (fun U : Finset X => U.sort (· ≤ ·)) hmap)

private theorem encodedRow_get (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (r : ScopeTuple S.D T.scope) (i : T.scope) :
    ((rowKey r).map (fun a => (number a).val))[(encodeTable number S T).scope.idxOf
        (S.vars.idxOf i.val)]? = some (number (r i).val).val := by
  change ((rowKey r).map (fun a => (number a).val))[
      ((T.scope.sort (· ≤ ·)).map S.vars.idxOf).idxOf (S.vars.idxOf i.val)]? = _
  rw [idxOf_map_injective _ (ordinal_injective S), ← scope_subtype_sort T.scope,
    idxOf_map_injective _ Subtype.val_injective]
  rw [rowKey, List.map_map, List.getElem?_map]
  have hi : i ∈ (Finset.univ : Finset T.scope).sort (· ≤ ·) :=
    (Finset.mem_sort _).mpr (Finset.mem_univ _)
  exact congrArg (Option.map ((fun a => (number a).val) ∘ fun i => (r i).val))
    (@List.getElem?_idxOf _ (instBEqOfDecidableEq : BEq T.scope) inferInstance _ _ hi)

private theorem encodedTable_rows (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (key : List Nat) :
    key ∈ (encodeTable number S T).rows ↔
      ∃ r ∈ T.rows, (rowKey r).map (fun a => (number a).val) = key := by
  change key ∈ ((T.rows.image rowKey).sort (· ≤ ·)).map
    (fun r => r.map (fun a => (number a).val)) ↔ _
  simp only [List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩

private theorem encodedTable_edge (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (a b : Σ x, S.D x) :
    rowEdge (encodeTable number S T) (encodeRoot number S a) (encodeRoot number S b) =
    (if ha : a.1 ∈ T.scope then
      if hb : b.1 ∈ T.scope then
        decide (∃ r ∈ T.rows, r ⟨a.1, ha⟩ = a.2 ∧ r ⟨b.1, hb⟩ = b.2)
      else false
    else false) := by
  apply Bool.eq_iff_iff.mpr
  simp only [rowEdge, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq,
    encodeRoot, scope_ord_mem]
  by_cases ha : a.1 ∈ T.scope
  · by_cases hb : b.1 ∈ T.scope
    · simp only [ha, hb, true_and, dite_true, decide_eq_true_eq]
      constructor
      · rintro ⟨key, hk, hka, hkb⟩
        obtain ⟨r, hr, rfl⟩ := (encodedTable_rows number S T key).mp hk
        rw [encodedRow_get number S T r ⟨a.1, ha⟩] at hka
        rw [encodedRow_get number S T r ⟨b.1, hb⟩] at hkb
        exact ⟨r, hr, Subtype.ext (number.injective (Fin.ext (Option.some.inj hka))),
          Subtype.ext (number.injective (Fin.ext (Option.some.inj hkb)))⟩
      · rintro ⟨r, hr, hra, hrb⟩
        refine ⟨_, (encodedTable_rows number S T _).mpr ⟨r, hr, rfl⟩, ?_, ?_⟩
        · rw [encodedRow_get number S T r ⟨a.1, ha⟩, hra]
        · rw [encodedRow_get number S T r ⟨b.1, hb⟩, hrb]
    · simp [ha, hb]
  · simp [ha]

private theorem valueEdge_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (a b : Σ x, S.D x) :
    valueEdge (recordOf number S) (encodeRoot number S a) (encodeRoot number S b) =
      valueAdjacent S.tables a b := by
  change ((S.vars.idxOf a.1 != S.vars.idxOf b.1) &&
    (S.tables.map (encodeTable number S)).any (fun T =>
      rowEdge T (encodeRoot number S a) (encodeRoot number S b))) =
      valueAdjacent S.tables a b
  have hx : (S.vars.idxOf a.1 != S.vars.idxOf b.1) = (a.1 != b.1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [bne_iff_ne]
    exact not_congr (ordinal_injective S).eq_iff
  rw [hx, List.any_map]
  unfold valueAdjacent
  congr 1
  congr 1
  funext T
  exact encodedTable_edge number S T a b


omit [Fintype A] [LinearOrder A] in
private theorem zipIdx_ordinals (S : Frame.{u,0} w) :
    S.vars.zipIdx = S.vars.map (fun x => (x, S.vars.idxOf x)) := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_zipIdx, List.getElem_map]
  congr 1
  simpa only [Frame.vars, Nat.zero_add, List.get_eq_getElem] using
    (List.get_idxOf (List.SortedLT.nodup (Finset.sortedLT_sort (Finset.univ : Finset S.Variable)))
      ⟨i, by simpa [Frame.vars] using hi⟩).symm

private theorem valueVertices_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    valueVertices (recordOf number S) = (orderedRoots S).map (encodeRoot number S) := by
  change ((S.vars.map (fun x => (S.values x).map (fun a => (number a.val).val))).zipIdx.flatMap
    (fun p => p.1.map (fun a => (p.2, a)))) = _
  rw [List.zipIdx_map, zipIdx_ordinals, List.flatMap_map, List.flatMap_map,
    orderedRoots, List.map_flatMap]
  simp only [Prod.map, id_eq, List.map_map]
  rfl

omit [Fintype A] in
private theorem mem_orderedRoots (S : Frame.{u,0} w) (a : Σ x, S.D x) :
    a ∈ orderedRoots S := by
  exact List.mem_flatMap.mpr ⟨a.1, variable_mem S a.1,
    List.mem_map.mpr ⟨a.2, (Finset.mem_sort _).mpr (Finset.mem_univ _), by cases a; rfl⟩⟩

omit [Fintype A] in
private theorem nodup_orderedRoots (S : Frame.{u,0} w) :
    (orderedRoots S).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro x _
    exact (Finset.sortedLT_sort (Finset.univ : Finset (S.D x))).nodup.map
      (by intro a b h; cases h; rfl)
  · apply (Finset.sortedLT_sort (Finset.univ : Finset S.Variable)).nodup.imp
    intro x y h p hp hq
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨b, _, hb⟩ := List.mem_map.mp hq
    exact h (congrArg Sigma.fst hb).symm

private theorem valueVertices_finset (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    (valueVertices (recordOf number S)).toFinset = Finset.univ.image (encodeRoot number S) := by
  ext p
  rw [valueVertices_recordOf, List.mem_toFinset, List.mem_map, Finset.mem_image]
  exact ⟨fun ⟨a, _, h⟩ => ⟨a, Finset.mem_univ _, h⟩,
    fun ⟨a, _, h⟩ => ⟨a, mem_orderedRoots S a, h⟩⟩

private theorem valueVertices_length (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    (valueVertices (recordOf number S)).length = Fintype.card (Σ x, S.D x) := by
  have hn : (valueVertices (recordOf number S)).Nodup := by
    rw [valueVertices_recordOf]
    exact (nodup_orderedRoots S).map (encodeRoot_injective number S)
  rw [← List.toFinset_card_of_nodup hn, valueVertices_finset,
    Finset.card_image_of_injective _ (encodeRoot_injective number S), Finset.card_univ]

private theorem reachRounds_image {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (vertices : Finset X) (f : X → Y) (injective : Function.Injective f)
    (edge : X → X → Bool) (encodedEdge : Y → Y → Bool)
    (hedge : ∀ a b, encodedEdge (f a) (f b) = edge a b) (root : X) (rounds : Nat) :
    LinkedComponentsSpec.reachRounds (vertices.image f) encodedEdge (f root) rounds =
      (LinkedComponentsSpec.reachRounds vertices edge root rounds).image f := by
  induction rounds with
  | zero => simp [LinkedComponentsSpec.reachRounds]
  | succ rounds ih =>
    rw [LinkedComponentsSpec.reachRounds, LinkedComponentsSpec.reachRounds, ih]
    ext a
    simp only [LinkedComponentsSpec.reachRound, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, (⟨p, hp, he⟩ | ⟨b, ⟨y, hy, rfl⟩, hey, z, hz, hez⟩)⟩
      · exact ⟨x, ⟨hx, Or.inl (injective he ▸ hp)⟩, rfl⟩
      · exact ⟨x, ⟨hx, Or.inr ⟨y, hy, (hedge x y) ▸ hey, injective hez ▸ hz⟩⟩, rfl⟩
    · rintro ⟨x, ⟨hx, (hp | ⟨y, hy, he, hz⟩)⟩, rfl⟩
      · exact ⟨⟨x, hx, rfl⟩, Or.inl ⟨x, hp, rfl⟩⟩
      · exact ⟨⟨x, hx, rfl⟩, Or.inr ⟨f y, ⟨y, hy, rfl⟩, (hedge x y).symm ▸ he, y, hz, rfl⟩⟩


private theorem valueReach_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (a b : Σ x, S.D x) :
    encodeRoot number S b ∈
        reach (valueVertices (recordOf number S)) (valueEdge (recordOf number S)) (encodeRoot number S a) ↔
      b ∈ componentBlocks S.tables a := by
  unfold reach LinkedComponentsSpec.componentBlocks LinkedComponentsSpec.componentBlockScan
  rw [← List.mem_toFinset, reachList_toFinset, valueVertices_length, valueVertices_finset]
  rw [reachRounds_image (X := (Σ x, S.D x)) Finset.univ (encodeRoot number S)
    (encodeRoot_injective number S) _ _ (valueEdge_recordOf number S) a _, reachRoundsScan_set]
  simp only [valueAdjacencyScan_result, Finset.mem_image, (encodeRoot_injective number S).eq_iff]
  exact ⟨fun ⟨c, hc, h⟩ => h ▸ hc, fun hb => ⟨b, hb, rfl⟩⟩

private theorem linkedRecord_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) :
    linkedRecord (recordOf number S) = LearningSpec.linkedTest S.tables := by
  apply Bool.eq_iff_iff.mpr
  unfold linkedRecord LearningSpec.linkedTest
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, List.contains_iff_mem, decide_eq_true_eq]
  simp only [show ∀ (b : Nat × Nat), b ∈ valueVertices (recordOf number S) ↔
      ∃ a : Σ x, S.D x, encodeRoot number S a = b from by
    intro b
    rw [valueVertices_recordOf, List.mem_map]
    exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, h⟩ => ⟨a, mem_orderedRoots _ _, h⟩⟩]
  constructor
  · intro h x a b
    specialize h (encodeRoot number S ⟨x, a⟩) ⟨_, rfl⟩ (encodeRoot number S ⟨x, b⟩) ⟨_, rfl⟩
    exact (valueReach_recordOf number S ⟨x, a⟩ ⟨x, b⟩).mp (h.resolve_left (by exact fun hn => hn rfl))
  · rintro h _ ⟨⟨x, a⟩, rfl⟩ _ ⟨⟨y, b⟩, rfl⟩
    by_cases hxy : x = y
    · subst y
      exact Or.inr ((valueReach_recordOf number S ⟨x, a⟩ ⟨x, b⟩).mpr (h x a b))
    · exact Or.inl ((ordinal_injective S).ne hxy)

private theorem capRecord_recordOf (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (U : ∀ x, Finset (S.D x)) (root : Σ x, S.D x) :
    capRecord (recordOf number S) (encodeRoot number S root) (orderedMask S U) =
      some (orderedMask S (LiftingQueriesSpec.componentCaps S.tables U root)) := by
  have hroot : (valueVertices (recordOf number S)).contains (encodeRoot number S root) = true :=
    List.contains_iff_mem.mpr (by
      rw [valueVertices_recordOf]
      exact List.mem_map.mpr ⟨root, mem_orderedRoots _ _, rfl⟩)
  have hmask : maskMatches (recordOf number S) (orderedMask S U) = true := by
    simp [maskMatches, recordOf, orderedMask, List.map_map, Function.comp_def]
  unfold capRecord
  simp only [hroot, hmask, Bool.and_self, ite_true, Option.some.injEq]
  let seen := reach (valueVertices (recordOf number S)) (valueEdge (recordOf number S))
    (encodeRoot number S root)
  have zipDomain : (recordOf number S).domains.zipIdx =
      S.vars.map (fun x => ((S.values x).map (fun a => (number a.val).val), S.vars.idxOf x)) := by
    change (S.vars.map (fun x => (S.values x).map (fun a => (number a.val).val))).zipIdx = _
    rw [List.zipIdx_map, zipIdx_ordinals, List.map_map]
    rfl
  change ((recordOf number S).domains.zipIdx.zip (orderedMask S U)).map
    (fun ((ds, i), bits) => (ds.zip bits).map (fun (a, b) => b && seen.contains (i, a))) = _
  rw [zipDomain, orderedMask, List.zip_map', List.map_map, orderedMask]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, List.zip_map', List.map_map]
  apply List.map_congr_left
  intro a _
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem,
    LiftingQueriesSpec.componentCaps, Finset.mem_filter]
  exact and_congr_right fun _ => valueReach_recordOf number S root ⟨x, a⟩

theorem valueRecordCorrect : ValueRecordCorrectStatement := by
  intro A _ _ m w number S
  exact ⟨valueVertices_recordOf number S, linkedRecord_recordOf number S,
    valueReach_recordOf number S, capRecord_recordOf number S⟩

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open FrameWordScansSpec FrameWordScans
open TimeModelSpec (polyTime)
open Turing Polynomial
open Function (update)

namespace WordMembership
set_option backward.isDefEq.respectTransparency false

private inductive Port
  | input | counter | candidate | item | left | saved | buffer | output
  deriving DecidableEq, Fintype

private def searchPort : SearchPort → Port
  | .input => .input
  | .counter => .counter
  | .candidate => .candidate
  | .item => .item
  | .left => .left
  | .saved => .saved
  | .buffer => .buffer

private theorem searchPort_injective : Function.Injective searchPort :=
  fun x y h => by cases x <;> cases y <;> first | rfl | contradiction

private inductive Label
  | decode | read | pushFalse | pushTrue | restore | reverse
  | search (label : SearchLabel) | clear (found : Bool) | emit (found : Bool) | halt
  deriving DecidableEq, Fintype

private def code : Label → Instruction Port Label
  | .decode => .pop .input (unaryNext .read .restore .halt)
  | .read => .pop .input (unaryNext .pushTrue .pushFalse .halt)
  | .pushFalse => .push .buffer false .decode
  | .pushTrue => .push .buffer true .decode
  | .restore => .transfer .buffer .left (by decide) .reverse
  | .reverse => .transfer .left .candidate (by decide) (.search .probe)
  | .search label => searchCode searchPort searchPort_injective .search .clear .halt label
  | .clear found => .discard .candidate (.emit found)
  | .emit found => .push .output found .halt
  | .halt => .stop

private def stock (input left candidate output : Word) : Port → Word
  | .input => input
  | .left => left
  | .candidate => candidate
  | .output => output
  | _ => []

private theorem update_input (a b c d w : Word) :
    update (stock a b c d) Port.input w = stock w b c d := by
  funext k
  cases k <;> rfl

private theorem update_left (a b c d w : Word) :
    update (stock a b c d) Port.left w = stock a w c d := by
  funext k
  cases k <;> rfl

private theorem update_candidate (a b c d w : Word) :
    update (stock a b c d) Port.candidate w = stock a b w d := by
  funext k
  cases k <;> rfl

private theorem update_output (a b c d w : Word) :
    update (stock a b c d) Port.output w = stock a b c w := by
  funext k
  cases k <;> rfl

/-- A sought word and the sequential stream to search. Each record retains its
original payload and is checked by comparisons of Boolean stack symbols. -/
def argument (p : Word × List Word) : Word :=
  separatePair (pairWords p.1 [], recordStream p.2)

private theorem records_length (xs : List Word) : xs.length ≤ (recordStream xs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    simp only [recordStream, List.flatMap_cons, List.length_append, List.length_cons,
      pairWords_length, List.length_nil, Nat.add_zero] at *
    omega

/-- The comparison runs over a finite alphabet with at most quadratic time
in the framed key and the record stream. -/
theorem time : polyTime argument decisionBit (fun p => decide (p.1 ∈ p.2)) := by
  let tm := machine code .input .output .decode
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 20 * X * X + C 30 * X + C 20)
  rintro ⟨a, xs⟩
  let first := pairWords a []
  let rest := recordStream xs
  let input := argument (a, xs)
  let found := decide (a ∈ xs)
  change Runs code (initList tm (input.map id))
    (haltList tm ((decisionBit found).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  have hi : initList tm input = (⟨some .decode, none, stock input [] [] []⟩ : Config Port Label) := by
    unfold initList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have ho : haltList tm (decisionBit found) =
      (⟨none, none, stock [] [] [] [found]⟩ : Config Port Label) := by
    unfold haltList
    congr 1
    funext k
    change Port at k
    cases k <;> rfl
  have hdecode := FrameWordScans.separatePairDecodeTime code Port.input Port.left Port.buffer
    (by decide) (by decide) (by decide) Label.decode Label.read Label.pushFalse Label.pushTrue
    Label.restore Label.reverse Label.halt rfl rfl rfl rfl rfl (stock [] [] [] []) none input rfl
  have hpair : readSeparatePair input = some (first, rest) :=
    (FrameWordScans.separatePairCodec _ _ _).mpr rfl
  rw [hpair] at hdecode
  have h₁ : Runs code ⟨some .decode, none, stock input [] [] []⟩
      ⟨some .reverse, none, stock rest first [] []⟩ (4 * (input.length + 1)) := by
    simpa only [update_input, update_left, stock, List.append_nil] using hdecode
  have hrev := transfer_runs code Label.reverse (Label.search .probe) Port.left Port.candidate
    (by decide) rfl (stock rest first [] []) none
  have h₂ : Runs code ⟨some .reverse, none, stock rest first [] []⟩
      ⟨some (.search .probe), none, stock rest [] first.reverse []⟩ (first.length + 1) := by
    apply ExactRuns.bounded _ le_rfl
    simpa only [update_candidate, update_left, stock, List.append_nil] using hrev
  have hsearch := searchMember_runs code searchPort searchPort_injective Label.search Label.clear
    Label.halt (fun _ => rfl) (stock [] [] first.reverse []) a rfl rfl rfl rfl rfl rfl xs none
  have h₃ : Runs code ⟨some (.search .probe), none, stock rest [] first.reverse []⟩
      ⟨some (.clear found), none, stock [] [] first.reverse []⟩
      (xs.length * (15 * (first.length + 1) + 3) + 5 * rest.length + 1) := by
    simpa only [searchPort, update_input] using hsearch
  have hc := discard_runs code (Label.clear found) (Label.emit found) Port.candidate
    rfl (stock [] [] first.reverse []) none
  have h₄ : Runs code ⟨some (.clear found), none, stock [] [] first.reverse []⟩
      ⟨some (.emit found), none, stock [] [] [] []⟩ (first.length + 1) := by
    apply ExactRuns.bounded _ le_rfl
    simpa only [update_candidate, stock, List.length_reverse] using hc
  have h₅ : Runs code ⟨some (.emit found), none, stock [] [] [] []⟩
      ⟨some .halt, none, stock [] [] [] [found]⟩ 1 := by
    apply Runs.one
    simp [compile, code, update_output, stock]
  have h₆ : Runs code ⟨some .halt, none, stock [] [] [] [found]⟩
      ⟨none, none, stock [] [] [] [found]⟩ 1 := Runs.one rfl
  rw [hi, ho]
  apply (((((h₁.append h₂).append h₃).append h₄).append h₅).append h₆).mono
  have inputLength : input.length = 2 * first.length + 1 + rest.length :=
    separatePair_length first rest
  have hrs : xs.length ≤ rest.length := records_length xs
  have hxs : xs.length ≤ input.length := by omega
  have hm : xs.length * (15 * (first.length + 1) + 3) ≤
      input.length * (20 * input.length + 18) := Nat.mul_le_mul hxs (by omega)
  have hmul : input.length * (20 * input.length + 18) =
      20 * input.length * input.length + 18 * input.length := by
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm input.length 20,
      Nat.mul_comm input.length 18]
  rw [hmul] at hm
  change _ ≤ 20 * input.length * input.length + 30 * input.length + 20
  omega

end WordMembership

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec TimeModelSpec FrameEncodingSpec

section WordBounds

private theorem countedLength {X : Type} (encode : X → Word) (xs : List X) :
    (writeList encode xs).length = xs.length + 1 + (xs.map fun x => (encode x).length).sum := by
  simp [writeList, unary, List.length_flatMap, Nat.add_assoc, Nat.add_comm]

private theorem countedSize {X : Type} (encode : X → Word) (xs : List X) (b : Nat)
    (h : ∀ x ∈ xs, (encode x).length ≤ b) :
    (writeList encode xs).length ≤ xs.length + 1 + xs.length * b := by
  rw [countedLength]
  apply Nat.add_le_add_left
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha := h a List.mem_cons_self
    have htail := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

private theorem length_le_countedLength {X : Type} (encode : X → Word) (xs : List X) :
    xs.length ≤ (writeList encode xs).length := by
  rw [countedLength]
  omega

private theorem memberSize {X : Type} (encode : X → Word) (xs : List X) {x : X} (hx : x ∈ xs) :
    (encode x).length ≤ (writeList encode xs).length := by
  have hm : (encode x).length ∈ xs.map (fun x => (encode x).length) := List.mem_map_of_mem hx
  have hs := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hm
  rw [countedLength]
  omega

private theorem domainWordLength (R : FrameRecord) :
    (writeList (writeList unary) R.domains).length ≤ (writeRecord R).length := by
  simp [writeRecord]

private theorem tableWordLength (R : FrameRecord) :
    (writeList writeTable R.tables).length ≤ (writeRecord R).length := by
  simp [writeRecord]

private theorem domainCount (R : FrameRecord) :
    R.domains.length ≤ (writeRecord R).length :=
  (length_le_countedLength (writeList unary) R.domains).trans (domainWordLength R)

private theorem vertexCount (R : FrameRecord) :
    (valueVertices R).length ≤ (writeRecord R).length := by
  have hlen : (valueVertices R).length = (R.domains.map List.length).sum := by
    simp only [valueVertices, List.length_flatMap, List.length_map]
    congr 1
    calc
      _ = (R.domains.zipIdx.map Prod.fst).map List.length := List.map_map.symm
      _ = _ := by rw [List.zipIdx_map_fst]
  rw [hlen]
  refine le_trans ?_ (domainWordLength R)
  rw [countedLength]
  generalize R.domains = ds
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h := length_le_countedLength unary d
    omega

private theorem vertexTokenBound (R : FrameRecord) (i a : Nat) (h : (i, a) ∈ valueVertices R) :
    i < R.domains.length ∧ a + 1 ≤ (writeRecord R).length := by
  simp only [valueVertices, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨ds, j⟩, hd, b, hb, he⟩ := h
  cases he
  have hvar := List.mem_zipIdx' hd
  rcases hvar with ⟨hi, hds⟩
  refine ⟨by omega, ?_⟩
  have helem : ds ∈ R.domains := by
    rw [hds]
    exact List.getElem_mem _
  have hb' := ((memberSize unary ds hb).trans
    (memberSize (writeList unary) R.domains helem)).trans (domainWordLength R)
  simpa [unary] using hb'

/-- The ordered root stream is quadratic even for syntactic records with
unbounded table arity or carrier tokens. -/
theorem rootsWord_length (input : Word) :
    (rootsWord input).length ≤ input.length + 2 + input.length * (2 * input.length + 1) := by
  cases h : readRecord input with
  | none => simp [rootsWord, h, frameReply]
  | some R =>
    have hframe := FrameEncoding.recordRoundTrip.2 input R h
    subst input
    rw [rootsWord, h]
    simp only [Option.map_some, frameReply, List.length_cons]
    let n := (writeRecord R).length
    have hbound := countedSize writeRoot (valueVertices R) (2 * n + 1) (by
      rintro ⟨i, a⟩ ha
      obtain ⟨hi, hv⟩ := vertexTokenBound R i a ha
      have hx := domainCount R
      simp only [writeRoot, unary, List.length_append, List.length_replicate, List.length_cons,
        List.length_nil]
      change i + 1 + (a + 1) ≤ _
      omega)
    have hv : (valueVertices R).length ≤ n := vertexCount R
    have hmul := Nat.mul_le_mul_right (2 * n + 1) hv
    change _ ≤ n + 2 + n * (2 * n + 1)
    omega

private theorem maskLength (mask : List (List Bool)) :
    (writeMask mask).length = mask.length + 1 + (mask.map fun bits => 2 * bits.length + 1).sum := by
  simp [writeMask, countedLength, unary, Nat.two_mul, Nat.add_assoc, Nat.add_comm]

private theorem capMaskSize {R : FrameRecord} {root : Root} {mask output : List (List Bool)}
    (h : capRecord R root mask = some output) : (writeMask output).length ≤ (writeMask mask).length := by
  dsimp only [capRecord] at h
  split at h
  · cases h
    rw [maskLength, maskLength]
    have go : ∀ (domains : List (List Nat × Nat)) (bits : List (List Bool)),
        let sizes := fun xs : List (List Bool) => xs.length + 1 + (xs.map fun bs => 2 * bs.length + 1).sum
        sizes ((domains.zip bits).map (fun ((ds, i), ms) =>
          (ds.zip ms).map (fun (a, b) => b && (reach (valueVertices R) (valueEdge R) root).contains (i, a))))
          ≤ sizes bits := by
      intro domains bits
      induction domains generalizing bits with
      | nil => simp; omega
      | cons hd tl ih =>
        cases bits with
        | nil => simp
        | cons head tail =>
          have ht := ih tail
          simp only [List.zip_cons_cons, List.map_cons, List.length_cons, List.sum_cons,
            List.length_map, List.length_zip] at *
          have hmin : min hd.1.length head.length ≤ head.length := min_le_right _ _
          omega
    exact go R.domains.zipIdx mask
  · contradiction

/-- Intersecting an ordered mask never increases its encoded length.
Malformed inputs give an empty reply. -/
theorem capsWord_length (input : Word) : (capsWord input).length ≤ input.length + 1 := by
  unfold capsWord
  cases hp : unpairWords input with
  | none => simp [hp, frameReply]
  | some p =>
    obtain ⟨f, query⟩ := p
    simp only [hp, Option.bind_eq_bind, Option.bind_some]
    cases hr : readRoot query with
    | none => simp [frameReply]
    | some q =>
      obtain ⟨root, tail⟩ := q
      simp only [Option.bind_some]
      cases hm : readMask tail with
      | none => simp [frameReply]
      | some q =>
        obtain ⟨mask, rest⟩ := q
        cases rest with
        | cons b bs => simp [frameReply]
        | nil =>
          simp only [Option.bind_some]
          cases hf : readRecord f with
          | none => simp [frameReply]
          | some R =>
            simp only [Option.bind_some]
            cases hc : capRecord R root mask with
            | none => simp [frameReply]
            | some output =>
              simp only [Option.bind_some, frameReply, List.length_cons, pure]
              have hlen := capMaskSize hc
              have hi := unpairWords_exact input f query |>.mp hp
              rw [readRoot_exact.mp hr, (readMask_exact _ _ _).mp hm] at hi
              have he := congrArg List.length hi
              rw [TopicsUA.CSP.pairWords_length] at he
              simp only [List.length_append, List.length_nil, Nat.add_zero] at he
              omega

private def retainedFrameBudget (n : Nat) : Nat :=
  n + 1 + n * n + (n + 1 + n * (2 * n + 1 + n * (n + 1)))

private theorem retainedOrdinalsCount (R : FrameRecord) (root n : Nat)
    (h : (writeRecord R).length ≤ n) : (retainedOrdinals R root).length ≤ n :=
  List.filter_sublist.length_le.trans
    ((by simpa using domainCount R : (List.range R.domains.length).length ≤
      (writeRecord R).length).trans h)

private theorem retainedFrameSize {R : FrameRecord} {root : Nat}
    {kept : List Nat} {C : FrameRecord} (h : retainedRecord R root = some (kept, C))
    {n : Nat} (hn : (writeRecord R).length ≤ n) :
    (writeRecord C).length ≤ retainedFrameBudget n ∧
    (writeList unary kept).length ≤ n + 1 + n * (n + 1) := by
  dsimp only [retainedRecord] at h
  split at h
  · cases h
    let ks := retainedOrdinals R root
    let ts := scopeTables R root
    have hks : ks.length ≤ n := retainedOrdinalsCount R root n hn
    have hvar : ∀ i ∈ ks, i < R.domains.length := by
      intro i hi
      exact List.mem_range.mp (List.mem_of_mem_filter hi)
    have hdom : ∀ d ∈ ks.map (fun i => R.domains[i]?.getD []),
        (writeList unary d).length ≤ n := by
      intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      rw [List.getElem?_eq_getElem (hvar i hi), Option.getD_some]
      exact ((memberSize _ _ (List.getElem_mem _)).trans (domainWordLength R)).trans hn
    have htables : ts.length ≤ n :=
      List.filter_sublist.length_le.trans
        ((length_le_countedLength writeTable R.tables).trans ((tableWordLength R).trans hn))
    have htable : ∀ T ∈ ts.map (relabelTable ks),
        (writeTable T).length ≤ 2 * n + 1 + n * (n + 1) := by
      intro T hT
      obtain ⟨old, hold, rfl⟩ := List.mem_map.mp hT
      have hword := ((memberSize writeTable R.tables (List.mem_of_mem_filter hold)).trans
        (tableWordLength R)).trans hn
      have hscopeWord : (writeList unary old.scope).length ≤ n :=
        (by simp [writeTable] : (writeList unary old.scope).length ≤ (writeTable old).length).trans hword
      have hrowsWord : (writeList (writeList unary) old.rows).length ≤ n :=
        (by simp [writeTable] : (writeList (writeList unary) old.rows).length ≤
          (writeTable old).length).trans hword
      have hs := (length_le_countedLength unary old.scope).trans hscopeWord
      have hnewBound := countedSize unary (old.scope.map ks.idxOf) (n + 1) (by
        intro i hi
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
        have := (List.idxOf_le_length (a := j) (l := ks)).trans hks
        simp [unary]
        omega)
      have hm := Nat.mul_le_mul_right (n + 1) hs
      simp only [List.length_map] at hnewBound
      simp only [writeTable, relabelTable, List.length_append]
      omega
    have hwordD := countedSize (writeList unary) _ n hdom
    have hwordT := countedSize writeTable _ (2 * n + 1 + n * (n + 1)) htable
    have hdm := Nat.mul_le_mul_right n hks
    have htm := Nat.mul_le_mul_right (2 * n + 1 + n * (n + 1)) htables
    constructor
    · simp only [List.length_map] at hwordD hwordT
      simp only [writeRecord, List.length_append, retainedFrameBudget]
      change (writeList (writeList unary) (ks.map (fun i => R.domains[i]?.getD []))).length +
        (writeList writeTable (ts.map (relabelTable ks))).length ≤ _
      omega
    · have hm := Nat.mul_le_mul_right (n + 1) hks
      have hsize := countedSize unary ks (n + 1) (by
        intro i hi
        have h := (hvar i hi).le.trans ((domainCount R).trans hn)
        simp [unary]
        omega)
      change (writeList unary ks).length ≤ _
      omega
  · contradiction

/-- Retained-frame and ordinal-map replies are polynomial in the input word length. -/
theorem retainedWord_length (input : Word) :
    (retainedWord input).length ≤
      2 * retainedFrameBudget input.length + 2 +
        (input.length + 1 + input.length * (input.length + 1)) := by
  unfold retainedWord
  cases hp : unpairWords input with
  | none => simp [hp, frameReply]
  | some p =>
    obtain ⟨f, query⟩ := p
    simp only [hp, Option.bind_eq_bind, Option.bind_some]
    cases hr : readUnary query with
    | none => simp [frameReply]
    | some p =>
      obtain ⟨root, tail⟩ := p
      cases tail with
      | cons b bs => simp [frameReply]
      | nil =>
        simp only [Option.bind_some]
        cases hf : readRecord f with
        | none => simp [frameReply]
        | some R =>
          simp only [Option.bind_some]
          cases hc : retainedRecord R root with
          | none => simp [frameReply]
          | some p =>
            obtain ⟨kept, C⟩ := p
            simp only [Option.bind_some, frameReply, List.length_cons, pure, pairWords_length]
            have hi := congrArg List.length ((unpairWords_exact input f query).mp hp)
            rw [pairWords_length] at hi
            have hR := FrameEncoding.recordRoundTrip.2 _ _ hf
            have hn : (writeRecord R).length ≤ input.length := hR ▸ (by omega)
            obtain ⟨hframe, hmap⟩ := retainedFrameSize hc hn
            omega

end WordBounds

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP
namespace AffineComponentWords

open FiniteDecisionSpec FrameEncodingSpec Affine AffineComponentWordsSpec

universe u

section ScopeCopy

variable {A : Type u} [Fintype A] [LinearOrder A]
  {m : Nat} {w : (Fin m → A) → A}

omit [Fintype A] [LinearOrder A] in
private theorem sort_scope_subtype (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (s : Finset S.Variable) (h : T.scope ⊆ s) :
    ((T.scope.subtype (· ∈ s)).sort (· ≤ ·)).map Subtype.val = T.scope.sort (· ≤ ·) := by
  change ((T.scope.subtype (· ∈ s)).sort (· ≤ ·)).map
    (Function.Embedding.subtype _) = _
  rw [Finset.map_sort (Function.Embedding.subtype _) _ (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl), Finset.subtype_map_of_mem h]

omit [Fintype A] [LinearOrder A] in
private theorem sort_subtype_univ (S : Frame.{u,0} w)
    (s : Finset S.Variable) :
    ((Finset.univ : Finset s).sort (· ≤ ·)).map Subtype.val = s.sort (· ≤ ·) := by
  change ((Finset.univ : Finset s).sort (· ≤ ·)).map
    (Function.Embedding.subtype _) = _
  rw [Finset.map_sort (Function.Embedding.subtype _) _ (· ≤ ·) (· ≤ ·)
    (fun _ _ _ _ => Iff.rfl), Finset.univ_map_subtype]
  ext x
  simp

omit [Fintype A] in
private theorem copyExplicit_rowKeys (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) (s : Finset S.Variable) (h : T.scope ⊆ s) :
    (ofLex (tableKey (LearningSpec.copyExplicit T s h))).2 = (ofLex (tableKey T)).2 := by
  classical
  let p := T.scope.subtype (· ∈ s)
  let forget : p ↪ T.scope :=
    ⟨fun j => ⟨j.val.val, Finset.mem_subtype.mp j.property⟩,
      fun j j' he => Subtype.ext (Subtype.ext (congrArg (fun t : T.scope => t.val) he))⟩
  have hmap : (Finset.univ : Finset p).map forget = Finset.univ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨⟨j.val, h j.property⟩, Finset.mem_subtype.mpr j.property⟩, rfl⟩
  have hsort : ((Finset.univ : Finset p).sort (· ≤ ·)).map forget =
      (Finset.univ : Finset T.scope).sort (· ≤ ·) := by
    rw [Finset.map_sort forget _ (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Iff.rfl), hmap]
  let restrictRow : ScopeTuple S.D T.scope → ScopeTuple (fun x : s => S.D x.val) p :=
    fun r j => r (forget j)
  have hr (r : ScopeTuple S.D T.scope) :
      rowKey (U := fun x : s => S.domains x.val) (s := p) (restrictRow r) =
        rowKey (U := S.domains) (s := T.scope) r := by
    change ((Finset.univ : Finset p).sort (· ≤ ·)).map
        ((fun j : T.scope => (r j).val) ∘ forget) = _
    rw [← List.map_map, hsort]
    rfl
  change (((T.rows.image restrictRow).image rowKey).sort (· ≤ ·)) =
    ((T.rows.image rowKey).sort (· ≤ ·))
  rw [Finset.image_image]
  exact congrArg (fun rows : Finset (List A) => rows.sort (· ≤ ·))
    (congrArg (fun key => T.rows.image key) (funext hr))

omit [Fintype A] [LinearOrder A] in
private theorem scope_vars_mem (S : Frame.{u,0} w) (x : S.Variable) : x ∈ S.vars :=
  (Finset.mem_sort _).mpr (Finset.mem_univ _)

omit [Fintype A] [LinearOrder A] in
private theorem scope_ordinal_injective (S : Frame.{u,0} w) :
    Function.Injective S.vars.idxOf :=
  fun x _ h => (List.idxOf_inj (scope_vars_mem S x)).mp h

omit [Fintype A] [LinearOrder A] in
private theorem scope_ordinal_range (S : Frame.{u,0} w) :
    S.vars.map S.vars.idxOf = List.range S.vars.length := by
  apply List.ext_getElem (by simp)
  intro i hi _
  rw [List.getElem_map, List.getElem_range]
  exact (Finset.sort_nodup (Finset.univ : Finset S.Variable) (· ≤ ·)).idxOf_getElem _ _

private def scopeTableRecord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w)
    (T : ExplicitTable S.D) : TableRecord :=
  ⟨(T.scope.sort (· ≤ ·)).map S.vars.idxOf,
    (ofLex (tableKey T)).2.map fun row => row.map fun a => (number a).val⟩

private theorem scopeTableRecord_mem (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (T : ExplicitTable S.D) (x : S.Variable) :
    S.vars.idxOf x ∈ (scopeTableRecord number S T).scope ↔ x ∈ T.scope := by
  simp only [scopeTableRecord, List.mem_map, Finset.mem_sort]
  exact ⟨fun ⟨y, hy, he⟩ => scope_ordinal_injective S he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

private theorem scopeTableRecord_nonempty (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (T : ExplicitTable S.D) :
    (scopeTableRecord number S T).scope ≠ [] ↔ T.scope.Nonempty := by
  constructor
  · intro he
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ he
    obtain ⟨x, hx, _⟩ := List.mem_map.mp hi
    exact ⟨x, (Finset.mem_sort _).mp hx⟩
  · rintro ⟨x, hx⟩
    exact List.ne_nil_of_mem ((scopeTableRecord_mem number S T x).2 hx)

omit [Fintype A] [LinearOrder A] in
set_option backward.isDefEq.respectTransparency false in
private theorem retained_tables_mem (S : Frame.{u,0} w)
    (ts : List (ExplicitTable S.D)) (x : S.Variable) :
    x ∈ LinkedComponentsSpec.retained (explicitTableInstance ts) ↔
      ∃ T ∈ ts, x ∈ T.scope := by
  let I := explicitTableInstance ts
  have hcount : I.constraints.length = ts.length := List.length_map _
  simp only [LinkedComponentsSpec.retained, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have hlt : i.val < ts.length := by simpa [I, explicitTableInstance, TableInstance.Index] using i.isLt
    have hscope : (I.table i).scope = (ts[i.val]'hlt).scope := by
      change (((ts.map ExplicitTable.toTable)[i.val]'i.isLt)).scope = _
      rw [List.getElem_map]
      rfl
    exact ⟨ts[i.val], List.getElem_mem _, hscope ▸ hi⟩
  · rintro ⟨T, ht, hx⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ht
    let j : I.Index := ⟨i.val, hcount.symm ▸ i.isLt⟩
    have hscope : (I.table j).scope = ts[i].scope := by
      simp [I, j, explicitTableInstance, TableInstance.table, List.get_eq_getElem, ExplicitTable.toTable]
    refine ⟨j, ?_⟩
    have hi' : ts[i] = T := hi
    rw [show ((explicitTableInstance ts).table j).scope = ts[i].scope from hscope, hi']
    exact hx

private theorem recordDomain_get (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) :
    (recordOf number S).domains[S.vars.idxOf x]?.getD [] =
      (S.values x).map (fun a => (number a.val).val) := by
  change (S.vars.map _)[S.vars.idxOf x]?.getD [] = _
  rw [List.getElem?_map, List.getElem?_idxOf (scope_vars_mem S x)]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem recordRetained_domain (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun x : s => S.D x.val)) :
    let C := S.retained (fun x : s => x.val) ts
    (recordOf number C).domains =
      ((s.sort (· ≤ ·)).map S.vars.idxOf).map
        (fun i => (recordOf number S).domains[i]?.getD []) := by
  dsimp only
  let C := S.retained (fun x : s => x.val) ts
  have hs : C.vars.map Subtype.val = s.sort (· ≤ ·) := sort_subtype_univ S s
  change C.vars.map _ = _
  rw [← hs, List.map_map, List.map_map]
  apply List.map_congr_left
  intro x _
  exact (recordDomain_get number S x.val).symm

private theorem localIdxOf_map {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (hf : Function.Injective f) (xs : List X) (x : X) :
    (xs.map f).idxOf (f x) = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x
    · subst y
      simp
    · have h' : f y ≠ f x := fun he => h (hf he)
      simp only [List.map_cons, List.idxOf_cons_ne _ h, List.idxOf_cons_ne _ h', ih]

set_option backward.isDefEq.respectTransparency false in
private theorem recordRetained_table (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (s : Finset S.Variable)
    (ts : List (ExplicitTable fun x : s => S.D x.val))
    (T : ExplicitTable S.D) (h : T.scope ⊆ s) :
    let C := S.retained (fun x : s => x.val) ts
    scopeTableRecord number C (LearningSpec.copyExplicit T s h) =
      { scopeTableRecord number S T with
          scope := (scopeTableRecord number S T).scope.map
            ((s.sort (· ≤ ·)).map S.vars.idxOf).idxOf } := by
  dsimp only
  let C := S.retained (fun x : s => x.val) ts
  have hs : C.vars.map Subtype.val = s.sort (· ≤ ·) := sort_subtype_univ S s
  let f : C.Variable → Nat := fun x => S.vars.idxOf x.val
  have hf : Function.Injective f := fun x y h => Subtype.ext (scope_ordinal_injective S h)
  have hkept : (s.sort (· ≤ ·)).map S.vars.idxOf = C.vars.map f := by
    rw [← hs, List.map_map]
    rfl
  have hscope : (T.scope.subtype (· ∈ s) |>.sort (· ≤ ·)).map f =
      (scopeTableRecord number S T).scope := by
    unfold scopeTableRecord
    change List.map (S.vars.idxOf ∘ Subtype.val) _ = _
    rw [← List.map_map, sort_scope_subtype S T s h]
  change (⟨((T.scope.subtype (· ∈ s)).sort (· ≤ ·)).map C.vars.idxOf,
    (ofLex (tableKey (LearningSpec.copyExplicit T s h))).2.map _⟩ : TableRecord) =
    ⟨_, _⟩
  rw [copyExplicit_rowKeys S T s h, hkept, ← hscope, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  exact (localIdxOf_map f hf C.vars x).symm

private theorem scopeUsed_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x : S.Variable) :
    scopeUsed (recordOf number S) (S.vars.idxOf x) = LearningSpec.uses S.tables x := by
  apply Bool.eq_iff_iff.mpr
  change ((S.tables.map (scopeTableRecord number S)).any _ = true) ↔ _
  simp [LearningSpec.uses, List.any_eq_true, scopeTableRecord_mem]

private theorem scopeEdge_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (x y : S.Variable) :
    AffineComponentWordsSpec.scopeEdge (recordOf number S) (S.vars.idxOf x) (S.vars.idxOf y) =
      LearningSpec.scopeEdge S.tables x y := by
  apply Bool.eq_iff_iff.mpr
  change (S.vars.idxOf x != S.vars.idxOf y) &&
    ((S.tables.map (scopeTableRecord number S)).any _) = true ↔ _
  simp [LearningSpec.scopeEdge, List.any_eq_true, scopeTableRecord_mem,
    (scope_ordinal_injective S).eq_iff]

private theorem reachRounds_map_mem {X Y : Type} [DecidableEq X] [DecidableEq Y]
    (verts : List X) (f : X → Y) (hf : Function.Injective f)
    (edge : X → X → Bool) (edge' : Y → Y → Bool)
    (he : ∀ a b, edge' (f a) (f b) = edge a b) (root : X) (n : Nat) (x : X) :
    f x ∈ AffineComponentWordsSpec.reachRounds (verts.map f) edge' (f root) n ↔
      x ∈ AffineComponentWordsSpec.reachRounds verts edge root n := by
  induction n generalizing x with
  | zero => simp [AffineComponentWordsSpec.reachRounds, hf.eq_iff]
  | succ n ih =>
    simp only [AffineComponentWordsSpec.reachRounds, List.mem_filter, List.mem_map,
      hf.eq_iff, exists_eq_right, Bool.or_eq_true, List.contains_iff_mem,
      List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨hx, h | ⟨_, ⟨b, hb, rfl⟩, hab, hb'⟩⟩
      · exact ⟨hx, Or.inl ((ih x).mp h)⟩
      · exact ⟨hx, Or.inr ⟨b, hb, he x b ▸ hab, (ih b).1 hb'⟩⟩
    · rintro ⟨hx, h | ⟨b, hb, hab, hb'⟩⟩
      · exact ⟨hx, Or.inl ((ih x).mpr h)⟩
      · exact ⟨hx, Or.inr ⟨f b, ⟨b, hb, rfl⟩, (he x b).symm ▸ hab, (ih b).2 hb'⟩⟩

private theorem scopeReached_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (root x : S.Variable) :
    S.vars.idxOf x ∈ reach (List.range (recordOf number S).domains.length)
        (AffineComponentWordsSpec.scopeEdge (recordOf number S)) (S.vars.idxOf root) ↔
      x ∈ LearningSpec.reachedScope S.tables root := by
  have hlen : (recordOf number S).domains.length = S.vars.length := List.length_map _
  have hcard : S.vars.length = Fintype.card S.Variable := by simp [Frame.vars]
  have huniv : S.vars.toFinset = Finset.univ := by simp [Frame.vars]
  unfold reach LearningSpec.reachedScope
  rw [hlen, ← scope_ordinal_range S, List.length_map]
  rw [reachRounds_map_mem S.vars S.vars.idxOf (scope_ordinal_injective S)
    (LearningSpec.scopeEdge S.tables) _ (scopeEdge_recordOf number S)]
  rw [← List.mem_toFinset, reachList_toFinset, hcard, huniv]

private theorem scopeTables_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (root : S.Variable) :
    scopeTables (recordOf number S) (S.vars.idxOf root) =
      (LearningSpec.explicitPart S.tables root).map (scopeTableRecord number S) := by
  change ((S.tables.map (scopeTableRecord number S)).filter _) = _
  rw [List.filter_map]
  unfold LearningSpec.explicitPart
  congr 1
  apply congrArg (fun f => S.tables.filter f)
  funext T
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, scopeTableRecord_nonempty, List.all_eq_true,
    List.contains_iff_mem, LearningSpec.inComponent, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h x hx
    exact (scopeReached_recordOf number S root x).mp
      (h _ ((scopeTableRecord_mem number S T x).mpr hx))
  · intro h i hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
    exact (scopeReached_recordOf number S root x).mpr (h ((Finset.mem_sort _).mp hx))

private theorem retainedOrdinals_recordOf (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (root : S.Variable) :
    retainedOrdinals (recordOf number S) (S.vars.idxOf root) = componentOrdinals S root := by
  have hlen : (recordOf number S).domains.length = S.vars.length := List.length_map _
  unfold retainedOrdinals componentOrdinals
  rw [hlen, ← scope_ordinal_range S, scopeTables_recordOf, List.filter_map]
  congr 1
  apply congrArg (fun f => S.vars.filter f)
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [LearningSpec.usedComponent, retained_tables_mem S, List.any_eq_true, scopeTableRecord_mem]

omit [Fintype A] [LinearOrder A] in
private theorem componentOrdinals_sort (S : Frame.{u,0} w) (root : S.Variable) :
    componentOrdinals S root =
      ((LearningSpec.usedComponent S.tables root).sort (· ≤ ·)).map S.vars.idxOf := by
  unfold componentOrdinals
  congr 1
  let s := LearningSpec.usedComponent S.tables root
  have hpair : S.vars.SortedLT := List.sortedLT_iff_nodup_and_sortedLE.mpr
    ⟨Finset.sort_nodup _ _, (Finset.pairwise_sort _ _).sortedLE⟩
  have hsort : (s.sort (· ≤ ·)).SortedLT := List.sortedLT_iff_nodup_and_sortedLE.mpr
    ⟨Finset.sort_nodup _ _, (Finset.pairwise_sort _ _).sortedLE⟩
  refine List.Subset.antisymm_of_sortedLT ?_ ?_
    ((hpair.pairwise.filter _).sortedLT) hsort
  · simp only [List.subset_def, List.mem_filter, decide_eq_true_eq, Finset.mem_sort]
    exact fun {_} h => h.2
  · simp only [List.subset_def, List.mem_filter, decide_eq_true_eq, Finset.mem_sort]
    exact fun {x} hx => ⟨scope_vars_mem S x, hx⟩

set_option backward.isDefEq.respectTransparency false in
private theorem recordOf_component_tables (number : A ≃ Fin (Fintype.card A))
    (S : Frame.{u,0} w) (root : S.Variable) :
    (recordOf number (componentFrame S root)).tables =
      (scopeTables (recordOf number S) (S.vars.idxOf root)).map
        (relabelTable (componentOrdinals S root)) := by
  rw [scopeTables_recordOf, componentOrdinals_sort, List.map_map]
  let ts := LearningSpec.explicitPart S.tables root
  let s := LearningSpec.usedComponent S.tables root
  let cs := LearningSpec.componentRows S.tables root
  let C := componentFrame S root
  change cs.map (scopeTableRecord number C) = ts.map _
  have hlen : cs.length = ts.length := by
    unfold cs LearningSpec.componentRows LearningSpec.relabelExplicit
    exact List.length_pmap
  apply List.ext_getElem (by simpa only [List.length_map] using hlen)
  intro i hi hj
  rw [List.getElem_map, List.getElem_map]
  have ht : ts[i]'(by simpa only [List.length_map] using hj) ∈ ts := List.getElem_mem _
  have hsubset : (ts[i]'(by simpa only [List.length_map] using hj)).scope ⊆ s := by
    intro x hx
    exact (retained_tables_mem S ts x).mpr ⟨_, ht, hx⟩
  have hcopy : cs[i]'(by simpa only [List.length_map] using hi) =
      LearningSpec.copyExplicit (ts[i]'(by simpa only [List.length_map] using hj)) s hsubset := by
    simp only [cs, LearningSpec.componentRows, LearningSpec.relabelExplicit, List.getElem_pmap]
    rfl
  exact (congrArg (fun T : ExplicitTable (fun x : s => S.D x.val) =>
    scopeTableRecord number C T) hcopy).trans (recordRetained_table number S s cs _ hsubset)

/-- The retained frame and original ordinals agree with the typed learning component. -/
theorem scopeRecordCorrect : ScopeRecordCorrectStatement := by
  intro A _ _ m w number S root
  have hused := scopeUsed_recordOf number S root
  refine ⟨hused, ?_⟩
  have hlt : S.vars.idxOf root < (recordOf number S).domains.length := by
    change S.vars.idxOf root < (S.vars.map _).length
    rw [List.length_map]
    exact List.idxOf_lt_length_of_mem (scope_vars_mem S root)
  simp only [retainedRecord, hlt, decide_true, Bool.true_and, hused]
  cases h : LearningSpec.uses S.tables root with
  | false => rfl
  | true =>
    simp only [ite_true]
    rw [retainedOrdinals_recordOf]
    have hdom : (componentOrdinals S root).map
        (fun i => (recordOf number S).domains[i]?.getD []) =
        (recordOf number (componentFrame S root)).domains := by
      rw [componentOrdinals_sort]
      exact (recordRetained_domain number S _ _).symm
    have htab := (recordOf_component_tables number S root).symm
    rw [hdom, htab]

end ScopeCopy
end AffineComponentWords
end TopicsUA.CSP


namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec

theorem reachScanCorrect : ReachScanCorrect := reachList_toFinset_scan

theorem wordCorrect : WordCorrectStatement := wordCorrect_of_records scopeRecordCorrect valueRecordCorrect

abbrev reachRounds := @AffineComponentWordsSpec.reachRounds
abbrev componentOrdinals := @AffineComponentWordsSpec.componentOrdinals
abbrev retainedWord := AffineComponentWordsSpec.retainedWord
abbrev linkedWord := AffineComponentWordsSpec.linkedWord
abbrev rootsWord := AffineComponentWordsSpec.rootsWord
abbrev capsWord := AffineComponentWordsSpec.capsWord

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec TimeModelSpec FrameEncodingSpec

section Framing

open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def acceptBitTag (input : Word) : Word :=
  if input = [true] then [true] else []

private theorem acceptBitTagTime : polyTime id id acceptBitTag := by
  refine FrameEncoding.ControlSummary.boundedLookup 1 _ [] ?_ (fun _ => Or.inr rfl)
  intro input h
  have hne : input ≠ [true] := by rintro rfl; simp at h
  simp [acceptBitTag, hne]

/-- The frame parser on all words. Successful parsing preserves the exact
canonical syntax word, which serves as the encoded argument of a typed subroutine. -/
theorem frameEnvelopeTime :
    polyTime id (fun r : Option FrameRecord => frameReply (r.map writeRecord)) readRecord := by
  have hpair := FrameEncoding.RetainedPair.mapPair (prependTime [true]) acceptBitTagTime
  have hs : polyTime id separatePair (fun input => (input, FrameEncoding.RecordSyntax.checkSyntax input)) :=
    FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) FrameEncoding.RecordSyntax.syntaxTime
  have h := FrameWordScans.polyTime_comp hs
    (FrameWordScans.polyTime_comp hpair FrameEncoding.RetainedPair.selectPayloadTime)
  refine FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  unfold FrameEncoding.RecordSyntax.checkSyntax FrameEncoding.RetainedPair.selectPayload acceptBitTag
  cases hr : readRecord input with
  | none => simp [hr, frameReply, TimeModelSpec.decisionBit]
  | some R =>
    have hR := FrameEncoding.recordRoundTrip.2 input R hr
    simp [hr, hR, frameReply, TimeModelSpec.decisionBit]

/-- Run a typed frame routine on a syntax-checked bit word. -/
theorem frameReplyTime {f : FrameRecord → Word} (hf : polyTime writeRecord id f) :
    polyTime id id (fun input => frameReply ((readRecord input).map f)) := by
  have hm : polyTime (fun r : Option FrameRecord => frameReply (r.map writeRecord)) frameReply
      (Option.map f) :=
    FrameEncoding.RetainedPair.reencode (id : Option FrameRecord → Option FrameRecord)
      (fun r => by cases r <;> rfl) (fun r => by cases r <;> rfl)
      (FrameEncoding.RetainedPair.mapOptionalTime hf)
  exact FrameEncoding.RetainedPair.reencode (id : Word → Word)
    (fun _ => rfl) (fun _ => rfl) (FrameWordScans.polyTime_comp frameEnvelopeTime hm)

end Framing

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

namespace RootScan
open AffineComponentWordsSpec FrameEncodingSpec FrameWordScansSpec TimeModelSpec
open Turing
open Function (update)
open Polynomial (C X)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readUnary_token_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

private inductive Port
  | source | domains | values | ordinal | copy | buffer | accum | count | out
  deriving DecidableEq, Fintype

private inductive Label
  | domainCount | domainInc | nextDomain | valueCount | valueInc | nextValue | bumpOrdinal
  | copyOrdinal | restoreOrdinal | emitOrdinal | ordinalEnd | token | tokenInc | tokenEnd | rootInc
  | checkEnd | clearOrdinal | emitRoots | emitDelimiter | emitCount | stop
  deriving Fintype

private def code : Label → Instruction Port Label
  | .domainCount => .pop .source (unaryNext .domainInc .nextDomain .stop)
  | .domainInc => .push .domains true .domainCount
  | .nextDomain => .pop .domains (fun b => if b.isSome then .valueCount else .checkEnd)
  | .valueCount => .pop .source (unaryNext .valueInc .nextValue .stop)
  | .valueInc => .push .values true .valueCount
  | .nextValue => .pop .values (fun b => if b.isSome then .copyOrdinal else .bumpOrdinal)
  | .bumpOrdinal => .push .ordinal true .nextDomain
  | .copyOrdinal => .duplicate .ordinal .copy .buffer (by decide) (by decide) (by decide) .restoreOrdinal
  | .restoreOrdinal => .transfer .copy .ordinal (by decide) .emitOrdinal
  | .emitOrdinal => .transfer .buffer .accum (by decide) .ordinalEnd
  | .ordinalEnd => .push .accum false .token
  | .token => .pop .source (unaryNext .tokenInc .tokenEnd .stop)
  | .tokenInc => .push .accum true .token
  | .tokenEnd => .push .accum false .rootInc
  | .rootInc => .push .count true .nextValue
  | .checkEnd => .discard .source .clearOrdinal
  | .clearOrdinal => .discard .ordinal .emitRoots
  | .emitRoots => .transfer .accum .out (by decide) .emitDelimiter
  | .emitDelimiter => .push .out false .emitCount
  | .emitCount => .transfer .count .out (by decide) .stop
  | .stop => .stop

private def stock (source : Word) (domains values ordinal : Nat)
    (accum : Word) (count : Nat) (out : Word := []) : Port → Word
  | .source => source
  | .domains => List.replicate domains true
  | .values => List.replicate values true
  | .ordinal => List.replicate ordinal true
  | .accum => accum
  | .count => List.replicate count true
  | .out => out
  | .copy | .buffer => []

private abbrev cfg (label : Option Label) (reg : Option Bool) (source : Word)
    (domains values ordinal : Nat) (accum : Word) (count : Nat) (out : Word := []) : Config Port Label :=
  ⟨label, reg, stock source domains values ordinal accum count out⟩

@[local simp] private theorem source_update (s : Word) (d v i : Nat) (a : Word) (n : Nat) (o w : Word) :
    update (stock s d v i a n o) Port.source w = stock w d v i a n o := by funext p; cases p <;> rfl

@[local simp] private theorem domain_update (s : Word) (d v i : Nat) (a : Word) (n : Nat) (o : Word) (j : Nat) :
    update (stock s d v i a n o) Port.domains (List.replicate j true) = stock s j v i a n o := by
  funext p; cases p <;> rfl

@[local simp] private theorem value_update (s : Word) (d v i : Nat) (a : Word) (n : Nat) (o : Word) (j : Nat) :
    update (stock s d v i a n o) Port.values (List.replicate j true) = stock s d j i a n o := by
  funext p; cases p <;> rfl

@[local simp] private theorem ordinal_update (s : Word) (d v i : Nat) (a : Word) (n : Nat) (o : Word) (j : Nat) :
    update (stock s d v i a n o) Port.ordinal (List.replicate j true) = stock s d v j a n o := by
  funext p; cases p <;> rfl

@[local simp] private theorem count_update (s : Word) (d v i : Nat) (a : Word) (n : Nat) (o : Word) (j : Nat) :
    update (stock s d v i a n o) Port.count (List.replicate j true) = stock s d v i a j o := by
  funext p; cases p <;> rfl

@[local simp] private theorem accum_update (s : Word) (d v i : Nat) (a : Word) (n : Nat) (o w : Word) :
    update (stock s d v i a n o) Port.accum w = stock s d v i w n o := by
  funext p; cases p <;> rfl

@[local simp] private theorem output_update (s : Word) (d v i : Nat) (a : Word) (n : Nat) (o w : Word) :
    update (stock s d v i a n o) Port.out w = stock s d v i a n w := by
  funext p; cases p <;> rfl

private theorem rootRuns (d v i j n : Nat) (tail acc : Word) (reg : Option Bool) :
    Runs code (cfg (some .nextValue) reg (unary j ++ tail) d (v + 1) i acc n)
      (cfg (some .nextValue) (some false) tail d v i
        ((writeRoot (i,j)).reverse ++ acc) (n + 1)) (3 * i + 2 * j + 8) := by
  have enter : Runs code (cfg (some .nextValue) reg (unary j ++ tail) d (v + 1) i acc n)
      (cfg (some .copyOrdinal) (some true) (unary j ++ tail) d v i acc n) 1 := by
    apply Runs.one
    simp [compile, code, stock, List.replicate_succ]
  let oc := List.replicate i true ++ acc
  have move : ExactRuns code
      (cfg (some .copyOrdinal) (some true) (unary j ++ tail) d v i acc n)
      (cfg (some .ordinalEnd) none (unary j ++ tail) d v i oc n) (3 * (i + 1)) := by
    simpa only [stock, accum_update, List.length_replicate] using
      copy_runs code Port.ordinal Port.accum Port.copy Port.buffer
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .copyOrdinal .restoreOrdinal .emitOrdinal .ordinalEnd rfl rfl rfl
        (stock (unary j ++ tail) d v i acc n []) rfl rfl (some true)
  have delim : Runs code (cfg (some .ordinalEnd) none (unary j ++ tail) d v i oc n)
      (cfg (some .token) none (unary j ++ tail) d v i (false :: oc) n) 1 := by
    apply Runs.one
    simp [compile, code, stock]
  have hj : readUnary (unary j ++ tail) = some (j, tail) := readUnary_exact.mpr rfl
  let pref := List.replicate j true ++ false :: oc
  have read : Runs code (cfg (some .token) none (unary j ++ tail) d v i (false :: oc) n)
      (cfg (some .tokenEnd) (some false) tail d v i pref n) (2 * j + 1) := by
    simpa only [source_update, accum_update, show stock [] d v i (false :: oc) n [] Port.accum =
      false :: oc by rfl] using
      readUnary_token_runs code Port.source Port.accum (by decide)
        .token .tokenInc .tokenEnd .stop rfl rfl (stock [] d v i (false :: oc) n []) none hj
  have endToken : Runs code (cfg (some .tokenEnd) (some false) tail d v i pref n)
      (cfg (some .rootInc) (some false) tail d v i (false :: pref) n) 1 := by
    apply Runs.one
    simp [compile, code, stock]
  have rootInc : Runs code (cfg (some .rootInc) (some false) tail d v i (false :: pref) n)
      (cfg (some .nextValue) (some false) tail d v i (false :: pref) (n + 1)) 1 := by
    apply Runs.one
    simp [compile, code, stock, ← List.replicate_succ]
  have he : false :: pref = (writeRoot (i,j)).reverse ++ acc := by
    simp [pref, oc, writeRoot, unary, List.reverse_append, List.reverse_replicate, List.append_assoc]
  have h := ((((enter.append (move.bounded le_rfl)).append delim).append read).append endToken)
  rw [← he]
  exact (h.append rootInc).mono (by omega)


private def rootBlock (i : Nat) (ds : List Nat) : Word :=
  ds.flatMap fun a => writeRoot (i, a)

private theorem valuesRuns (ds : List Nat) (d i n : Nat) (tail acc : Word) (reg : Option Bool) :
    Runs code (cfg (some .nextValue) reg (ds.flatMap unary ++ tail) d ds.length i acc n)
      (cfg (some .bumpOrdinal) none tail d 0 i ((rootBlock i ds).reverse ++ acc) (n + ds.length))
      (1 + (3 * i + 8) * (ds.flatMap unary).length) := by
  induction ds generalizing n acc reg with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, List.nil_append, List.reverse_nil, rootBlock,
      Nat.mul_zero, Nat.add_zero]
    apply Runs.one
    simp [compile, code, stock]
  | cons j ds ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc]
    have hfirst := rootRuns d ds.length i j n (ds.flatMap unary ++ tail) acc reg
    have hrest := ih (n + 1) ((writeRoot (i,j)).reverse ++ acc) (some false)
    have e1 : n + 1 + ds.length = n + (ds.length + 1) := by omega
    rw [e1] at hrest
    have h := hfirst.append hrest
    simp only [rootBlock, List.flatMap_cons, List.reverse_append, List.append_assoc,
      List.length_append] at h ⊢
    apply h.mono
    simp only [unary, List.length_append, List.length_replicate, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.mul_add]
    have hj : 2 * j ≤ (3 * i + 8) * j := Nat.mul_le_mul_right _ (by omega)
    omega

private theorem oneDomainRuns (ds : List Nat) (d i n bound : Nat) (hi : i ≤ bound)
    (tail acc : Word) (reg : Option Bool) :
    Runs code (cfg (some .nextDomain) reg (writeList unary ds ++ tail) (d + 1) 0 i acc n)
      (cfg (some .nextDomain) none tail d 0 (i + 1) ((rootBlock i ds).reverse ++ acc)
        (n + ds.length))
      ((3 * bound + 12) * (writeList unary ds).length) := by
  have enter : Runs code
      (cfg (some .nextDomain) reg (writeList unary ds ++ tail) (d + 1) 0 i acc n)
      (cfg (some .valueCount) (some true) (writeList unary ds ++ tail) d 0 i acc n) 1 := by
    apply Runs.one
    simp [compile, code, stock, List.replicate_succ]
  have parse : readUnary (writeList unary ds ++ tail) =
      some (ds.length, ds.flatMap unary ++ tail) := by
    apply readUnary_exact.mpr
    simp only [writeList, List.append_assoc]
  have read : Runs code
      (cfg (some .valueCount) (some true) (writeList unary ds ++ tail) d 0 i acc n)
      (cfg (some .nextValue) (some false) (ds.flatMap unary ++ tail) d ds.length i acc n)
      (2 * ds.length + 1) := by
    simpa only [source_update, value_update,
      show stock [] d 0 i acc n [] Port.values = [] by rfl, List.append_nil] using
      readUnary_token_runs code Port.source Port.values (by decide)
        .valueCount .valueInc .nextValue .stop rfl rfl (stock [] d 0 i acc n []) (some true) parse
  have run := valuesRuns ds d i n tail acc (some false)
  let nextAcc := (rootBlock i ds).reverse ++ acc
  have bump : Runs code (cfg (some .bumpOrdinal) none tail d 0 i nextAcc (n + ds.length))
      (cfg (some .nextDomain) none tail d 0 (i + 1) nextAcc (n + ds.length)) 1 := by
    apply Runs.one
    simp [compile, code, stock, ← List.replicate_succ]
  refine (((enter.append read).append run).append bump).mono ?_
  simp only [writeList, unary, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.mul_add]
  have hlen : 2 * ds.length ≤ (3 * bound + 12) * ds.length :=
    Nat.mul_le_mul_right _ (by omega)
  have htok : (3 * i + 8) * (ds.flatMap unary).length ≤
      (3 * bound + 12) * (ds.flatMap unary).length :=
    Nat.mul_le_mul_right _ (by omega)
  omega

private theorem domainsRuns (ds : List (List Nat)) (i n bound : Nat) (hi : i + ds.length ≤ bound)
    (tail acc : Word) (reg : Option Bool) :
    Runs code
      (cfg (some .nextDomain) reg (ds.flatMap (writeList unary) ++ tail) ds.length 0 i acc n)
      (cfg (some .checkEnd) none tail 0 0 (i + ds.length)
        (((ds.zipIdx i).flatMap fun (xs, j) => rootBlock j xs).reverse ++ acc)
        (n + (ds.map List.length).sum))
      (1 + (3 * bound + 12) * (ds.flatMap (writeList unary)).length) := by
  induction ds generalizing i n acc reg with
  | nil =>
    simp only [List.flatMap_nil, List.length_nil, List.zipIdx_nil, List.nil_append,
      List.reverse_nil, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
    apply Runs.one
    simp [compile, code, stock]
  | cons xs ds ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, List.zipIdx_cons,
      List.reverse_append, List.map_cons, List.sum_cons]
    have hfirst := oneDomainRuns xs ds.length i n bound (by simp at hi; omega)
      (ds.flatMap (writeList unary) ++ tail) acc reg
    have hrest := ih (i + 1) (n + xs.length) (by simp at hi; omega)
      ((rootBlock i xs).reverse ++ acc) none
    have e1 : i + 1 + ds.length = i + (ds.length + 1) := by omega
    have e2 : n + xs.length + (List.map List.length ds).sum = n + (xs.length + (List.map List.length ds).sum) :=
      Nat.add_assoc .. 
    rw [e1, e2] at hrest
    have h := hfirst.append hrest
    simp only [List.length_append, Nat.mul_add] at h ⊢
    exact h.mono (by omega)


private theorem finishRuns (tail acc : Word) (i n : Nat) :
    Runs code (cfg (some .checkEnd) none tail 0 0 i acc n)
      (cfg none none [] 0 0 0 [] 0 (unary n ++ acc.reverse))
      (tail.length + i + acc.length + n + 6) := by
  have clearS : ExactRuns code (cfg (some .checkEnd) none tail 0 0 i acc n)
      (cfg (some .clearOrdinal) none [] 0 0 i acc n) (tail.length + 1) := by
    simpa only [source_update, stock] using
      discard_runs code Label.checkEnd Label.clearOrdinal Port.source rfl
        (stock tail 0 0 i acc n []) none
  have clearO : ExactRuns code (cfg (some .clearOrdinal) none [] 0 0 i acc n)
      (cfg (some .emitRoots) none [] 0 0 0 acc n) (i + 1) := by
    have hz : ([] : Word) = List.replicate 0 true := rfl
    simpa only [stock, hz, ordinal_update, List.length_replicate] using
      discard_runs code Label.clearOrdinal Label.emitRoots Port.ordinal rfl
        (stock [] 0 0 i acc n []) none
  have emitB : ExactRuns code (cfg (some .emitRoots) none [] 0 0 0 acc n)
      (cfg (some .emitDelimiter) none [] 0 0 0 [] n acc.reverse) (acc.length + 1) := by
    simpa only [stock, accum_update, output_update, List.append_nil] using
      transfer_runs code Label.emitRoots Label.emitDelimiter Port.accum Port.out (by decide)
        rfl (stock [] 0 0 0 acc n []) none
  have delimiter : Runs code (cfg (some .emitDelimiter) none [] 0 0 0 [] n acc.reverse)
      (cfg (some .emitCount) none [] 0 0 0 [] n (false :: acc.reverse)) 1 := by
    apply Runs.one
    simp [compile, code, stock]
  have emitN : ExactRuns code
      (cfg (some .emitCount) none [] 0 0 0 [] n (false :: acc.reverse))
      (cfg (some .stop) none [] 0 0 0 [] 0 (unary n ++ acc.reverse)) (n + 1) := by
    have hz : update (stock [] 0 0 0 [] n (false :: acc.reverse)) Port.count [] =
        stock [] 0 0 0 [] 0 (false :: acc.reverse) := count_update _ _ _ _ _ _ _ 0
    have hw : unary n ++ acc.reverse = List.replicate n true ++ false :: acc.reverse := by
      simp [unary, List.append_assoc]
    simpa only [stock, hz, output_update, List.length_replicate, List.reverse_replicate, hw] using
      transfer_runs code Label.emitCount Label.stop Port.count Port.out (by decide)
        rfl (stock [] 0 0 0 [] n (false :: acc.reverse)) none
  have stop : Runs code (cfg (some .stop) none [] 0 0 0 [] 0 (unary n ++ acc.reverse))
      (cfg none none [] 0 0 0 [] 0 (unary n ++ acc.reverse)) 1 := Runs.one rfl
  exact (((((clearS.bounded le_rfl).append (clearO.bounded le_rfl)).append
    (emitB.bounded le_rfl)).append delimiter).append (emitN.bounded le_rfl)).append stop |>.mono
      (by omega)

private theorem rootCount (ds : List (List Nat)) (i : Nat) :
    ((ds.zipIdx i).flatMap fun (xs, j) => xs.map (fun a => (j, a))).length =
      (ds.map List.length).sum := by
  induction ds generalizing i with
  | nil => rfl
  | cons xs ds ih => simp [List.zipIdx_cons, ih]

private theorem outputWord (R : FrameRecord) :
    writeList writeRoot (valueVertices R) =
      unary (R.domains.map List.length).sum ++
        ((R.domains.zipIdx).flatMap fun (xs, j) => rootBlock j xs) := by
  unfold writeList valueVertices
  rw [rootCount]
  simp only [List.flatMap_assoc, List.flatMap_map, rootBlock]

private theorem rootsRuns (R : FrameRecord) :
    Runs code (cfg (some .domainCount) none (writeRecord R) 0 0 0 [] 0)
      (cfg none none [] 0 0 0 [] 0 (writeList writeRoot (valueVertices R)))
      ((C 150 * (X + 1)^2 : Polynomial Nat).eval (writeRecord R).length) := by
  let n := (writeRecord R).length
  let tail := writeList writeTable R.tables
  let rest := R.domains.flatMap (writeList unary) ++ tail
  let acc := ((R.domains.zipIdx).flatMap fun (xs, j) => rootBlock j xs).reverse
  let count := (R.domains.map List.length).sum
  let d := R.domains.length
  have parse : readUnary (writeRecord R) = some (d, rest) := by
    apply readUnary_exact.mpr
    simp only [writeRecord, writeList, List.append_assoc, d, rest, tail]
  have start : Runs code (cfg (some .domainCount) none (writeRecord R) 0 0 0 [] 0)
      (cfg (some .nextDomain) (some false) rest d 0 0 [] 0) (2 * d + 1) := by
    simpa only [source_update, domain_update,
      show stock [] 0 0 0 [] 0 [] Port.domains = [] by rfl, List.append_nil] using
      readUnary_token_runs code Port.source Port.domains (by decide) .domainCount .domainInc
        .nextDomain .stop rfl rfl (stock [] 0 0 0 [] 0 []) none parse
  have sizeEq : n = d + 1 + (R.domains.flatMap (writeList unary)).length + tail.length := by
    simp only [n, writeRecord, writeList, List.length_append, unary, List.length_replicate,
      List.length_cons, List.length_nil, Nat.zero_add, tail, d]
  let runTime := 1 + (3 * n + 12) * (R.domains.flatMap (writeList unary)).length
  have run : Runs code (cfg (some .nextDomain) (some false) rest d 0 0 [] 0)
      (cfg (some .checkEnd) none tail 0 0 d acc count) runTime := by
    simpa only [runTime, d, rest, acc, count, Nat.zero_add, List.append_nil] using
      domainsRuns R.domains 0 0 n (by omega) tail [] (some false)
  have accBound := run.stackLength_le Port.accum
  change acc.length ≤ 0 + 2 * runTime at accBound
  have countBound := run.stackLength_le Port.count
  change (List.replicate count true).length ≤ 0 + 2 * runTime at countBound
  simp only [List.length_replicate] at countBound
  have hfinish := finishRuns tail acc d count
  have e : unary count ++ acc.reverse = writeList writeRoot (valueVertices R) := by
    rw [outputWord]
    simp [count, acc]
  rw [e] at hfinish
  refine ((start.append run).append hfinish).mono ?_
  have hrunTime : runTime ≤ 1 + (3 * n + 12) * n := by
    apply Nat.add_le_add_left
    exact Nat.mul_le_mul_left _ (by omega)
  change _ ≤ (C 150 * (X + 1)^2 : Polynomial Nat).eval n
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [pow_two]
  nlinarith

/-- The ordered root stream is emitted by one finite-alphabet scan, with
the unary ordinal copied explicitly for each occurrence. -/
theorem payloadTime : polyTime writeRecord id
    (fun R => writeList writeRoot (valueVertices R)) := by
  let tm := machine code Port.source Port.out Label.domainCount
  apply TopicsUA.CSP.FrameWordScans.programMachineTime tm (fun _ => Bool.fintype) (Equiv.refl Bool)
    (Equiv.refl Bool) (C 150 * (X + 1)^2)
  intro R
  change Runs code (initList tm ((writeRecord R).map id))
    (haltList tm ((writeList writeRoot (valueVertices R)).map id)) _
  simp only [List.map_id_fun, id_eq]
  have hi : initList tm (writeRecord R) =
      cfg (some .domainCount) none (writeRecord R) 0 0 0 [] 0 := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : haltList tm (writeList writeRoot (valueVertices R)) =
      cfg none none [] 0 0 0 [] 0 (writeList writeRoot (valueVertices R)) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  rw [hi, ho]
  exact rootsRuns R

end RootScan
end TopicsUA.CSP.AffineComponentWords


namespace TopicsUA.CSP.AffineComponentWords

theorem rootsWordTime : FrameEncodingSpec.RetainingTime rootsWord :=
  FrameEncoding.RetainedPair.retain (frameReplyTime RootScan.payloadTime)

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec
open FrameEncoding.TableScan (prepareState encodeState stepState)
open Polynomial (C X)

namespace PrefixScan

/-- Consume the declared number of records, returning their ordered reports
and the unconsumed suffix. The dictionary is the same for every record. -/
def collect (readOne : Word → Word → Option (Word × Word))
    (input : Option (Word × Word)) : Option (Word × Word) := do
  let (store, records) ← input
  let (count, rest) ← readUnary records
  let (reports, tail) ← readList (readOne store) count rest
  some (FrameWordScans.recordStream reports, tail)

open private encStateSize from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

theorem collectTime (readOne : Word → Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1))
    (hOne : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2)) :
    polyTime optionalPair optionalPair (collect readOne) := by
  open FrameEncoding.TableScan FrameEncoding.RetainedPair FrameEncoding.CountedWordLoop in
  obtain ⟨size, hsize⟩ := encStateSize readOne c hbound
  have hprep : polyTime optionalPair (FrameEncoding.CountedWordLoop.encodeWith encodeState) prepareState :=
    FrameEncoding.RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun _ => rfl) (fun input => by
        unfold FrameEncoding.CountedWordLoop.encodeWith FrameEncoding.CountedWordLoop.encode
        change unary (FrameEncoding.TableScan.prepare input).1 ++ encodeState (prepareState input).2 =
          unary (FrameEncoding.TableScan.prepare input).1 ++ (FrameEncoding.TableScan.prepare input).2
        rw [FrameEncoding.TableScan.prepareState_enc]) FrameEncoding.TableScan.prepareTime
  have hstep := FrameEncoding.TableScan.stepStateTime readOne hOne
  have hloop := FrameEncoding.CountedWordLoop.iterateEncodedTime hstep size hsize
  have hsecond : polyTime (fun p : Word × Word × Word => separatePair (p.1, separatePair p.2))
      separatePair (Prod.snd : Word × Word × Word → Word × Word) :=
    FrameEncoding.RetainedPair.reencode (fun p : Word × Word × Word => (p.1, separatePair p.2))
      (fun _ => rfl) (fun _ => rfl) FrameEncoding.RetainedPair.secondTime
  have hfinish : polyTime encodeState optionalPair
      (Option.map (Prod.snd : Word × Word × Word → Word × Word)) :=
    FrameEncoding.RetainedPair.reencode (id : FrameEncoding.TableScan.ScanState →
      FrameEncoding.TableScan.ScanState) (fun p => by cases p <;> rfl)
      (fun p => by cases p <;> rfl) (FrameEncoding.RetainedPair.mapOptionalTime hsecond)
  have h := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprep hloop) hfinish
  apply FrameEncoding.RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun _ => rfl) ?_ h
  intro input
  simp only [Function.comp_apply, id_eq]
  rw [← show FrameEncoding.TableScan.readState
      (encodeState ((stepState readOne)^[(prepareState input).1] (prepareState input).2)) =
    (stepState readOne)^[(prepareState input).1] (prepareState input).2 by
      cases (stepState readOne)^[(prepareState input).1] (prepareState input).2 with
      | none => rfl
      | some q =>
        obtain ⟨store, written, remaining⟩ := q
        exact FrameEncoding.TableScan.state_decode _ _ _]
  rw [FrameEncoding.TableScan.iteratedState_agrees, FrameEncoding.TableScan.prepareState_enc]
  cases input with
  | none => rfl
  | some p =>
    obtain ⟨store, stream⟩ := p
    unfold collect prepareState FrameEncoding.TableScan.prepare
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases hc : readUnary stream with
    | none => rfl
    | some v =>
      obtain ⟨count, rest⟩ := v
      simp only [Option.bind_some, Option.getD_some]
      rw [FrameEncoding.TableScan.iterate_state]
      cases hh : readList (readOne store) count rest with
      | none => rfl
      | some res =>
        obtain ⟨reports, tail⟩ := res
        simp [FrameEncoding.TableScan.state_decode, FrameWordScans.recordStream]

end PrefixScan

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec FrameEncodingSpec

namespace PrefixScan

open private prependTime readCounted_exact readTable_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact readList_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem collectPlainTime (readOne : Word → Option (Word × Word)) (c : Nat)
    (hbound : ∀ input report tail, readOne input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (input.length + 1))
    (hOne : polyTime id optionalPair readOne) :
    polyTime id optionalPair (fun input => collect (fun _ => readOne) (some ([], input))) := by
  have hsecond : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.2) :=
    FrameWordScans.polyTime_comp FrameEncoding.RetainedPair.secondTime hOne
  have hplain := collectTime (fun _ => readOne) c (by
    intro store input report tail h
    obtain ⟨h₁, h₂⟩ := hbound input report tail h
    exact ⟨h₁, h₂.trans (Nat.mul_le_mul_left c (by omega))⟩) hsecond
  have hprep : polyTime id optionalPair (fun input : Word => some (([] : Word), input)) :=
    FrameEncoding.RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
      (f := fun w : Word => [true, false] ++ w) (fun _ => rfl) (fun _ => rfl)
      (prependTime [true, false])
  exact FrameWordScans.polyTime_comp hprep hplain

def unaryLists (input : Word) : Option (Word × Word) :=
  collect (fun _ => FrameEncoding.TablePrefix.splitScope) (some ([], input))

def tables (input : Word) : Option (Word × Word) :=
  collect (fun _ => FrameEncoding.TablePrefix.split) (some ([], input))

private theorem splitScope_exact {input scope tail : Word} :
    FrameEncoding.TablePrefix.splitScope input = some (scope, tail) ↔
      ∃ xs : List Nat, scope = writeList unary xs ∧ input = scope ++ tail := by
  constructor
  · intro h
    obtain ⟨⟨xs, suffix⟩, hx, hs⟩ := Option.map_eq_some_iff.mp h
    cases hs
    exact ⟨xs, rfl, (readCounted_exact readUnary_exact xs _ _).mp hx⟩
  · rintro ⟨xs, rfl, rfl⟩
    unfold FrameEncoding.TablePrefix.splitScope
    rw [(readCounted_exact readUnary_exact xs _ _).mpr rfl]
    rfl

private theorem splitTable_exact {input table tail : Word} :
    FrameEncoding.TablePrefix.split input = some (table, tail) ↔
      ∃ T : TableRecord, table = writeTable T ∧ input = table ++ tail := by
  constructor
  · intro h
    obtain ⟨⟨T, suffix⟩, ht, hs⟩ := Option.map_eq_some_iff.mp h
    cases hs
    exact ⟨T, rfl, readTable_exact.mp ht⟩
  · rintro ⟨T, rfl, rfl⟩
    unfold FrameEncoding.TablePrefix.split
    rw [readTable_exact.mpr rfl]
    rfl

theorem unaryListsTime : polyTime id optionalPair unaryLists := by
  apply collectPlainTime FrameEncoding.TablePrefix.splitScope 1 ?_ FrameEncoding.TablePrefix.splitScopeTime
  intro input report tail h
  obtain ⟨_, _, rfl⟩ := splitScope_exact.mp h
  simp
  omega

theorem tablesTime : polyTime id optionalPair tables := by
  apply collectPlainTime FrameEncoding.TablePrefix.split 1 ?_ FrameEncoding.TablePrefix.splitTime
  intro input report tail h
  obtain ⟨_, _, rfl⟩ := splitTable_exact.mp h
  simp
  omega

private theorem collect_written {X : Type} (write : X → Word)
    (read : Word → Option (Word × Word))
    (hexact : ∀ (x : X) (tail : Word), read (write x ++ tail) = some (write x, tail))
    (xs : List X) (tail : Word) :
    collect (fun _ => read) (some ([], writeList write xs ++ tail)) =
      some (FrameWordScans.recordStream (xs.map write), tail) := by
  have hread : ∀ (ys : List X) (tail : Word),
      readList read ys.length (ys.flatMap write ++ tail) = some (ys.map write, tail) := by
    intro ys tail
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList,
        hexact, Option.bind_eq_bind, Option.bind_some, ih, List.map_cons, Option.pure_def]
  unfold collect writeList
  rw [show (unary xs.length ++ xs.flatMap write) ++ tail =
    unary xs.length ++ (xs.flatMap write ++ tail) from List.append_assoc ..]
  simp [readUnary_exact.mpr rfl, hread]

theorem unaryLists_written (ds : List (List Nat)) (tail : Word) :
    unaryLists (writeList (writeList unary) ds ++ tail) =
      some (FrameWordScans.recordStream (ds.map (writeList unary)), tail) :=
  collect_written _ _ (fun xs _rest => splitScope_exact.mpr ⟨xs, rfl, rfl⟩) ds tail

theorem tables_written (Ts : List TableRecord) (tail : Word) :
    tables (writeList writeTable Ts ++ tail) =
      some (FrameWordScans.recordStream (Ts.map writeTable), tail) :=
  collect_written _ _ (fun T _rest => splitTable_exact.mpr ⟨T, rfl, rfl⟩) Ts tail

theorem frameFieldsTime :
    polyTime writeRecord
      (fun p : Word × Word => optionalPair (some p))
      (fun R => (FrameWordScans.recordStream (R.domains.map (writeList unary)),
        writeList writeTable R.tables)) :=
  FrameEncoding.RetainedPair.reencode writeRecord (fun _ => rfl)
    (fun _R => congrArg optionalPair (unaryLists_written _ _).symm) unaryListsTime

end PrefixScan

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec (polyTime unary)
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (writeCounted)
open FrameEncoding

namespace OrderedWordScan

private theorem identityTime : polyTime (id : Word → Word) id id := by
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)

def listWord (xs : List Word) : Word := writeCounted xs

def inputWord (p : Word × List Word) : Word := separatePair (p.1, listWord p.2)

private def readReport (report : Word × Word → Word) (store input : Word) :
    Option (Word × Word) := do
  let (head, tail) ← unpairWords input
  pure (report (store, head), tail)

set_option backward.isDefEq.respectTransparency false in
private theorem readReportTime (report : Word × Word → Word)
    (hReport : polyTime separatePair id report) :
    polyTime separatePair optionalPair (fun p : Word × Word => readReport report p.1 p.2) := by
  let staged (p : Word × (Word × Word)) := separatePair (p.1, separatePair p.2)
  have hLeft : polyTime staged separatePair (fun p : Word × Word × Word => (p.1, p.2.1)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl)
      (ScopeMask.pairFirst id id)
  have hRight : polyTime staged id (fun p : Word × Word × Word => p.2.2) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime
  have hActive : polyTime staged separatePair
      (fun p : Word × Word × Word => (report (p.1, p.2.1), p.2.2)) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      (polyTime_comp hLeft hReport) hRight
  have hParse : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, unpairWords p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl)
        TopicsUA.CSP.unpairWords_polyTime)
  have hPromote : polyTime separatePair optionalPair
      (fun p : Word × Word => (unpairWords p.2).map fun v => (p.1, separatePair v)) :=
    polyTime_comp hParse RetainedPair.promoteOptionalTime
  let parsed (p : Word × Word) : Option (Word × Word × Word) :=
    (unpairWords p.2).map fun (head, tail) => (p.1, head, tail)
  let opt (p : Option (Word × Word × Word)) := (p.map fun a => true :: staged a).getD []
  have hAsTriple : polyTime separatePair opt parsed := by
    apply RetainedPair.reencode (id : Word × Word → Word × Word)
      (fun _ => rfl) ?_ hPromote
    rintro ⟨store, input⟩
    cases h : unpairWords input <;> simp [opt, parsed, staged, h, TimeModelSpec.optionalPair]
  have hOpt := RetainedPair.mapOptionalTime hActive
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp hAsTriple hOpt)
  rintro ⟨store, input⟩
  cases h : unpairWords input <;> simp [readReport, parsed, h, TimeModelSpec.optionalPair]

private theorem readReport_bound (report : Word × Word → Word) (c : Nat)
    (hbound : ∀ store head, (report (store, head)).length ≤ c * (store.length + head.length + 1))
    (store input reply tail : Word) (h : readReport report store input = some (reply, tail)) :
    tail.length ≤ input.length ∧ reply.length ≤ c * (store.length + input.length + 1) := by
  unfold readReport at h
  obtain ⟨⟨head, rest⟩, hparse, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  rw [← (TopicsUA.CSP.unpairWords_exact input head tail).mp hparse, pairWords_length]
  refine ⟨by omega, (hbound store head).trans ?_⟩
  exact Nat.mul_le_mul_left c (by omega)

private theorem readReport_stream (report : Word × Word → Word) (store : Word) (xs : List Word) :
    TimeModelSpec.readList (readReport report store) xs.length (recordStream xs) =
      some (xs.map (fun x => report (store, x)), []) := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    have h : unpairWords (recordStream (head :: xs)) = some (head, recordStream xs) := by
      apply (TopicsUA.CSP.unpairWords_exact _ _ _).mpr
      simp [recordStream, TimeModelSpec.pairWords, List.append_assoc]
    simp [TimeModelSpec.readList, readReport, h, ih]

open private TopicsUA.CSP.readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
private theorem collectMapped_agrees (report : Word × Word → Word) (store : Word) (xs : List Word) :
    TableScan.collect (readReport report) (some (store, listWord xs)) =
      some (store, recordStream (xs.map fun x => report (store, x))) := by
  have hparse : TimeModelSpec.readUnary (listWord xs) = some (xs.length, recordStream xs) :=
    TopicsUA.CSP.readUnary_encode _ _
  simp [TableScan.collect, hparse, readReport_stream]

/-- A malformed counted stream yields an empty reply. Complete streams
produce the same length-framed reports as a successful sequential scan. -/
def mappedRaw (report : Word × Word → Word) (p : Word × Word) : Word :=
  ((TableScan.collect (readReport report) (some p)).map Prod.snd).getD []

theorem mappedRawTime (report : Word × Word → Word) (c : Nat)
    (hReport : polyTime separatePair id report)
    (hbound : ∀ store head, (report (store, head)).length ≤ c * (store.length + head.length + 1)) :
    polyTime separatePair id (mappedRaw report) := by
  let arg (p : Word × Word) := some p
  have hcollect : polyTime optionalPair optionalPair (TableScan.collect (readReport report)) :=
    TableScan.collectTypedTime (readReport report) c (readReport_bound report c hbound)
      (TableScan.stepStateTime _ (readReportTime report hReport))
  have hprefix : polyTime separatePair (fun p => true :: separatePair p) (id : Word × Word → _) := by
    have h : polyTime (id : Word → Word) id (fun v => true :: v) := by
      have h := BoundedPrefix.time 0 0 (fun _ => some ([] : Word)) (fun _ _ _ h => by cases h; simp)
      exact h
    exact RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) h
  have hcol : polyTime (fun p => true :: separatePair p) optionalPair
      (fun p => TableScan.collect (readReport report) (arg p)) :=
    RetainedPair.reencode arg (fun _ => rfl) (fun _ => rfl) hcollect
  have hGet : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) := by
    refine RetainedPair.reencode (id : Option (Word × Word) → _) (fun p => ?_)
      (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
    cases p <;> rfl
  exact RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp (polyTime_comp hprefix hcol) hGet)

theorem mappedRaw_agrees (report : Word × Word → Word) (store : Word) (xs : List Word) :
    mappedRaw report (store, listWord xs) = recordStream (xs.map (fun x => report (store, x))) := by
  simp [mappedRaw, collectMapped_agrees]

/-- Perform one checked report computation on each framed record, retaining
the caller's store and producing reports in the original stream order. -/
theorem mappedTime (report : Word × Word → Word) (c : Nat)
    (hReport : polyTime separatePair id report)
    (hbound : ∀ store head, (report (store, head)).length ≤ c * (store.length + head.length + 1)) :
    polyTime inputWord id (fun p : Word × List Word =>
      recordStream (p.2.map fun x => report (p.1, x))) := by
  exact RetainedPair.reencode (eb := (id : Word → Word)) (f := mappedRaw report)
    (fun p : Word × List Word => (p.1, listWord p.2))
    (fun _ => rfl) (fun p => (mappedRaw_agrees report p.1 p.2).symm)
    (mappedRawTime report c hReport hbound)

private def condition (input : Word) : Word :=
  if input = [true] then [true] else []

private theorem conditionTime : polyTime id id condition :=
  polyTime_comp (FrameLocalTables.finiteLookupTime 1 condition (fun input h => by
    have hn : input ≠ [true] := fun hh => by subst input; simp at h
    simp [condition, hn])) RetainedPair.secondTime

private theorem conditionTest (b : Bool) : condition (decisionBit b) = if b then [true] else [] := by
  cases b <;> rfl

private def filterReport (test : Word × Word → Bool) (p : Word × Word) : Word :=
  if test p then p.2 else []

private theorem filterReportTime (test : Word × Word → Bool)
    (hTest : polyTime separatePair decisionBit test) :
    polyTime separatePair id (filterReport test) := by
  have hCond : polyTime decisionBit id (fun b => condition (decisionBit b)) :=
    RetainedPair.reencode decisionBit (fun _ => rfl) (fun _ => rfl) conditionTime
  have hfan := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    RetainedPair.secondTime (polyTime_comp hTest hCond)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp hfan RetainedPair.selectPayloadTime)
  intro p
  simp only [Function.comp_apply, conditionTest, id_eq]
  cases h : test p <;> simp [filterReport, h, RetainedPair.selectPayload]

/-- Filter the ordered input by a total checked predicate. Empty record
payloads are omitted on both paths; encoded graph keys are nonempty. -/
theorem filterTime (test : Word × Word → Bool)
    (hTest : polyTime separatePair decisionBit test) :
    polyTime inputWord (fun xs => true :: listWord xs) (fun p : Word × List Word =>
      p.2.filter fun x => test (p.1, x) && !x.isEmpty) := by
  have hbound (store head : Word) :
      (filterReport test (store, head)).length ≤ 1 * (store.length + head.length + 1) := by
    unfold filterReport
    cases test (store, head) <;> (simp <;> omega)
  have hagree (store : Word) (xs : List Word) :
      (xs.map (fun x => filterReport test (store, x))).filter (fun x => !x.isEmpty) =
        xs.filter (fun x => test (store, x) && !x.isEmpty) := by
    induction xs with
    | nil => rfl
    | cons head xs ih =>
      have hreport : filterReport test (store, head) = if test (store, head) then head else [] := rfl
      cases ht : test (store, head) <;> cases head <;> simp [hreport, ht, ih]
  apply RetainedPair.reencode (id : Word × List Word → Word × List Word) (fun _ => rfl) ?_
    (polyTime_comp (mappedTime _ 1 (filterReportTime test hTest) hbound)
      CountedRecords.dropEmptyTime)
  intro p
  simp only [Function.comp_apply, id_eq, CountedRecords.dropEmpty_recordStream, hagree, listWord]

private def nonemptyCounted (word : Word) : Bool :=
  match word with
  | true :: b :: _ => b
  | _ => false

set_option backward.isDefEq.respectTransparency false in
private inductive CountPort
  | input | output
  deriving DecidableEq, Fintype

private inductive CountLabel
  | tag | count | clear (result : Bool) | emit (result : Bool) | halt
  deriving Fintype

private def countCode : CountLabel → FrameWordScansSpec.Instruction CountPort CountLabel
  | .tag => .pop .input (fun v => if v = some true then .count else .clear false)
  | .count => .pop .input (fun v => .clear (v.getD false))
  | .clear b => .discard .input (.emit b)
  | .emit b => .push .output b .halt
  | .halt => .stop

private def countStock (input output : Word) : CountPort → Word
  | .input => input
  | .output => output

@[simp] private theorem countStock_input (input output v : Word) :
    Function.update (countStock input output) CountPort.input v = countStock v output := by
  funext i
  cases i <;> rfl

@[simp] private theorem countStock_output (input output v : Word) :
    Function.update (countStock input output) CountPort.output v = countStock input v := by
  funext i
  cases i <;> rfl

open FrameWordScansSpec Turing Polynomial in
set_option backward.isDefEq.respectTransparency false in
private theorem nonemptyCountedTime : polyTime (id : Word → Word) decisionBit nonemptyCounted := by
  let tm := machine countCode CountPort.input CountPort.output CountLabel.tag
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (Polynomial.X + C 5)
  intro word
  change Runs countCode (initList tm (word.map id))
    (haltList tm ((decisionBit (nonemptyCounted word)).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hi : initList tm word = (⟨some .tag, none, countStock word []⟩ : Config _ _) := by
    unfold initList
    congr 1
    funext i
    change CountPort at i
    cases i <;> rfl
  have ho : haltList tm (decisionBit (nonemptyCounted word)) =
      (⟨none, none, countStock [] [nonemptyCounted word]⟩ : Config _ _) := by
    unfold haltList
    congr 1
    funext i
    change CountPort at i
    cases i <;> rfl
  have hfinish (rest : Word) (b : Bool) (r : Option Bool) :
      Runs countCode ⟨some (.clear b), r, countStock rest []⟩
        ⟨none, none, countStock [] [b]⟩ (rest.length + 3) := by
    have hc := discard_runs countCode (CountLabel.clear b) (CountLabel.emit b) CountPort.input
      rfl (countStock rest []) r
    have hclear : Runs countCode ⟨some (.clear b), r, countStock rest []⟩
        ⟨some (.emit b), none, countStock [] []⟩ (rest.length + 1) := by
      exact ExactRuns.bounded (by simpa only [countStock_input, countStock] using hc) le_rfl
    have hpush : Runs countCode ⟨some (.emit b), none, countStock [] []⟩
        ⟨some .halt, none, countStock [] [b]⟩ 1 := Runs.one (by
      simp [countCode, compile, countStock])
    have hhalt : Runs countCode ⟨some .halt, none, countStock [] [b]⟩
        ⟨none, none, countStock [] [b]⟩ 1 := Runs.one rfl
    simpa only [Nat.add_assoc] using (hclear.append hpush).append hhalt
  rw [hi, ho]
  cases word with
  | nil =>
    have hp : Runs countCode ⟨some .tag, none, countStock [] []⟩
        ⟨some (.clear false), none, countStock [] []⟩ 1 := Runs.one (by
      simp [countCode, compile, countStock])
    exact (hp.append (hfinish [] false none)).mono (by simp)
  | cons b tail =>
    cases b with
    | false =>
      have hp : Runs countCode ⟨some .tag, none, countStock (false :: tail) []⟩
          ⟨some (.clear false), some false, countStock tail []⟩ 1 := Runs.one (by
        simp [countCode, compile, countStock])
      exact (hp.append (hfinish tail false (some false))).mono (by simp; omega)
    | true =>
      have hp : Runs countCode ⟨some .tag, none, countStock (true :: tail) []⟩
          ⟨some .count, some true, countStock tail []⟩ 1 := Runs.one (by
        simp [countCode, compile, countStock])
      cases tail with
      | nil =>
        have hc : Runs countCode ⟨some .count, some true, countStock [] []⟩
            ⟨some (.clear false), none, countStock [] []⟩ 1 := Runs.one (by
          simp [countCode, compile, countStock])
        exact ((hp.append hc).append (hfinish [] false none)).mono (by simp)
      | cons b rest =>
        have hc : Runs countCode ⟨some .count, some true, countStock (b :: rest) []⟩
            ⟨some (.clear b), some b, countStock rest []⟩ 1 := Runs.one (by
          simp [countCode, compile, countStock])
        exact ((hp.append hc).append (hfinish rest b (some b))).mono (by simp; omega)

private theorem nonemptyCounted_list (xs : List Word) :
    nonemptyCounted (true :: writeCounted xs) = !xs.isEmpty := by
  cases xs <;> rfl

private def anyReport (test : Word × Word → Bool) (p : Word × Word) : Word :=
  condition (decisionBit (test p))

def anyRaw (test : Word × Word → Bool) (p : Word × Word) : Bool :=
  nonemptyCounted (CountedRecords.dropEmpty (mappedRaw (anyReport test) p))

theorem anyRawTime (test : Word × Word → Bool)
    (hTest : polyTime separatePair decisionBit test) :
    polyTime separatePair decisionBit (anyRaw test) := by
  have hreport : polyTime separatePair id (anyReport test) := by
    have hCond : polyTime decisionBit id (fun b => condition (decisionBit b)) :=
      RetainedPair.reencode decisionBit (fun _ => rfl) (fun _ => rfl) conditionTime
    exact polyTime_comp (f := test) (g := fun b => condition (decisionBit b)) hTest hCond
  have hbound (store head : Word) :
      (anyReport test (store, head)).length ≤ 1 * (store.length + head.length + 1) := by
    simp only [anyReport, conditionTest]
    cases test (store, head) <;> simp
  have h := polyTime_comp (polyTime_comp (mappedRawTime _ 1 hreport hbound)
    CountedRecords.dropEmptyTime) nonemptyCountedTime
  exact h

theorem anyRaw_agrees (test : Word × Word → Bool) (store : Word) (xs : List Word) :
    anyRaw test (store, listWord xs) = xs.any (fun x => test (store, x)) := by
  rw [anyRaw, mappedRaw_agrees, CountedRecords.dropEmpty_recordStream, nonemptyCounted_list]
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    have hhead : anyReport test (store, head) = if test (store, head) then [true] else [] :=
      conditionTest _
    cases h : test (store, head) <;> simp [hhead, h, ih]

/-- Existential scan of all records in occurrence order, with one checked
predicate invocation per record and a final Boolean result. -/
theorem anyTime (test : Word × Word → Bool)
    (hTest : polyTime separatePair decisionBit test) :
    polyTime inputWord decisionBit (fun p : Word × List Word => p.2.any fun x => test (p.1, x)) :=
  RetainedPair.reencode (fun p : Word × List Word => (p.1, listWord p.2))
    (fun _ => rfl) (fun p => congrArg decisionBit (anyRaw_agrees test p.1 p.2).symm)
    (anyRawTime test hTest)

end OrderedWordScan

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec
open FrameEncoding
open FrameEncoding.IndexedDomains

open private prependTime readValues_exact readTable_exact readTables_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Separate a complete unary identifier from the word that follows it. -/
def splitIdentifier (input : Word) : Option (Word × Word) :=
  (readUnary input).map fun (i, tail) => (unary i, tail)

theorem splitIdentifierTime : polyTime id TimeModelSpec.optionalPair splitIdentifier := by
  let unaryField (q : List Nat × Word) : Word := separatePair (writeList unary q.1, q.2)
  let reading (input : Word) : Option (List Nat × Word) :=
    (readUnary input).map fun (i, tail) => ([i], tail)
  let optionalUnary (q : Option (List Nat × Word)) : Word :=
    (q.map fun t => true :: unaryField t).getD []
  have hparse : polyTime id optionalUnary reading := by
    have h := FrameWordScans.polyTime_comp (prependTime (unary 1)) TablePrefix.splitScopeTime
    refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro input
    change optionalUnary (reading input) = TimeModelSpec.optionalPair (TablePrefix.splitScope (unary 1 ++ input))
    unfold TablePrefix.splitScope readCounted
    rw [show readUnary (unary 1 ++ input) = some (1, input) from
      readUnary_exact.mpr rfl]
    cases h : readUnary input with
    | none => simp [reading, optionalUnary, h, readList, TimeModelSpec.optionalPair]
    | some q =>
      obtain ⟨i, tail⟩ := q
      simp [reading, optionalUnary, h, readList, TimeModelSpec.optionalPair, unaryField]
  have hstrip : polyTime unaryField separatePair
      (fun p : List Nat × Word => (p.1.flatMap unary, p.2)) :=
    RetainedPair.mapLeftEncoded (eb := (id : Word → Word)) (f := List.flatMap unary)
      ScopeMask.scopePayloadTime
  have h := FrameWordScans.polyTime_comp hparse (RetainedPair.mapOptionalTime hstrip)
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases h : readUnary input with
  | none => simp [reading, h, splitIdentifier, TimeModelSpec.optionalPair]
  | some q =>
    obtain ⟨i, tail⟩ := q
    simp [reading, h, splitIdentifier, TimeModelSpec.optionalPair]

private theorem splitIdentifier_exact {input leading rest : Word}
    (h : splitIdentifier input = some (leading, rest)) : input = leading ++ rest := by
  have ⟨⟨i, tail⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact readUnary_exact.mp hr

private theorem splitIdentifier_write (i : Nat) (rest : Word) :
    splitIdentifier (unary i ++ rest) = some (unary i, rest) := by
  unfold splitIdentifier
  rw [readUnary_exact.mpr rfl]
  rfl

private theorem readList_prefixRecords {X : Type} (write : X → Word)
    (split : Word → Option (Word × Word))
    (hs : ∀ x tail, split (write x ++ tail) = some (write x, tail))
    (xs : List X) (tail : Word) :
    readList split xs.length (xs.flatMap write ++ tail) = some (xs.map write, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList,
        hs, Option.bind_eq_bind, Option.bind_some, ih, List.map_cons, Option.pure_def]

/-- Convert a canonical counted list to a stream of independently framed
records by consuming one checked record prefix in each counted iteration. -/
theorem prefixRecordsTime {X : Type} (write : X → Word)
    (split : Word → Option (Word × Word))
    (hTime : polyTime id TimeModelSpec.optionalPair split)
    (hExact : ∀ input leading tail, split input = some (leading, tail) →
      input = leading ++ tail)
    (hWrite : ∀ x tail, split (write x ++ tail) = some (write x, tail)) :
    polyTime (writeList write) FrameWordScans.recordStream (List.map write) := by
  let one (_ : Word) := split
  have hOne : polyTime separatePair TimeModelSpec.optionalPair
      (fun q : Word × Word => one q.1 q.2) :=
    FrameWordScans.polyTime_comp RetainedPair.secondTime hTime
  have hSize (store input report tail : Word)
      (h : one store input = some (report, tail)) :
      tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
    rw [hExact _ _ _ h, List.length_append]
    constructor <;> omega
  have hCollect := TableScan.collectTypedTime one 1 hSize (TableScan.stepStateTime one hOne)
  let start (xs : List X) : Option (Word × Word) := some ([], writeList write xs)
  have hStart : polyTime (writeList write) TimeModelSpec.optionalPair start :=
    RetainedPair.reencode (writeList write) (eb := (id : Word → Word))
      (f := fun w : Word => [true, false] ++ w) (fun _ => rfl) (fun _ => rfl)
      (prependTime [true, false])
  have hFinish : polyTime TimeModelSpec.optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word)) ?_
      (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
    intro p
    cases p <;> rfl
  have h := FrameWordScans.polyTime_comp hStart (FrameWordScans.polyTime_comp hCollect hFinish)
  refine RetainedPair.reencode (id : List X → List X) (fun _ => rfl) ?_ h
  intro xs
  have hls : readList split xs.length (xs.flatMap write) = some (xs.map write, []) := by
    simpa only [List.append_nil] using readList_prefixRecords write split hWrite xs []
  have hu : readUnary (writeList write xs) = some (xs.length, xs.flatMap write) :=
    readUnary_exact.mpr rfl
  simp [Function.comp_apply, TableScan.collect, start, hu, one, hls]

theorem unaryRecordsTime :
    polyTime (writeList unary) FrameWordScans.recordStream (List.map unary) :=
  prefixRecordsTime unary splitIdentifier splitIdentifierTime
    (fun _ _ _ => splitIdentifier_exact) splitIdentifier_write

theorem scopeMembershipTime :
    polyTime (fun q : Nat × List Nat => separatePair (unary q.1, writeList unary q.2))
      decisionBit (fun q => q.2.contains q.1) := by
  let encoding (q : Nat × List Nat) := separatePair (unary q.1, writeList unary q.2)
  have hFirst : polyTime encoding unary (Prod.fst : Nat × List Nat → Nat) :=
    ScopeMask.pairFirst unary (writeList unary)
  have hSecond : polyTime encoding (writeList unary) (Prod.snd : Nat × List Nat → List Nat) :=
    ScopeMask.pairSecond unary (writeList unary)
  have hFrame : polyTime unary id (fun i => TimeModelSpec.pairWords (unary i) []) :=
    RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl) RetainedPair.frameReportTime
  have h : polyTime encoding separatePair
      (fun q : Nat × List Nat => (TimeModelSpec.pairWords (unary q.1) [],
        FrameWordScans.recordStream (q.2.map unary))) :=
    RetainedPair.fanout
      (FrameWordScans.polyTime_comp hFirst hFrame)
      (FrameWordScans.polyTime_comp hSecond unaryRecordsTime)
  have h' : polyTime encoding WordMembership.argument
      (fun q : Nat × List Nat => (unary q.1, q.2.map unary)) :=
    RetainedPair.reencode (id : Nat × List Nat → Nat × List Nat) (eb := separatePair) (f := _)
      (fun _ => rfl) (fun _ => rfl) h
  refine RetainedPair.reencode (id : Nat × List Nat → Nat × List Nat) (fun _ => rfl) ?_
    (FrameWordScans.polyTime_comp h' WordMembership.time)
  rintro ⟨i, xs⟩
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem, Function.comp_apply, decide_eq_true_eq, List.mem_map]
  constructor
  · intro hi
    exact ⟨i, hi, rfl⟩
  · rintro ⟨j, hj, he⟩
    have hlen := congrArg List.length he
    have heq : j = i := by simpa [unary] using hlen
    exact heq ▸ hj

private theorem readList_splitIdentifier (n : Nat) (input : Word) :
    readList splitIdentifier n input =
      (readList readUnary n input).map fun (ids, tail) => (ids.map unary, tail) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases eq : readUnary input with
    | none => simp [readList, splitIdentifier, eq]
    | some pair =>
      obtain ⟨i, tail⟩ := pair
      cases hs : readList readUnary n tail with
      | none => simp [readList, splitIdentifier, eq, ih, hs]
      | some q =>
        obtain ⟨ids, rest⟩ := q
        simp [readList, splitIdentifier, eq, ih, hs]

/-- A membership request is parsed by reading precisely the complete counted
list, and keeping the unchanged identifier token. -/
private def scopeQuery (p : Word × Word) : Option (Word × List Word) := do
  let (ids, []) ← readCounted readUnary p.2 | none
  some (p.1, ids.map unary)

private def scopeQueryEncoding : Option (Word × List Word) → Word
  | none => []
  | some (key, ids) => TimeModelSpec.optionalPair (some (key, FrameWordScans.recordStream ids))

private theorem scopeQueryTime : polyTime separatePair scopeQueryEncoding scopeQuery := by
  let one (_ : Word) := splitIdentifier
  have hOne : polyTime separatePair TimeModelSpec.optionalPair
      (fun q : Word × Word => one q.1 q.2) :=
    FrameWordScans.polyTime_comp (g := splitIdentifier) RetainedPair.secondTime splitIdentifierTime
  have hSize (store input report tail : Word)
      (h : one store input = some (report, tail)) :
      tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
    rw [splitIdentifier_exact h, List.length_append]
    constructor <;> omega
  have hCollect := TableScan.collectTypedTime one 1 hSize (TableScan.stepStateTime one hOne)
  have hStart : polyTime separatePair TimeModelSpec.optionalPair (some : Word × Word → _) :=
    RetainedPair.reencode separatePair (eb := (id : Word → Word)) (f := fun w : Word => [true] ++ w)
      (fun _ => rfl) (fun _ => rfl) (prependTime [true])
  have h := FrameWordScans.polyTime_comp hStart hCollect
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨key, input⟩
  change scopeQueryEncoding (scopeQuery (key, input)) =
    TimeModelSpec.optionalPair (TableScan.collect one (some (key, input)))
  unfold scopeQuery TableScan.collect readCounted
  cases hu : readUnary input with
  | none => simp [hu, scopeQueryEncoding, TimeModelSpec.optionalPair]
  | some pair =>
    obtain ⟨n, tail⟩ := pair
    simp only [hu, Option.bind_eq_bind, Option.bind_some, one, readList_splitIdentifier]
    cases hlist : readList readUnary n tail with
    | none => rfl
    | some q =>
      obtain ⟨xs, rest⟩ := q
      cases rest <;> rfl

/-- Scan the counted scope for the given unary token. Reject malformed scopes. -/
def scopeWordContains (p : Word × Word) : Bool :=
  (scopeQuery p).any (fun q => decide (q.1 ∈ q.2))

theorem scopeWordContainsTime : polyTime separatePair decisionBit scopeWordContains := by
  let enc (q : Word × List Word) := separatePair (q.1, FrameWordScans.recordStream q.2)
  have hCall : polyTime enc WordMembership.argument (id : Word × List Word → _) :=
    RetainedPair.reencode (fun q : Word × List Word => (q.1, FrameWordScans.recordStream q.2))
      (eb := separatePair) (f := fun q : Word × Word => (TimeModelSpec.pairWords q.1 [], q.2))
      (fun _ => rfl) (fun _ => rfl) (RetainedPair.mapLeft RetainedPair.frameReportTime)
  have hLookup := RetainedPair.runOptional (FrameWordScans.polyTime_comp hCall WordMembership.time)
  let out (q : Option (Word × List Word)) : Word :=
    (q.map fun v => decisionBit (decide (v.1 ∈ v.2))).getD []
  have hLookup' : polyTime scopeQueryEncoding id out :=
    RetainedPair.reencode (id : Option (Word × List Word) → _) (fun q => by cases q <;> rfl)
      (fun _ => rfl) hLookup
  let observed (bits : Word) := decisionBit (bits = [true])
  have hDefault : polyTime id id observed :=
    ControlSummary.boundedLookup 1 observed [false]
      (fun bits h => by
        have hne : bits ≠ [true] := fun he => by rw [he] at h; simp at h
        simp [observed, hne, TimeModelSpec.decisionBit])
      (fun _ => Or.inl (List.cons_ne_nil _ _))
  have h := FrameWordScans.polyTime_comp scopeQueryTime
    (FrameWordScans.polyTime_comp hLookup' hDefault)
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro input
  change decisionBit (scopeWordContains input) = observed (out (scopeQuery input))
  cases hq : scopeQuery input with
  | none => simp [scopeWordContains, observed, out, hq, TimeModelSpec.decisionBit]
  | some q =>
    by_cases hmem : q.1 ∈ q.2 <;>
      simp [scopeWordContains, observed, out, hq, hmem, TimeModelSpec.decisionBit]

private theorem scopeQuery_write (key : Word) (xs : List Nat) :
    scopeQuery (key, writeList unary xs) = some (key, xs.map unary) := by
  unfold scopeQuery
  have h : readCounted readUnary (writeList unary xs) = some (xs, []) :=
    (readValues_exact _ _ _).mpr (List.append_nil _).symm
  rw [h]
  rfl

theorem scopeWordContains_write (key : Nat) (xs : List Nat) :
    scopeWordContains (unary key, writeList unary xs) = xs.contains key := by
  unfold scopeWordContains
  rw [scopeQuery_write]
  apply Bool.eq_iff_iff.mpr
  simp only [Option.any_some, decide_eq_true_eq, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    have hf : j = key := by simpa [unary] using congrArg List.length he
    exact hf ▸ hj
  · intro hi
    exact ⟨key, hi, rfl⟩

/-- Recover the counted scope prefix of a table occurrence. An ill-formed
prefix is mapped to the empty word, which fails the scope membership scan. -/
def tableScopeField (input : Word) : Word :=
  ((TablePrefix.splitScope input).map Prod.fst).getD []

theorem tableScopeFieldTime : polyTime id id tableScopeField := by
  have hget : polyTime TimeModelSpec.optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional (ScopeMask.pairFirst id id))
    intro p
    cases p <;> rfl
  exact FrameWordScans.polyTime_comp TablePrefix.splitScopeTime hget

theorem tableScopeField_write (T : TableRecord) :
    tableScopeField (writeTable T) = writeList unary T.scope := by
  have h : readCounted readUnary (writeTable T) =
      some (T.scope, writeList (writeList unary) T.rows) :=
    (readValues_exact _ _ _).mpr rfl
  simp [tableScopeField, TablePrefix.splitScope, h]

/-- Test scope membership at one table occurrence. The rows are carried in
the input word and remain untouched by this test. -/
def tableScopeContains (p : Word × Word) : Bool :=
  scopeWordContains (p.1, tableScopeField p.2)

theorem tableScopeContainsTime : polyTime separatePair decisionBit tableScopeContains :=
  FrameWordScans.polyTime_comp (RetainedPair.mapPair
    (FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
    tableScopeFieldTime) scopeWordContainsTime

theorem tableScopeContains_write (key : Nat) (T : TableRecord) :
    tableScopeContains (unary key, writeTable T) = T.scope.contains key := by
  simp only [tableScopeContains, tableScopeField_write, scopeWordContains_write]

/-- Convert counted table occurrences to independent length-framed records
in the same occurrence order, preserving the complete ordered row data. -/
theorem tableRecordsTime :
    polyTime (writeList writeTable) FrameWordScans.recordStream (List.map writeTable) := by
  apply prefixRecordsTime writeTable TablePrefix.split TablePrefix.splitTime
  · intro input leading tail h
    obtain ⟨⟨T, rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    exact readTable_exact.mp hr
  · intro T tail
    have h : readTable (writeTable T ++ tail) = some (T, tail) :=
      readTable_exact.mpr rfl
    simp [TablePrefix.split, h]

/-- Write an independently length-framed counted stream by retaining the
original count and adding a frame around each complete record. -/
theorem prefixCountedTime {X : Type} (write : X → Word)
    (hstream : polyTime (writeList write) FrameWordScans.recordStream (List.map write)) :
    polyTime (writeList write) FrameWordScansSpec.writeCounted (List.map write) := by
  have hhead : polyTime (writeList write) id (fun xs => unary xs.length) := by
    apply RetainedPair.reencode (writeList write) (fun _ => rfl) ?_ DomainHeader.unaryPrefixTime
    intro xs
    have h : readUnary (writeList write xs) = some (xs.length, xs.flatMap write) :=
      readUnary_exact.mpr rfl
    simp [DomainHeader.unaryPrefix, h]
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hhead hstream) RetainedPair.concatTime
  exact RetainedPair.reencode (id : List X → List X) (fun _ => rfl)
    (fun xs => by simp [FrameWordScansSpec.writeCounted, FrameWordScans.recordStream]) h

theorem countedTableRecordsTime :
    polyTime (writeList writeTable) FrameWordScansSpec.writeCounted (List.map writeTable) :=
  prefixCountedTime writeTable tableRecordsTime

/-- Add independent length frames to all the complete table records in a
counted table word. A malformed word, including trailing bits, fails. -/
def tableStream (input : Word) : Option Word :=
  (TableScan.collect (fun _ => TablePrefix.split)
    (some (DomainHeader.unaryPrefix input, input))).map fun (count, records) => count ++ records

private def optionalWord : Option Word → Word
  | none => []
  | some word => true :: word

theorem tableStreamTime : polyTime id optionalWord tableStream := by
  let one (_ : Word) := TablePrefix.split
  have hOne : polyTime separatePair TimeModelSpec.optionalPair
      (fun q : Word × Word => one q.1 q.2) :=
    FrameWordScans.polyTime_comp (g := TablePrefix.split) RetainedPair.secondTime TablePrefix.splitTime
  have hSize (store input report tail : Word)
      (h : one store input = some (report, tail)) :
      tail.length ≤ input.length ∧ report.length ≤ 1 * (store.length + input.length + 1) := by
    obtain ⟨⟨T, rest⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    cases he
    rw [readTable_exact.mp hr, List.length_append]
    constructor <;> omega
  have hCollect := TableScan.collectTypedTime one 1 hSize (TableScan.stepStateTime one hOne)
  have hid : polyTime (id : Word → Word) id id :=
    FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hPair := RetainedPair.fanout DomainHeader.unaryPrefixTime hid
  have hPromote : polyTime separatePair TimeModelSpec.optionalPair (some : Word × Word → _) :=
    RetainedPair.reencode separatePair (eb := (id : Word → Word)) (f := fun w : Word => [true] ++ w)
      (fun _ => rfl) (fun _ => rfl) (prependTime [true])
  have hJoin : polyTime TimeModelSpec.optionalPair optionalWord
      (Option.map fun p : Word × Word => p.1 ++ p.2) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_ ?_
      (RetainedPair.mapOptionalTime RetainedPair.concatTime)
    · intro p
      cases p <;> rfl
    · intro p
      cases p <;> rfl
  exact FrameWordScans.polyTime_comp
    (g := fun p : Word × Word =>
      (TableScan.collect one (some p)).map fun (count, records) => count ++ records)
    hPair (FrameWordScans.polyTime_comp hPromote (FrameWordScans.polyTime_comp hCollect hJoin))

private theorem readList_splitTable (n : Nat) (input : Word) :
    readList TablePrefix.split n input =
      (readList readTable n input).map fun (tables, tail) => (tables.map writeTable, tail) := by
  induction n generalizing input with
  | zero => rfl
  | succ n ih =>
    cases eq : readTable input with
    | none => simp [readList, TablePrefix.split, eq]
    | some pair =>
      obtain ⟨T, tail⟩ := pair
      cases hs : readList readTable n tail with
      | none => simp [readList, TablePrefix.split, eq, ih, hs]
      | some q =>
        obtain ⟨ts, rest⟩ := q
        simp [readList, TablePrefix.split, eq, ih, hs]

theorem tableStream_exact (input : Word) :
    tableStream input = (do
      let (ts, []) ← readCounted readTable input | none
      some (FrameWordScansSpec.writeCounted (ts.map writeTable))) := by
  unfold tableStream TableScan.collect readCounted
  cases hu : readUnary input with
  | none => simp [hu]
  | some q =>
    obtain ⟨n, tail⟩ := q
    simp only [hu, Option.bind_eq_bind, Option.bind_some, readList_splitTable]
    cases hlist : readList readTable n tail with
    | none => rfl
    | some q =>
      obtain ⟨ts, rest⟩ := q
      cases rest with
      | cons b rest => rfl
      | nil =>
        have hlen : ts.length = n := by
          exact readList_length readTable hlist
        simp [DomainHeader.unaryPrefix, hu, hlen,
          FrameWordScansSpec.writeCounted, FrameWordScans.recordStream]

/-- Test whether the variable token appears in the scope of a retained
occurrence in the supplied stream of complete table words. -/
def scopeUsedStream : Word × Word → Bool :=
  OrderedWordScan.anyRaw tableScopeContains

theorem scopeUsedStreamTime : polyTime separatePair decisionBit scopeUsedStream :=
  OrderedWordScan.anyRawTime _ tableScopeContainsTime

theorem scopeUsedStream_write (key : Nat) (ts : List TableRecord) :
    scopeUsedStream (unary key, FrameWordScansSpec.writeCounted (ts.map writeTable)) =
      ts.any (fun T => T.scope.contains key) := by
  change OrderedWordScan.anyRaw tableScopeContains
    (unary key, OrderedWordScan.listWord (ts.map writeTable)) = _
  rw [OrderedWordScan.anyRaw_agrees]
  rw [List.any_map]
  apply congrArg ts.any
  funext T
  exact tableScopeContains_write key T

private theorem scopeDecisionTime :
    polyTime (id : Word → Word) id (fun bits => TimeModelSpec.decisionBit (bits = [true])) := by
  apply ControlSummary.boundedLookup 1 _ [false] ?_ (fun _ => Or.inl (List.cons_ne_nil _ _))
  intro bits h
  have hne : bits ≠ [true] := fun he => by rw [he] at h; simp at h
  simp [hne]

private def frameTableStream (frame : Word) : Option Word :=
  (PrefixScan.unaryLists frame).bind fun fields => tableStream fields.2

private theorem frameTableStreamTime : polyTime id optionalWord frameTableStream := by
  have step : polyTime separatePair optionalWord (tableStream ∘ (Prod.snd : Word × Word → Word)) :=
    FrameWordScans.polyTime_comp RetainedPair.secondTime tableStreamTime
  have call : polyTime TimeModelSpec.optionalPair optionalWord
      (fun p : Option (Word × Word) => p.bind fun fields => tableStream fields.2) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_ ?_
      (RetainedPair.runOptional step)
    · intro p
      cases p <;> rfl
    · intro p
      cases p <;> rfl
  exact FrameWordScans.polyTime_comp PrefixScan.unaryListsTime call

/-- Decide scope use on the full frame word without changing the order of
its encoded table occurrences. Malformed frame words give a negative answer. -/
def scopeUsedFrame (p : Word × Word) : Bool :=
  (frameTableStream p.2).any fun ts => scopeUsedStream (p.1, ts)

theorem scopeUsedFrameTime : polyTime separatePair decisionBit scopeUsedFrame := by
  let withTables (p : Word × Word) := (frameTableStream p.2).map (fun ts => (p.1, ts))
  have hTable : polyTime separatePair
      (fun p : Word × Option Word => separatePair (p.1, optionalWord p.2))
      (fun p : Word × Word => (p.1, frameTableStream p.2)) := by
    have h := RetainedPair.mapRightEncoded false id some (fun _ => rfl) frameTableStreamTime
    exact RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl) h
  have hTag : polyTime (fun p : Word × Option Word => separatePair (p.1, optionalWord p.2))
      TimeModelSpec.optionalPair (fun p => p.2.map fun ts => (p.1, ts)) := by
    apply RetainedPair.reencode (id : Word × Option Word → _) ?_ ?_
      (RetainedPair.promoteEncodedTime (id : Word → Word))
    · rintro ⟨x, p⟩
      cases p <;> rfl
    · rintro ⟨x, p⟩
      cases p <;> rfl
  have hstaged : polyTime separatePair TimeModelSpec.optionalPair withTables :=
    FrameWordScans.polyTime_comp hTable hTag
  have hCall : polyTime TimeModelSpec.optionalPair id
      (fun p : Option (Word × Word) => (p.map (decisionBit ∘ scopeUsedStream)).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional scopeUsedStreamTime)
    intro p
    cases p <;> rfl
  have h := FrameWordScans.polyTime_comp hstaged
    (FrameWordScans.polyTime_comp hCall scopeDecisionTime)
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases hf : frameTableStream p.2 with
  | none => simp [scopeUsedFrame, withTables, hf, TimeModelSpec.decisionBit]
  | some ts =>
    cases hb : scopeUsedStream (p.1, ts) <;>
      simp [scopeUsedFrame, withTables, hf, hb, TimeModelSpec.decisionBit]

theorem scopeUsedFrame_write (key : Nat) (R : FrameRecord) :
    scopeUsedFrame (unary key, FrameEncodingSpec.writeRecord R) = scopeUsed R key := by
  have hread : readCounted readTable (writeList writeTable R.tables) =
      some (R.tables, []) := (readTables_exact _ _ _).mpr (List.append_nil _).symm
  have hf : frameTableStream (FrameEncodingSpec.writeRecord R) =
      some (FrameWordScansSpec.writeCounted (R.tables.map writeTable)) := by
    unfold frameTableStream FrameEncodingSpec.writeRecord
    rw [PrefixScan.unaryLists_written]
    simp [tableStream_exact, hread]
  simp only [scopeUsedFrame, hf, Option.any_some, scopeUsedStream_write, scopeUsed]

private theorem scopedOptionPredicateTime {X : Type} {enc : X → Word} {test : X → Bool}
    (htime : polyTime enc decisionBit test) :
    polyTime (fun opt : Option X => (opt.map fun x => true :: enc x).getD [])
      decisionBit (fun opt => opt.any test) := by
  have h := FrameWordScans.polyTime_comp (RetainedPair.runOptional htime) scopeDecisionTime
  refine RetainedPair.reencode (id : Option X → Option X) (fun _ => rfl) ?_ h
  intro p
  cases p with
  | none => rfl
  | some x => cases hx : test x <;> simp [hx, TimeModelSpec.decisionBit]

private def pairedBits (p : Bool × Bool) : Word :=
  separatePair (decisionBit p.1, decisionBit p.2)

private theorem pairedAndTime :
    polyTime pairedBits decisionBit (fun p : Bool × Bool => p.1 && p.2) := by
  let evalBit (w : Word) : Word := decisionBit (w = pairedBits (true, true))
  have h : polyTime id id evalBit := by
    apply ControlSummary.boundedLookup 4 _ [false] ?_ (fun _ => Or.inl (List.cons_ne_nil _ _))
    intro w hw
    have he : w ≠ pairedBits (true, true) := by intro he; subst w; contradiction
    simp [he]
  refine RetainedPair.reencode pairedBits (fun _ => rfl) ?_ h
  rintro ⟨a, b⟩
  cases a <;> cases b <;> rfl

private theorem parallelAndTime {α : Type} {enc : α → Word} {a b : α → Bool}
    (ha : polyTime enc decisionBit a) (hb : polyTime enc decisionBit b) :
    polyTime enc decisionBit (fun x => a x && b x) := by
  have hpair : polyTime enc pairedBits (fun x => (a x, b x)) :=
    RetainedPair.reencode (id : α → α) (eb := separatePair)
      (f := fun x => (decisionBit (a x), decisionBit (b x))) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout ha hb)
  exact FrameWordScans.polyTime_comp hpair pairedAndTime

private def bothScopeTest (p : Word × (Word × Word)) : Bool :=
  tableScopeContains (p.2.1, p.1) && tableScopeContains (p.2.2, p.1)

private def bothScopeEncoding (p : Word × (Word × Word)) : Word :=
  separatePair (p.1, separatePair p.2)

private theorem bothScopeTestTime : polyTime bothScopeEncoding decisionBit bothScopeTest := by
  have hproj (take : Word × Word → Word) (htake : polyTime separatePair id take) :
      polyTime bothScopeEncoding separatePair (fun p => (take p.2, p.1)) := by
    have hstage : polyTime bothScopeEncoding separatePair (fun p => (p.1, take p.2)) :=
      RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) htake
    exact FrameWordScans.polyTime_comp hstage RetainedPair.swapTime
  exact parallelAndTime
    (FrameWordScans.polyTime_comp (g := tableScopeContains) (hproj Prod.fst (ScopeMask.pairFirst id id)) tableScopeContainsTime)
    (FrameWordScans.polyTime_comp (g := tableScopeContains) (hproj Prod.snd RetainedPair.secondTime) tableScopeContainsTime)

private def tableScopePairContains (p : Word × Word) : Bool :=
  (TimeModelSpec.unpairWords p.1).any fun keys => bothScopeTest (p.2, keys)

private theorem tableScopePairContainsTime :
    polyTime separatePair decisionBit tableScopePairContains := by
  let stage (p : Word × Word) := (p.2, TimeModelSpec.unpairWords p.1)
  have hUnpair : polyTime separatePair TimeModelSpec.optionalPair
      (TimeModelSpec.unpairWords ∘ (Prod.fst : Word × Word → Word)) :=
    FrameWordScans.polyTime_comp (ScopeMask.pairFirst id id) TopicsUA.CSP.unpairWords_polyTime
  have hPair : polyTime separatePair separatePair (fun p : Word × Word =>
      (p.2, TimeModelSpec.optionalPair (TimeModelSpec.unpairWords p.1))) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := TimeModelSpec.optionalPair)
      RetainedPair.secondTime hUnpair
  have hStage : polyTime separatePair RetainedPair.spliceEncoding stage :=
    RetainedPair.reencode (id : Word × Word → _) (eb := separatePair)
      (f := fun p => (p.2, TimeModelSpec.optionalPair (TimeModelSpec.unpairWords p.1)))
      (fun _ => rfl) (fun _ => rfl) hPair
  have hTag : polyTime RetainedPair.spliceEncoding
      (fun p : Option (Word × (Word × Word)) => (p.map fun x => true :: bothScopeEncoding x).getD [])
      (fun p => p.2.map fun keys => (p.1, keys)) := by
    apply RetainedPair.reencode (id : Word × Option (Word × Word) → _) ?_ ?_
      RetainedPair.promoteOptionalTime
    · intro p
      rfl
    · rintro ⟨table, keys⟩
      cases keys <;> rfl
  have h := FrameWordScans.polyTime_comp hStage
    (FrameWordScans.polyTime_comp hTag (scopedOptionPredicateTime bothScopeTestTime))
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨key, table⟩
  change decisionBit ((TimeModelSpec.unpairWords key).any (fun keys => bothScopeTest (table, keys))) =
    decisionBit (((TimeModelSpec.unpairWords key).map (fun keys => (table, keys))).any bothScopeTest)
  cases TimeModelSpec.unpairWords key <;> rfl

private theorem tableScopePairContains_write (x y : Nat) (T : TableRecord) :
    tableScopePairContains (TimeModelSpec.pairWords (unary x) (unary y), writeTable T) =
      (T.scope.contains x && T.scope.contains y) := by
  change (TimeModelSpec.unpairWords (TimeModelSpec.pairWords (unary x) (unary y))).any
    (fun keys => bothScopeTest (writeTable T, keys)) = _
  have h : TimeModelSpec.unpairWords (TimeModelSpec.pairWords (unary x) (unary y)) =
      some (unary x, unary y) := TopicsUA.CSP.unpairWords_pair _ _
  rw [h]
  simp only [Option.any_some, bothScopeTest, tableScopeContains_write]

/-- Scan the original ordered tables for an occurrence containing both
specified variable tokens. Distinctness is checked separately by the graph. -/
def scopeWitnessStream : Word × Word → Bool :=
  OrderedWordScan.anyRaw tableScopePairContains

theorem scopeWitnessStreamTime : polyTime separatePair decisionBit scopeWitnessStream :=
  OrderedWordScan.anyRawTime _ tableScopePairContainsTime

theorem scopeWitnessStream_write (x y : Nat) (ts : List TableRecord) :
    scopeWitnessStream (TimeModelSpec.pairWords (unary x) (unary y),
      FrameWordScansSpec.writeCounted (ts.map writeTable)) =
        ts.any (fun T => T.scope.contains x && T.scope.contains y) := by
  change OrderedWordScan.anyRaw tableScopePairContains
    (TimeModelSpec.pairWords (unary x) (unary y), OrderedWordScan.listWord (ts.map writeTable)) = _
  rw [OrderedWordScan.anyRaw_agrees, List.any_map]
  apply congrArg ts.any
  funext T
  exact tableScopePairContains_write x y T

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

namespace UnaryIndex

open FrameEncodingSpec FrameWordScansSpec TimeModelSpec
open Turing
open Function (update)
open Polynomial (C X)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readUnary_token_runs from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

set_option backward.isDefEq.respectTransparency false

private inductive Port
  | source | key | remaining | index | copy | buffer | probe | token | output
  deriving DecidableEq, Fintype

private inductive Label
  | keyRead | keyInc | countRead | countInc | scan | tokenRead | tokenInc
  | copyKey | restoreKey | emitKey | compareLeft | compareRight (bit : Option Bool)
  | cleanProbe (equal : Bool) | cleanToken (equal : Bool) | bump
  | clearInput | clearCount | clearKey | delim | emit | stop
  deriving Fintype

private def code : Label → Instruction Port Label
  | .keyRead => .pop .source (unaryNext .keyInc .countRead .stop)
  | .keyInc => .push .key true .keyRead
  | .countRead => .pop .source (unaryNext .countInc .scan .stop)
  | .countInc => .push .remaining true .countRead
  | .scan => .pop .remaining (fun b => if b.isSome then .tokenRead else .clearInput)
  | .tokenRead => .pop .source (unaryNext .tokenInc .copyKey .stop)
  | .tokenInc => .push .token true .tokenRead
  | .copyKey => .duplicate .key .copy .buffer (by decide) (by decide) (by decide) .restoreKey
  | .restoreKey => .transfer .copy .key (by decide) .emitKey
  | .emitKey => .transfer .buffer .probe (by decide) .compareLeft
  | .compareLeft => .pop .probe .compareRight
  | .compareRight b => .pop .token (FrameWordScans.compareNext .compareLeft (fun o => .cleanProbe (o == .eq)) b)
  | .cleanProbe b => .discard .probe (.cleanToken b)
  | .cleanToken b => .discard .token (if b then .clearInput else .bump)
  | .bump => .push .index true .scan
  | .clearInput => .discard .source .clearCount
  | .clearCount => .discard .remaining .clearKey
  | .clearKey => .discard .key .delim
  | .delim => .push .output false .emit
  | .emit => .transfer .index .output (by decide) .stop
  | .stop => .stop

private def stock (source : Word) (key remaining index : Nat)
    (probe token output : Word) : Port → Word
  | .source => source
  | .key => List.replicate key true
  | .remaining => List.replicate remaining true
  | .index => List.replicate index true
  | .probe => probe
  | .token => token
  | .output => output
  | .copy | .buffer => []

private abbrev cfg (label : Option Label) (reg : Option Bool) (source : Word)
    (key remaining index : Nat) (probe : Word := []) (token : Word := [])
    (output : Word := []) : Config Port Label :=
  ⟨label, reg, stock source key remaining index probe token output⟩

@[local simp] private theorem source_update (s : Word) (k r i : Nat) (p t o w : Word) :
    update (stock s k r i p t o) Port.source w = stock w k r i p t o := by funext p; cases p <;> rfl

@[local simp] private theorem key_update (s : Word) (k r i : Nat) (p t o : Word) (n : Nat) :
    update (stock s k r i p t o) Port.key (List.replicate n true) = stock s n r i p t o := by
  funext p; cases p <;> rfl

@[local simp] private theorem remaining_update (s : Word) (k r i : Nat) (p t o : Word) (n : Nat) :
    update (stock s k r i p t o) Port.remaining (List.replicate n true) = stock s k n i p t o := by
  funext p; cases p <;> rfl

@[local simp] private theorem index_update (s : Word) (k r i : Nat) (p t o : Word) (n : Nat) :
    update (stock s k r i p t o) Port.index (List.replicate n true) = stock s k r n p t o := by
  funext p; cases p <;> rfl

@[local simp] private theorem probe_update (s : Word) (k r i : Nat) (p t o w : Word) :
    update (stock s k r i p t o) Port.probe w = stock s k r i w t o := by funext p; cases p <;> rfl

@[local simp] private theorem token_update (s : Word) (k r i : Nat) (p t o w : Word) :
    update (stock s k r i p t o) Port.token w = stock s k r i p w o := by funext p; cases p <;> rfl

@[local simp] private theorem output_update (s : Word) (k r i : Nat) (p t o w : Word) :
    update (stock s k r i p t o) Port.output w = stock s k r i p t w := by funext p; cases p <;> rfl

private theorem compareTokens (key a : Nat) :
    (compare (List.replicate key true) (List.replicate a true) == .eq) = (key == a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Std.compare_eq_iff_eq]
  constructor
  · exact fun h => by simpa using congrArg List.length h
  · exact fun h => h ▸ rfl

private theorem itemRuns (key a rem idx : Nat) (tail : Word) (reg : Option Bool) :
    Runs code (cfg (some .scan) reg (unary a ++ tail) key (rem+1) idx)
      (cfg (some (if key = a then .clearInput else .bump)) none tail key rem idx)
      (3 * a + 15 * (key + 1) + 4) := by
  have enter : Runs code (cfg (some .scan) reg (unary a ++ tail) key (rem+1) idx)
      (cfg (some .tokenRead) (some true) (unary a ++ tail) key rem idx) 1 := by
    apply Runs.one
    simp [compile, code, stock, List.replicate_succ]
  have ha : readUnary (unary a ++ tail) = some (a, tail) := readUnary_exact.mpr rfl
  let token := List.replicate a true
  have read : Runs code (cfg (some .tokenRead) (some true) (unary a ++ tail) key rem idx)
      (cfg (some .copyKey) (some false) tail key rem idx [] token) (2 * a + 1) := by
    simpa only [source_update, token_update, show stock [] key rem idx [] [] [] Port.token = [] by rfl,
      List.append_nil, token] using
      readUnary_token_runs code Port.source Port.token (by decide)
        .tokenRead .tokenInc .copyKey .stop rfl rfl (stock [] key rem idx [] [] []) (some true) ha
  let probe := List.replicate key true
  have move : ExactRuns code
      (cfg (some .copyKey) (some false) tail key rem idx [] token)
      (cfg (some .compareLeft) none tail key rem idx probe token) (3 * (key + 1)) := by
    simpa only [stock, probe_update, List.length_replicate, List.append_nil, probe] using
      copy_runs code Port.key Port.probe Port.copy Port.buffer
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        .copyKey .restoreKey .emitKey .compareLeft rfl rfl rfl
        (stock tail key rem idx [] token []) rfl rfl (some false)
  obtain ⟨restKey, restTok, r, compare⟩ := FrameWordScans.compare_runs code Port.probe Port.token
    (by decide) .compareLeft .compareRight (fun o => .cleanProbe (o == .eq))
    rfl (fun _ => rfl) (stock tail key rem idx [] [] []) none probe token
  have compareTime : Runs code (cfg (some .compareLeft) none tail key rem idx probe token)
      (cfg (some (.cleanProbe (key == a))) r tail key rem idx restKey restTok) (2 * (key+1)) := by
    simpa only [probe_update, token_update, probe, token, List.length_replicate, compareTokens]
      using compare
  have clearProbe := discard_runs code (Label.cleanProbe (key == a))
    (Label.cleanToken (key == a)) Port.probe rfl (stock tail key rem idx restKey restTok []) r
  have clearProbe' : ExactRuns code
      (cfg (some (.cleanProbe (key == a))) r tail key rem idx restKey restTok)
      (cfg (some (.cleanToken (key == a))) none tail key rem idx [] restTok)
      (restKey.length+1) := by
    simpa only [stock, probe_update] using clearProbe
  have clearTok := discard_runs code (Label.cleanToken (key == a))
    (if key == a then Label.clearInput else Label.bump) Port.token rfl
      (stock tail key rem idx [] restTok []) none
  have clearTok' : ExactRuns code
      (cfg (some (.cleanToken (key == a))) none tail key rem idx [] restTok)
      (cfg (some (if key = a then Label.clearInput else Label.bump)) none tail key rem idx)
      (restTok.length+1) := by
    simpa only [stock, token_update, beq_iff_eq] using clearTok
  have keyBound := compareTime.stackLength_le Port.probe
  have tokBound := compareTime.stackLength_le Port.token
  change restKey.length ≤ probe.length + _ at keyBound
  change restTok.length ≤ token.length + _ at tokBound
  simp only [probe, token, List.length_replicate] at keyBound tokBound
  have h := (((enter.append read).append (move.bounded le_rfl)).append compareTime).append
    (clearProbe'.bounded le_rfl)
  exact (h.append (clearTok'.bounded le_rfl)).mono (by omega)


private theorem scanRuns (xs : List Nat) (key idx : Nat) (reg : Option Bool) :
    ∃ remaining : Word, ∃ n : Nat,
      remaining.length ≤ (xs.flatMap unary).length ∧ n ≤ xs.length ∧
      Runs code (cfg (some .scan) reg (xs.flatMap unary) key xs.length idx)
        (cfg (some .clearInput) none remaining key n (idx + xs.idxOf key))
        (1 + (15 * (key + 1) + 5) * (xs.flatMap unary).length) := by
  induction xs generalizing idx reg with
  | nil =>
    refine ⟨[], 0, by simp, by simp, ?_⟩
    simp only [List.flatMap_nil, List.length_nil, List.idxOf_nil, Nat.add_zero, Nat.mul_zero]
    apply Runs.one
    simp [compile, code, stock]
  | cons a xs ih =>
    have first := itemRuns key a xs.length idx (xs.flatMap unary) reg
    by_cases h : key = a
    · subst a
      refine ⟨xs.flatMap unary, xs.length, by simp, by simp, ?_⟩
      simp only [List.flatMap_cons, List.length_cons, List.idxOf_cons_self, Nat.add_zero]
      have hfirst : Runs code
          (cfg (some .scan) reg (unary key ++ xs.flatMap unary) key (xs.length + 1) idx)
          (cfg (some .clearInput) none (xs.flatMap unary) key xs.length idx)
          (3 * key + 15 * (key + 1) + 4) := by simpa only [ite_true] using first
      apply hfirst.mono
      simp only [List.length_append, unary, List.length_replicate, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.mul_add]
      have hkey : 3 * key ≤ (15 * (key + 1) + 5) * key :=
        Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.mul_add] at hkey
      omega
    · obtain ⟨remaining, n, hn, hcount, hrest⟩ := ih (idx + 1) none
      refine ⟨remaining, n, hn.trans (by simp), hcount.trans (by simp), ?_⟩
      simp only [List.flatMap_cons, List.length_cons, List.idxOf_cons_ne _ (Ne.symm h)]
      have bump : Runs code (cfg (some .bump) none (xs.flatMap unary) key xs.length idx)
          (cfg (some .scan) none (xs.flatMap unary) key xs.length (idx + 1)) 1 := by
        apply Runs.one
        simp [compile, code, stock, ← List.replicate_succ]
      simp only [h, ite_false] at first
      have hi : idx + 1 + xs.idxOf key = idx + (xs.idxOf key).succ := by omega
      rw [hi] at hrest
      apply ((first.append bump).append hrest).mono
      simp only [List.length_append, unary, List.length_replicate, List.length_cons,
        List.length_nil, Nat.zero_add, Nat.mul_add]
      have ha : 3 * a ≤ (15 * (key + 1) + 5) * a := Nat.mul_le_mul_right _ (by omega)
      simp only [Nat.mul_add] at ha
      omega

private theorem finishRuns (remaining : Word) (key n idx : Nat) :
    Runs code (cfg (some .clearInput) none remaining key n idx)
      (cfg none none [] 0 0 0 [] [] (unary idx))
      (remaining.length + key + n + idx + 6) := by
  have clearS : ExactRuns code (cfg (some .clearInput) none remaining key n idx)
      (cfg (some .clearCount) none [] key n idx) (remaining.length + 1) := by
    simpa only [source_update, stock] using
      discard_runs code Label.clearInput Label.clearCount Port.source rfl
        (stock remaining key n idx [] [] []) none
  have clearC : ExactRuns code (cfg (some .clearCount) none [] key n idx)
      (cfg (some .clearKey) none [] key 0 idx) (n + 1) := by
    have hz : ([] : Word) = List.replicate 0 true := rfl
    simpa only [stock, hz, remaining_update, List.length_replicate] using
      discard_runs code Label.clearCount Label.clearKey Port.remaining rfl
        (stock [] key n idx [] [] []) none
  have clearK : ExactRuns code (cfg (some .clearKey) none [] key 0 idx)
      (cfg (some .delim) none [] 0 0 idx) (key + 1) := by
    have hz : ([] : Word) = List.replicate 0 true := rfl
    simpa only [stock, hz, key_update, List.length_replicate] using
      discard_runs code Label.clearKey Label.delim Port.key rfl
        (stock [] key 0 idx [] [] []) none
  have put : Runs code (cfg (some .delim) none [] 0 0 idx)
      (cfg (some .emit) none [] 0 0 idx [] [] [false]) 1 := by
    apply Runs.one
    simp [compile, code, stock]
  have emit : ExactRuns code (cfg (some .emit) none [] 0 0 idx [] [] [false])
      (cfg (some .stop) none [] 0 0 0 [] [] (unary idx)) (idx + 1) := by
    have hz : ([] : Word) = List.replicate 0 true := rfl
    simpa only [stock, hz, index_update, output_update, List.length_replicate,
      List.reverse_replicate, unary] using
      transfer_runs code Label.emit Label.stop Port.index Port.output (by decide) rfl
        (stock [] 0 0 idx [] [] [false]) none
  have stop : Runs code (cfg (some .stop) none [] 0 0 0 [] [] (unary idx))
      (cfg none none [] 0 0 0 [] [] (unary idx)) 1 := Runs.one rfl
  exact (((((clearS.bounded le_rfl).append (clearC.bounded le_rfl)).append
    (clearK.bounded le_rfl)).append put).append (emit.bounded le_rfl)).append stop |>.mono
      (by omega)

/-- An identifier followed by the complete counted scope. -/
def inputWord (p : Nat × List Nat) : Word :=
  unary p.1 ++ writeList unary p.2

private theorem indexRuns (key : Nat) (xs : List Nat) :
    Runs code (cfg (some .keyRead) none (inputWord (key, xs)) 0 0 0)
      (cfg none none [] 0 0 0 [] [] (unary (xs.idxOf key)))
      ((C 40 * (X+1)^2 : Polynomial Nat).eval (inputWord (key,xs)).length) := by
  have hkey : readUnary (inputWord (key,xs)) = some (key, writeList unary xs) :=
    readUnary_exact.mpr rfl
  have readKey : Runs code (cfg (some .keyRead) none (inputWord (key, xs)) 0 0 0)
      (cfg (some .countRead) (some false) (writeList unary xs) key 0 0)
      (2 * key + 1) := by
    simpa only [source_update, key_update, show stock [] 0 0 0 [] [] [] Port.key = [] by rfl,
      List.append_nil] using
      readUnary_token_runs code Port.source Port.key (by decide)
        .keyRead .keyInc .countRead .stop rfl rfl (stock [] 0 0 0 [] [] []) none hkey
  have hc : readUnary (writeList unary xs) = some (xs.length, xs.flatMap unary) :=
    readUnary_exact.mpr rfl
  have readCount : Runs code (cfg (some .countRead) (some false) (writeList unary xs) key 0 0)
      (cfg (some .scan) (some false) (xs.flatMap unary) key xs.length 0)
      (2 * xs.length + 1) := by
    simpa only [source_update, remaining_update, show stock [] key 0 0 [] [] [] Port.remaining =
      [] by rfl, List.append_nil] using
      readUnary_token_runs code Port.source Port.remaining (by decide)
        .countRead .countInc .scan .stop rfl rfl (stock [] key 0 0 [] [] []) (some false) hc
  obtain ⟨remaining, n, hn, hncount, hrun⟩ := scanRuns xs key 0 (some false)
  simp only [Nat.zero_add] at hrun
  have hfinish := finishRuns remaining key n (xs.idxOf key)
  refine (((readKey.append readCount).append hrun).append hfinish).mono ?_
  have hidx : xs.idxOf key ≤ xs.length := List.idxOf_le_length
  have hsize : (inputWord (key,xs)).length = key + 1 + xs.length + 1 + (xs.flatMap unary).length := by
    simp only [inputWord, writeList, List.length_append, unary, List.length_replicate,
      List.length_cons, List.length_nil]
    omega
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one, hsize, pow_two]
  nlinarith

/-- Sequential lookup of the first equal unary token with a charged index
counter. If there is no match, the result is the list length. -/
theorem time : polyTime inputWord unary (fun p => p.2.idxOf p.1) := by
  let tm := machine code Port.source Port.output Label.keyRead
  apply TopicsUA.CSP.FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 40 * (X+1)^2)
  rintro ⟨key, xs⟩
  change Runs code (initList tm ((inputWord (key,xs)).map id))
    (haltList tm ((unary (xs.idxOf key)).map id)) _
  simp only [List.map_id_fun, id_eq]
  have hi : initList tm (inputWord (key,xs)) =
      cfg (some .keyRead) none (inputWord (key,xs)) 0 0 0 := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  have ho : haltList tm (unary (xs.idxOf key)) =
      cfg none none [] 0 0 0 [] [] (unary (xs.idxOf key)) := by
    change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
    congr 1
    funext k
    cases k <;> rfl
  rw [hi, ho]
  exact indexRuns key xs

end UnaryIndex

end TopicsUA.CSP.AffineComponentWords


namespace TopicsUA.CSP.AffineComponentWords.PrefixScan

open TimeModelSpec FrameEncodingSpec
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem splitIdentifierParts (input head tail : Word)
    (h : splitIdentifier input = some (head, tail)) : input = head ++ tail := by
  obtain ⟨⟨i, rest⟩, hi, hs⟩ := Option.map_eq_some_iff.mp h
  cases hs
  exact readUnary_exact.mp hi

/-- Convert the first counted list of unary identifiers to opaque framed
tokens. On a short or malformed list only the initial unary count is returned. -/
def countedNaturals (input : Word) : Word :=
  FrameEncoding.DomainHeader.unaryPrefix input ++
    ((collect (fun _ => splitIdentifier) (some ([], input))).map Prod.fst).getD []

theorem countedNaturalsTime : polyTime id id countedNaturals := by
  have hcollect := collectPlainTime splitIdentifier 1 (by
    intro input head tail h
    rw [splitIdentifierParts input head tail h, List.length_append]
    constructor <;> omega) splitIdentifierTime
  have hfst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    FrameEncoding.ScopeMask.pairFirst id id
  have hresult : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) :=
    FrameEncoding.RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (FrameEncoding.RetainedPair.runOptional hfst)
  exact FrameWordScans.polyTime_comp
    (FrameEncoding.RetainedPair.fanout FrameEncoding.DomainHeader.unaryPrefixTime
      (FrameWordScans.polyTime_comp hcollect hresult))
    FrameEncoding.RetainedPair.concatTime

theorem countedNaturals_written (xs : List Nat) :
    countedNaturals (writeList unary xs) = FrameWordScansSpec.writeCounted (xs.map unary) := by
  have hcollect : collect (fun _ => splitIdentifier) (some ([], writeList unary xs)) =
      some (FrameWordScans.recordStream (xs.map unary), []) := by
    simpa using collect_written unary splitIdentifier (by
      intro x tail
      unfold splitIdentifier
      rw [readUnary_exact.mpr rfl]
      rfl) xs []
  have hprefix : FrameEncoding.DomainHeader.unaryPrefix (writeList unary xs) = unary xs.length := by
    unfold FrameEncoding.DomainHeader.unaryPrefix
    rw [show readUnary (writeList unary xs) = some (xs.length, xs.flatMap unary) from
      readUnary_exact.mpr rfl]
    rfl
  simp [countedNaturals, hprefix, hcollect, FrameWordScansSpec.writeCounted, FrameWordScans.recordStream]

end TopicsUA.CSP.AffineComponentWords.PrefixScan

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec FrameEncodingSpec AffineComponentWordsSpec

namespace RootScan

open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

def splitRoot (input : Word) : Option (Word × Word) :=
  (readRoot input).map fun (root, tail) => (writeRoot root, tail)

/-- Read two complete unary tokens and retain the suffix. -/
theorem splitRootTime : polyTime id optionalPair splitRoot := by
  let encode (q : List Nat × Word) := separatePair (writeList unary q.1, q.2)
  let tagged (q : Option (List Nat × Word)) := (q.map fun p => true :: encode p).getD []
  let parsed (input : Word) :=
    (readRoot input).map fun (root, suffix) => ([root.1, root.2], suffix)
  have hparse : polyTime id tagged parsed := by
    have h := FrameWordScans.polyTime_comp (prependTime (unary 2))
      FrameEncoding.TablePrefix.splitScopeTime
    apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro input
    change tagged (parsed input) =
      optionalPair (FrameEncoding.TablePrefix.splitScope (unary 2 ++ input))
    unfold FrameEncoding.TablePrefix.splitScope readCounted
    rw [show readUnary (unary 2 ++ input) = some (2, input) from readUnary_exact.mpr rfl]
    cases hi : readUnary input with
    | none => simp [parsed, readRoot, hi, tagged, readList, TimeModelSpec.optionalPair]
    | some p =>
      obtain ⟨i, tail⟩ := p
      cases ha : readUnary tail with
      | none => simp [parsed, readRoot, hi, ha, tagged, readList, TimeModelSpec.optionalPair]
      | some q =>
        obtain ⟨a, suffix⟩ := q
        simp [parsed, readRoot, hi, ha, tagged, encode, readList, TimeModelSpec.optionalPair]
  have hstrip : polyTime encode separatePair
      (fun p : List Nat × Word => (p.1.flatMap unary, p.2)) :=
    FrameEncoding.RetainedPair.mapLeftEncoded (eb := (id : Word → Word)) (f := List.flatMap unary)
      FrameEncoding.ScopeMask.scopePayloadTime
  have h := FrameWordScans.polyTime_comp hparse (FrameEncoding.RetainedPair.mapOptionalTime hstrip)
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases hr : readRoot input with
  | none => simp [splitRoot, parsed, hr, TimeModelSpec.optionalPair]
  | some p =>
    obtain ⟨⟨i, a⟩, tail⟩ := p
    simp [splitRoot, parsed, hr, TimeModelSpec.optionalPair, writeRoot]

theorem recordsTime :
    polyTime (writeList writeRoot) FrameWordScans.recordStream (List.map writeRoot) := by
  apply prefixRecordsTime writeRoot splitRoot splitRootTime
  · intro input head tail h
    obtain ⟨⟨root, rest⟩, hread, eq⟩ := Option.map_eq_some_iff.mp h
    cases eq
    exact readRoot_exact.mp hread
  · intro root tail
    unfold splitRoot
    rw [readRoot_exact.mpr rfl]
    rfl

/-- Emit all ordered root tokens in the counted format used by table scans. -/
theorem countedTime :
    polyTime writeRecord FrameWordScansSpec.writeCounted (fun R => (valueVertices R).map writeRoot) :=
  FrameWordScans.polyTime_comp
    (FrameEncoding.RetainedPair.reencode (id : FrameRecord → FrameRecord)
      (eb := (id : Word → Word)) (f := fun R => writeList writeRoot (valueVertices R))
      (fun _ => rfl) (fun _ => rfl) payloadTime)
    (prefixCountedTime writeRoot recordsTime)

end RootScan

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec (polyTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding

namespace WordDecision

private theorem lookup (width : Nat) (f : Word → Word) (h : ∀ w, width < w.length → f w = []) :
    polyTime (id : Word → Word) id f := by
  have ht := polyTime_comp (FrameLocalTables.finiteLookupTime width f h) RetainedPair.secondTime
  exact ht

private def binaryCode (op : Bool → Bool → Bool) (w : Word) : Word :=
  match w with
  | [true, a, false, b] => [op a b]
  | _ => []

theorem binaryTime {α : Type} {encode : α → Word}
    (op : Bool → Bool → Bool) {f g : α → Bool}
    (hf : polyTime encode decisionBit f) (hg : polyTime encode decisionBit g) :
    polyTime encode decisionBit (fun a => op (f a) (g a)) := by
  have hLookup : polyTime (id : Word → Word) id (binaryCode op) :=
    lookup 4 (binaryCode op) (fun w h => by
      unfold binaryCode
      split
      · simp at h
      · rfl)
  have hApply : polyTime separatePair id (fun p : Word × Word => binaryCode op (separatePair p)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) hLookup
  have hfan : polyTime encode separatePair (fun a => (decisionBit (f a), decisionBit (g a))) :=
    RetainedPair.fanout (eb := decisionBit) (ec := decisionBit) hf hg
  exact RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp hfan hApply)

private def equalityCode (w : Word) : Word :=
  if w.length ≤ 3 then [w == [true, false, true]] else []

/-- Equality of two arbitrary words, including their length, by the checked
word comparator. -/
theorem equalTime : polyTime separatePair decisionBit (fun p : Word × Word => p.1 == p.2) := by
  have hCmp := polyTime_comp TopicsUA.CSP.pairWords_polyTime
    (RetainedPair.forget FrameWordScans.compareWordsTime)
  have hLookup := lookup 3 equalityCode (fun w h => by simp [equalityCode, Nat.not_le.mpr h])
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp hCmp hLookup)
  rintro ⟨a, b⟩
  have hpair : unpairWords (pairWords a b) = some (a, b) :=
    (TopicsUA.CSP.unpairWords_exact _ _ _).2 rfl
  simp only [Function.comp_apply, id_eq, FrameWordScansSpec.compareWords, hpair,
    Option.bind_eq_bind, Option.bind_some, pure]
  have heq : compare a b = .eq ↔ a = b := Std.compare_eq_iff_eq
  have hbeq : (a == b) = (compare a b == .eq) := by
    apply Bool.eq_iff_iff.mpr
    simp [heq]
  rw [hbeq]
  cases compare a b <;> rfl

def pairWord {α β : Type} (ea : α → Word) (eb : β → Word) (p : α × β) : Word :=
  separatePair (ea p.1, eb p.2)

def tripleWord {α : Type} (encode : α → Word) (p : α × Word × Word) : Word :=
  pairWord encode separatePair p

def withPairOnLeft {α : Type} (run : α × Word × Word → Bool) (p : Word × α) : Bool :=
  (unpairWords p.1).elim false fun pair => run (p.2, pair.1, pair.2)

private def restoreBool (w : Word) : Word :=
  match w with
  | [] => [false]
  | [b] => [b]
  | _ => []

private theorem restoreBoolTime : polyTime (id : Word → Word) id restoreBool :=
  lookup 1 restoreBool (fun w h => by
    unfold restoreBool
    split
    · simp at h
    · simp at h
    · rfl)

theorem pairTime {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : α → γ} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (pairWord eb ec) (fun a => (f a, g a)) := by
  exact RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout (eb := eb) (ec := ec) hf hg)

set_option backward.isDefEq.respectTransparency false in
/-- Keep the other field while decoding a length-framed pair, rejecting if
the pair field is malformed. -/
theorem withPairOnLeftTime {α : Type} (encode : α → Word) (run : α × Word × Word → Bool)
    (hRun : polyTime (tripleWord encode) decisionBit run) :
    polyTime (pairWord id encode) decisionBit (withPairOnLeft run) := by
  have hParse : polyTime separatePair RetainedPair.spliceEncoding
      (fun p : Word × Word => (p.1, unpairWords p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl)
        TopicsUA.CSP.unpairWords_polyTime)
  have hPromote : polyTime separatePair optionalPair
      (fun p : Word × Word => (unpairWords p.1).map fun q => (p.2, separatePair q)) := by
    have h := polyTime_comp (polyTime_comp RetainedPair.swapTime hParse)
      RetainedPair.promoteOptionalTime
    exact h
  let parsed (p : Word × α) : Option (α × Word × Word) :=
    (unpairWords p.1).map fun (a, b) => (p.2, a, b)
  let opt (p : Option (α × Word × Word)) := (p.map fun q => true :: tripleWord encode q).getD []
  have hAsTriple : polyTime (pairWord id encode) opt parsed := by
    apply RetainedPair.reencode (fun p : Word × α => (p.1, encode p.2))
      (fun _ => rfl) ?_ hPromote
    rintro ⟨left, right⟩
    cases h : unpairWords left <;>
      simp [opt, parsed, tripleWord, pairWord, h, TimeModelSpec.optionalPair]
  have hOptional := RetainedPair.runOptional hRun
  have h := polyTime_comp (polyTime_comp hAsTriple hOptional) restoreBoolTime
  apply RetainedPair.reencode (id : Word × α → Word × α) (fun _ => rfl) ?_ h
  rintro ⟨left, right⟩
  cases hx : unpairWords left <;>
    simp [withPairOnLeft, parsed, hx, restoreBool, TimeModelSpec.decisionBit, Function.comp_def]

/-- Decode a success-tagged decision input and return false on an empty reply. -/
theorem optionalTime {α : Type} {encode : α → Word} {f : α → Bool}
    (hf : polyTime encode decisionBit f) :
    polyTime (fun p : Option α => (p.map fun a => true :: encode a).getD []) decisionBit
      (fun p => p.elim false f) := by
  have h := polyTime_comp (RetainedPair.runOptional hf) restoreBoolTime
  apply RetainedPair.reencode (id : Option α → Option α) (fun _ => rfl) ?_ h
  intro p
  cases p <;> rfl

end WordDecision

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open FrameWordScans
open FrameEncoding
open TimeModelSpec (polyTime)
open Polynomial
open AffineComponentWordsSpec

namespace DecodedGraph

/-- These fields hold the ordered vertex list, unchanged graph data, and the
ordered seen list. All list records have explicit lengths. -/
abbrev State (X : Type) := (List X × Word) × List X

open OrderedWordScan WordDecision

def verticesWord {X : Type} (key : X → Word) (xs : List X) : Word :=
  listWord (xs.map key)

def graphWord {X : Type} (key : X → Word) (p : List X × Word) : Word :=
  pairWord (verticesWord key) id p

def stateWord {X : Type} (key : X → Word) (s : State X) : Word :=
  pairWord (graphWord key) (verticesWord key) s

def round {X : Type} [DecidableEq X] (edge : Word → X → X → Bool) (s : State X) :
    State X :=
  (s.1, s.1.1.filter fun a => s.2.contains a ||
    s.1.1.any fun b => edge s.1.2 a b && s.2.contains b)

private theorem stream_length_le {X : Type} (key : X → Word) {seen vertices : List X}
    (h : seen.Sublist vertices) :
    (verticesWord key seen).length ≤ (verticesWord key vertices).length := by
  have hStream := ((h.map key).flatMap (fun bits => TimeModelSpec.pairWords bits [])).length_le
  have hCount := h.length_le
  simp only [verticesWord, listWord, FrameWordScansSpec.writeCounted, List.length_append,
    TimeModelSpec.unary, List.length_replicate, List.length_singleton, List.length_map]
  change (recordStream (seen.map key)).length ≤ (recordStream (vertices.map key)).length at hStream
  change seen.length + 1 + (recordStream (seen.map key)).length ≤
    vertices.length + 1 + (recordStream (vertices.map key)).length
  omega

private theorem iterated_round_sublist {X : Type} [DecidableEq X]
    (edge : Word → X → X → Bool) (s : State X) (n : Nat) :
    ((round edge)^[n+1] s).1 = s.1 ∧ ((round edge)^[n+1] s).2.Sublist s.1.1 := by
  have hagree (j : Nat) : ((round edge)^[j] s).1 = s.1 := by
    induction j with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih
  rw [Function.iterate_succ_apply']
  exact ⟨hagree n, (hagree n) ▸ List.filter_sublist⟩

/-- Iterating on a unary number of rounds incurs actual machine work on
words of linearly bounded length. The invariant allows arbitrary initial
seen lists and empty typed vertex lists. -/
theorem iterateTime {X : Type} [DecidableEq X]
    (key : X → Word) (edge : Word → X → X → Bool)
    (hround : polyTime (stateWord key) (stateWord key) (round edge)) :
    polyTime (CountedWordLoop.encodeWith (stateWord key)) (stateWord key)
      (fun s : Nat × State X => (round edge)^[s.1] s.2) := by
  apply CountedWordLoop.iterateEncodedTime hround (C 2 * Polynomial.X)
  intro n s i _
  let input := (CountedWordLoop.encodeWith (stateWord key) (n, s)).length
  have hs : (stateWord key s).length ≤ input := by
    simp [input, CountedWordLoop.encodeWith]
  have hout : (stateWord key ((round edge)^[i] s)).length ≤ 2 * (stateWord key s).length := by
    cases i with
    | zero => simp; omega
    | succ i =>
      obtain ⟨hfst, hseen⟩ := iterated_round_sublist edge s i
      have hlen := stream_length_le key hseen
      simp only [stateWord, pairWord, graphWord, separatePair_length, hfst]
      omega
  simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] using
    hout.trans (Nat.mul_le_mul_left 2 hs)

theorem iterate_agrees {X : Type} [DecidableEq X] (edge : Word → X → X → Bool)
    (vertices : List X) (data : Word) (root : X) (n : Nat) :
    (round edge)^[n] ((vertices, data), [root]) =
      ((vertices, data), reachRounds vertices (edge data) root n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- This is the word-machine reachability interface once the graph-specific
one-round bit scans are available. -/
theorem reachRoundsTime_of_roundTime {X : Type} [DecidableEq X]
    (key : X → Word) (edge : Word → X → X → Bool)
    (hround : polyTime (stateWord key) (stateWord key) (round edge)) :
    let input := fun p : Nat × ((List X × Word) × X) =>
      CountedWordLoop.encodeWith (stateWord key) (p.1, p.2.1, [p.2.2])
    polyTime input (stateWord key) (fun p : Nat × ((List X × Word) × X) =>
      (p.2.1, reachRounds p.2.1.1 (edge p.2.1.2) p.2.2 p.1)) := by
  dsimp only
  refine RetainedPair.reencode
    (fun p : Nat × ((List X × Word) × X) => (p.1, p.2.1, [p.2.2]))
    (fun _ => rfl) (fun p => ?_) (iterateTime key edge hround)
  rw [iterate_agrees]


private theorem packTime {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : α → γ} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea id (fun a => pairWords (eb (f a)) (ec (g a))) := by
  have hfan := RetainedPair.fanout (eb := eb) (ec := ec) hf hg
  have h := polyTime_comp hfan TopicsUA.CSP.pairWords_polyTime
  exact h

private theorem tripleFirst {α : Type} (encode : α → Word) :
    polyTime (tripleWord encode) encode (Prod.fst : α × Word × Word → _) :=
  ScopeMask.pairFirst encode separatePair

private theorem tripleSecond {α : Type} (encode : α → Word) :
    polyTime (tripleWord encode) id (fun p : α × Word × Word => p.2.1) :=
  polyTime_comp (ScopeMask.pairSecond encode separatePair) (ScopeMask.pairFirst id id)

private theorem tripleThird {α : Type} (encode : α → Word) :
    polyTime (tripleWord encode) id (fun p : α × Word × Word => p.2.2) :=
  polyTime_comp (ScopeMask.pairSecond encode separatePair) RetainedPair.secondTime

private def member (p : Word × Word) : Bool :=
  OrderedWordScan.anyRaw (fun q => q.1 == q.2) p

private theorem memberTime : polyTime separatePair decisionBit member :=
  OrderedWordScan.anyRawTime _ WordDecision.equalTime

private theorem member_agrees {X : Type} [DecidableEq X]
    (key : X → Word) (hinj : Function.Injective key) (a : X) (xs : List X) :
    member (key a, verticesWord key xs) = xs.contains a := by
  unfold member verticesWord
  rw [OrderedWordScan.anyRaw_agrees, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, hinj.eq_iff]

private def readNeighbor (edge : Word × Word × Word → Bool) : Word × Word → Bool :=
  withPairOnLeft (fun p : Word × Word × Word =>
    member (p.1, p.2.2) && withPairOnLeft edge (p.2.1, p.1))

private theorem readNeighborTime (edge : Word × Word × Word → Bool)
    (hedge : polyTime (tripleWord id) decisionBit edge) :
    polyTime separatePair decisionBit (readNeighbor edge) := by
  have hmember : polyTime (tripleWord id) decisionBit
      (fun p : Word × Word × Word => member (p.1, p.2.2)) :=
    polyTime_comp (pairTime (tripleFirst id) (tripleThird id)) memberTime
  have hEdge : polyTime (tripleWord id) decisionBit
      (fun p : Word × Word × Word => withPairOnLeft edge (p.2.1, p.1)) :=
    polyTime_comp (pairTime (tripleSecond id) (tripleFirst id))
      (withPairOnLeftTime id edge hedge)
  exact withPairOnLeftTime id _ (binaryTime (· && ·) hmember hEdge)

private abbrev RootAndSeen := Word × Word

private def scanNeighbors (edge : Word × Word × Word → Bool)
    (p : RootAndSeen × Word × Word) : Bool :=
  OrderedWordScan.anyRaw (readNeighbor edge)
    (pairWords (pairWords p.2.1 p.1.1) p.1.2, p.2.2)

private theorem scanNeighborsTime (edge : Word × Word × Word → Bool)
    (hedge : polyTime (tripleWord id) decisionBit edge) :
    polyTime (tripleWord separatePair) decisionBit (scanNeighbors edge) := by
  have ha := polyTime_comp (tripleFirst separatePair) (ScopeMask.pairFirst id id)
  have hs := polyTime_comp (tripleFirst separatePair) RetainedPair.secondTime
  have hda := packTime (tripleSecond separatePair) ha
  have hStore := packTime hda hs
  have h := polyTime_comp (pairTime hStore (tripleThird separatePair))
    (OrderedWordScan.anyRawTime _ (readNeighborTime edge hedge))
  exact h

private def visit (edge : Word × Word × Word → Bool) : Word × Word → Bool :=
  withPairOnLeft (fun p : Word × Word × Word => member (p.1, p.2.2) ||
    withPairOnLeft (scanNeighbors edge) (p.2.1, p.1, p.2.2))

private theorem visitTime (edge : Word × Word × Word → Bool)
    (hedge : polyTime (tripleWord id) decisionBit edge) :
    polyTime separatePair decisionBit (visit edge) := by
  have hmember : polyTime (tripleWord id) decisionBit
      (fun p : Word × Word × Word => member (p.1, p.2.2)) :=
    polyTime_comp (pairTime (tripleFirst id) (tripleThird id)) memberTime
  have hData : polyTime (tripleWord id) (pairWord id separatePair)
      (fun p : Word × Word × Word => (p.2.1, p.1, p.2.2)) :=
    pairTime (tripleSecond id) (pairTime (tripleFirst id) (tripleThird id))
  have hNeighbors := polyTime_comp hData
    (withPairOnLeftTime separatePair _ (scanNeighborsTime edge hedge))
  exact withPairOnLeftTime id _ (binaryTime (· || ·) hmember hNeighbors)

private theorem withPairOnLeft_pairWords {α : Type}
    (f : α × Word × Word → Bool) (a : α) (x y : Word) :
    withPairOnLeft f (pairWords x y, a) = f (a, x, y) := by
  simp only [withPairOnLeft, (TopicsUA.CSP.unpairWords_exact _ _ _).mpr rfl, Option.elim_some]

def storeWord {X : Type} (key : X → Word) (s : State X) : Word :=
  pairWords (pairWords s.1.2 (verticesWord key s.1.1)) (verticesWord key s.2)

private theorem visit_agrees {X : Type} [DecidableEq X] (key : X → Word)
    (hinj : Function.Injective key) (edge : Word × Word × Word → Bool)
    (semantics : Word → X → X → Bool)
    (hsem : ∀ data a b, edge (key b, data, key a) = semantics data a b)
    (s : State X) (a : X) :
    visit edge (storeWord key s, key a) =
      (s.2.contains a || s.1.1.any fun b => semantics s.1.2 a b && s.2.contains b) := by
  unfold visit storeWord
  rw [withPairOnLeft_pairWords, withPairOnLeft_pairWords, member_agrees key hinj]
  congr 1
  unfold scanNeighbors
  rw [verticesWord, OrderedWordScan.anyRaw_agrees, List.any_map]
  congr 1
  funext b
  simp only [Function.comp_apply, readNeighbor, withPairOnLeft_pairWords, member_agrees key hinj, hsem, Bool.and_comm]

private theorem round_filter_map {X : Type} [DecidableEq X] (key : X → Word)
    (hne : ∀ a, key a ≠ []) (hinj : Function.Injective key)
    (edge : Word × Word × Word → Bool) (semantics : Word → X → X → Bool)
    (hsem : ∀ data a b, edge (key b, data, key a) = semantics data a b)
    (s : State X) :
    (s.1.1.map key).filter (fun x => visit edge (storeWord key s, x) && !x.isEmpty) =
      (round semantics s).2.map key := by
  rw [List.filter_map]
  congr 1
  unfold round
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [visit_agrees key hinj edge semantics hsem]
  simp [hne a]

/-- Compute one simultaneous reachability round by a checked ordered vertex
filter, with a checked ordered existential scan for each potential new
vertex. The only graph-specific machine is the original edge predicate. -/
theorem roundTime {X : Type} [DecidableEq X] (key : X → Word)
    (hne : ∀ a, key a ≠ []) (hinj : Function.Injective key)
    (edge : Word × Word × Word → Bool)
    (hedge : polyTime (tripleWord id) decisionBit edge)
    (semantics : Word → X → X → Bool)
    (hsem : ∀ data a b, edge (key b, data, key a) = semantics data a b) :
    polyTime (stateWord key) (stateWord key) (round semantics) := by
  have hGraph : polyTime (stateWord key) (graphWord key) (Prod.fst : State X → _) :=
    ScopeMask.pairFirst (graphWord key) (verticesWord key)
  have hSeen : polyTime (stateWord key) (verticesWord key) (Prod.snd : State X → _) :=
    ScopeMask.pairSecond (graphWord key) (verticesWord key)
  have hVertices := polyTime_comp hGraph (ScopeMask.pairFirst (verticesWord key) id)
  have hData := polyTime_comp hGraph (ScopeMask.pairSecond (verticesWord key) id)
  have hStore : polyTime (stateWord key) id (storeWord key) :=
    packTime (packTime hData hVertices) hSeen
  have hSetup : polyTime (stateWord key) OrderedWordScan.inputWord
      (fun s : State X => (storeWord key s, s.1.1.map key)) :=
    RetainedPair.reencode (id : State X → State X) (fun _ => rfl) (fun _ => rfl)
      (pairTime hStore hVertices)
  have hFiltered := polyTime_comp hSetup (OrderedWordScan.filterTime (visit edge) (visitTime edge hedge))
  have hPlain : polyTime (fun xs => true :: listWord xs) listWord (id : List Word → List Word) := by
    have hId : polyTime (id : Word → Word) id id :=
      polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
    have h := RetainedPair.runOptional hId
    exact RetainedPair.reencode (fun xs : List Word => some (listWord xs))
      (fun _ => rfl) (fun _ => rfl) h
  have hReach := polyTime_comp hFiltered hPlain
  have hRound : polyTime (stateWord key) (verticesWord key) (fun s => (round semantics s).2) := by
    apply RetainedPair.reencode (id : State X → State X) (fun _ => rfl) ?_ hReach
    intro s
    simp only [Function.comp_apply, id_eq, verticesWord]
    rw [round_filter_map key hne hinj edge semantics hsem]
  exact pairTime hGraph hRound

/-- Supply any polynomial-time word edge predicate to obtain the shared
reachability machine, with a unary round count and no graph-order choices. -/
theorem reachTime {X : Type} [DecidableEq X] (key : X → Word)
    (hne : ∀ a, key a ≠ []) (hinj : Function.Injective key)
    (edge : Word × Word × Word → Bool)
    (hedge : polyTime (tripleWord id) decisionBit edge)
    (semantics : Word → X → X → Bool)
    (hsem : ∀ data a b, edge (key b, data, key a) = semantics data a b) :
    let input := fun p : Nat × ((List X × Word) × X) =>
      CountedWordLoop.encodeWith (stateWord key) (p.1, p.2.1, [p.2.2])
    polyTime input (stateWord key) (fun p : Nat × ((List X × Word) × X) =>
      (p.2.1, reachRounds p.2.1.1 (semantics p.2.1.2) p.2.2 p.1)) :=
  reachRoundsTime_of_roundTime key semantics (roundTime key hne hinj edge hedge semantics hsem)

def initialWord {X : Type} (key : X → Word) (p : (List X × Word) × X) : Word :=
  pairWord (graphWord key) key p

open private TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding in
open private TopicsUA.CSP.readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
private theorem initialTime {X : Type} (key : X → Word) :
    polyTime (initialWord key) (CountedWordLoop.encodeWith (stateWord key))
      (fun p : (List X × Word) × X => (p.1.1.length, p.1, [p.2])) := by
  have hGraph : polyTime (initialWord key) (graphWord key)
      (Prod.fst : (List X × Word) × X → List X × Word) :=
    ScopeMask.pairFirst (graphWord key) key
  have hV := polyTime_comp hGraph (ScopeMask.pairFirst (verticesWord key) id)
  have hCountRaw : polyTime (verticesWord key) id (DomainHeader.unaryPrefix ∘ verticesWord key) :=
    RetainedPair.reencode (verticesWord key) (fun _ => rfl) (fun _ => rfl) DomainHeader.unaryPrefixTime
  have hCnt := polyTime_comp hV hCountRaw
  have hRoot : polyTime (initialWord key) key (Prod.snd : (List X × Word) × X → X) :=
    ScopeMask.pairSecond (graphWord key) key
  have hOne : polyTime key (verticesWord key) (fun a => [a]) := by
    have h := polyTime_comp RetainedPair.frameReportTime
      (TopicsUA.CSP.FrameEncoding.TableReplyParts.prependTime (TimeModelSpec.unary 1))
    exact RetainedPair.reencode key (fun _ => rfl) (fun _ => by
      simp only [verticesWord, listWord, FrameWordScansSpec.writeCounted, List.map_cons, List.map_nil,
        List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        Function.comp_apply, id_eq, Nat.zero_add]) h
  have hSeed := pairTime hGraph (polyTime_comp hRoot hOne)
  have hConcat := polyTime_comp (RetainedPair.fanout hCnt hSeed) RetainedPair.concatTime
  apply RetainedPair.reencode (id : (List X × Word) × X → _) (fun _ => rfl) ?_ hConcat
  rintro ⟨⟨vertices, data⟩, root⟩
  have hRead : TimeModelSpec.readUnary (verticesWord key vertices) =
      some (vertices.length, recordStream (vertices.map key)) := by
    have h := TopicsUA.CSP.readUnary_encode (vertices.length) (recordStream (vertices.map key))
    simpa only [verticesWord, listWord, FrameWordScansSpec.writeCounted, recordStream,
      List.length_map] using h
  simp only [Function.comp_apply, id_eq, CountedWordLoop.encodeWith,
    DomainHeader.unaryPrefix, hRead, Option.map_some, Option.getD_some]
  rfl

/-- Run the kernel on the size of the supplied ordered vertex list, reading
the explicit unary vertex count directly from the graph field. -/
theorem componentTime {X : Type} [DecidableEq X] (key : X → Word)
    (hne : ∀ a, key a ≠ []) (hinj : Function.Injective key)
    (edge : Word × Word × Word → Bool)
    (hedge : polyTime (tripleWord id) decisionBit edge)
    (semantics : Word → X → X → Bool)
    (hsem : ∀ data a b, edge (key b, data, key a) = semantics data a b) :
    polyTime (initialWord key) (stateWord key) (fun p : (List X × Word) × X =>
      (p.1, reach p.1.1 (semantics p.1.2) p.2)) := by
  have h := polyTime_comp (initialTime key)
    (iterateTime key semantics (roundTime key hne hinj edge hedge semantics hsem))
  exact RetainedPair.reencode (id : (List X × Word) × X → _)
    (fun _ => rfl) (by
      rintro ⟨⟨vertices, data⟩, root⟩
      simp only [Function.comp_apply, id_eq, reach, iterate_agrees]) h

end DecodedGraph

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec FrameEncodingSpec AffineComponentWordsSpec WordDecision

namespace ValueReach

open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

def inputWord (p : FrameRecord × Root) : Word := separatePair (writeRecord p.1, writeRoot p.2)

def edge (data : Word) (a b : Root) : Bool :=
  (readRecord data).elim false fun R => valueEdge R a b

private theorem rootKeyInjective : Function.Injective writeRoot := by
  intro a b h
  have ha : readRoot (writeRoot a) = some (a, []) :=
    readRoot_exact.mpr (List.append_nil _).symm
  have hb : readRoot (writeRoot b) = some (b, []) :=
    readRoot_exact.mpr (List.append_nil _).symm
  rw [h, hb] at ha
  exact congrArg Prod.fst (Option.some.inj ha).symm

private theorem rootKeyNonempty (root : Root) : writeRoot root ≠ [] := by
  simp [writeRoot, unary]

/-- The value reachability controller with its concrete frame and root setup.
The supplied edge routine must certify witnesses in the original table rows. -/
theorem time_of_edgeTime
    (wordEdge : Word × Word × Word → Bool)
    (hwordEdge : polyTime (tripleWord id) decisionBit wordEdge)
    (hcorrect : ∀ data a b, wordEdge (writeRoot b, data, writeRoot a) = edge data a b) :
    polyTime inputWord (DecodedGraph.verticesWord writeRoot)
      (fun p => reach (valueVertices p.1) (valueEdge p.1) p.2) := by
  let key := writeRoot
  have hR : polyTime inputWord writeRecord (Prod.fst : FrameRecord × Root → FrameRecord) :=
    FrameEncoding.ScopeMask.pairFirst writeRecord key
  have hword : polyTime inputWord id (fun p => writeRecord p.1) :=
    FrameEncoding.RetainedPair.reencode (id : FrameRecord × Root → _) (fun _ => rfl)
      (fun _ => rfl) hR
  have hroot : polyTime inputWord key (Prod.snd : FrameRecord × Root → Root) :=
    FrameEncoding.ScopeMask.pairSecond writeRecord key
  have hverts : polyTime inputWord (DecodedGraph.verticesWord key) (fun p => valueVertices p.1) :=
    FrameEncoding.RetainedPair.reencode (id : FrameRecord × Root → _)
      (fun _ => rfl) (fun _ => rfl) (FrameWordScans.polyTime_comp hR RootScan.countedTime)
  have hgraph : polyTime inputWord (DecodedGraph.graphWord key)
      (fun p => (valueVertices p.1, writeRecord p.1)) :=
    WordDecision.pairTime hverts hword
  have hstage : polyTime inputWord (DecodedGraph.initialWord key)
      (fun p => ((valueVertices p.1, writeRecord p.1), p.2)) :=
    WordDecision.pairTime hgraph hroot
  have hrun := DecodedGraph.componentTime key rootKeyNonempty rootKeyInjective
    wordEdge hwordEdge edge hcorrect
  have hp := FrameEncoding.ScopeMask.pairSecond (DecodedGraph.graphWord key)
    (DecodedGraph.verticesWord key)
  have ht := FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hstage hrun) hp
  apply FrameEncoding.RetainedPair.reencode (id : FrameRecord × Root → _)
    (fun _ => rfl) ?_ ht
  intro p
  have hEdge : edge (writeRecord p.1) = valueEdge p.1 := by
    funext a b
    simp [edge, FrameEncoding.recordRoundTrip.1]
  simp only [Function.comp_apply, id_eq, hEdge, key]

end ValueReach

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords.OrdinalScan

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def ordinalFrame (n : Nat) : FrameRecord := ⟨List.replicate n [0], []⟩

private theorem ordinalVertices (n : Nat) :
    valueVertices (ordinalFrame n) = (List.range n).map (fun i => (i, 0)) := by
  unfold valueVertices
  let fields := (ordinalFrame n).domains.zipIdx
  change fields.flatMap (fun p => p.1.map (fun a => (p.2, a))) = _
  have hall : ∀ p ∈ fields, p.1 = [0] := by
    intro p hp
    have hmem := List.fst_mem_of_mem_zipIdx hp
    exact (List.mem_replicate.mp (show p.1 ∈ List.replicate n [0] from hmem)).2
  rw [show fields.flatMap (fun p => p.1.map (fun a => (p.2, a))) =
    fields.flatMap (fun p => [(p.2, 0)]) from by
      apply List.flatMap_congr
      intro p hp
      rw [hall p hp]
      rfl]
  rw [← List.map_eq_flatMap, ← show fields.map Prod.snd = List.range n by
    simp [fields, ordinalFrame, List.range_eq_range']]
  rw [List.map_map]
  rfl

private theorem frameTime : polyTime unary writeRecord ordinalFrame := by
  let stage (n : Nat) : Word × Word := (unary n, unary 0)
  have hconst : polyTime id id (fun _ : Word => unary 0) :=
    FrameEncoding.ControlSummary.boundedLookup 0 _ _ (fun _ _ => rfl) (fun _ => Or.inl (by decide))
  have hid : polyTime id id (id : Word → Word) :=
    FrameWordScans.polyTime_comp FrameEncoding.RetainedPair.duplicateTime FrameEncoding.RetainedPair.secondTime
  have hstage : polyTime unary separatePair stage :=
    FrameEncoding.RetainedPair.reencode unary (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.RetainedPair.fanout hid hconst)
  have h := FrameWordScans.polyTime_comp hstage <|
    FrameWordScans.polyTime_comp FrameEncoding.RetainedPair.concatTime <|
    FrameWordScans.polyTime_comp (prependTime [true]) <|
    FrameWordScans.polyTime_comp (FrameEncoding.ExternalStreamCompilation.attachDomainsTime
      (writeList unary [0])) FrameEncoding.QueryDispatch.stripTime
  apply FrameEncoding.RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) ?_ h
  intro n
  have hread : readUnary (unary n ++ unary 0) = some (n, unary 0) := readUnary_exact.mpr rfl
  simp [Function.comp_apply, id_eq, stage, hread, FrameEncoding.ExternalStreamCompilation.attachDomains,
    FrameEncoding.QueryDispatch.strip, FrameEncoding.RetainedPair.nextArgument, ordinalFrame, writeRecord,
    writeList, List.flatMap_def]

private theorem tokenPrefix (i a : Nat) :
    FrameEncoding.DomainHeader.unaryPrefix (writeRoot (i, a)) = unary i := by
  unfold writeRoot FrameEncoding.DomainHeader.unaryPrefix
  rw [show readUnary (unary i ++ unary a) = some (i, unary a) from readUnary_exact.mpr rfl]
  rfl

/-- Enumerate all scope ordinals from an explicit unary variable count.
The existing ordered root scan is used with one zero token per variable. -/
theorem countedTime : polyTime unary (DecodedGraph.verticesWord unary) List.range := by
  let f (p : Word × Word) := FrameEncoding.DomainHeader.unaryPrefix p.2
  have ht : polyTime separatePair id f :=
    FrameWordScans.polyTime_comp FrameEncoding.RetainedPair.secondTime
      FrameEncoding.DomainHeader.unaryPrefixTime
  have hmap := OrderedWordScan.mappedTime f 1 ht (by
    intro store head
    unfold f FrameEncoding.DomainHeader.unaryPrefix
    cases h : readUnary head with
    | none => simp
    | some p =>
      obtain ⟨i, tail⟩ := p
      simp only [Option.map_some, Function.comp_apply, Option.getD_some, Nat.one_mul]
      rw [readUnary_exact.mp h, List.length_append]
      omega)
  have hc := FrameWordScans.polyTime_comp frameTime RootScan.countedTime
  have hstage : polyTime unary OrderedWordScan.inputWord
      (fun n => ([], (valueVertices (ordinalFrame n)).map writeRoot)) :=
    FrameWordScans.polyTime_comp hc (by
      exact FrameEncoding.RetainedPair.reencode FrameWordScansSpec.writeCounted
        (eb := (id : Word → Word)) (f := fun w => [false] ++ w)
        (fun _ => rfl) (fun _ => rfl) (prependTime [false]))
  have hraw := FrameWordScans.polyTime_comp hstage hmap
  have h := FrameWordScans.polyTime_comp
    (FrameEncoding.RetainedPair.fanout
      (eb := unary) (f := id) (FrameEncoding.RetainedPair.reencode unary
        (fun _ => rfl) (fun _ => rfl)
        (FrameWordScans.polyTime_comp FrameEncoding.RetainedPair.duplicateTime
          FrameEncoding.RetainedPair.secondTime)) hraw)
    FrameEncoding.RetainedPair.concatTime
  apply FrameEncoding.RetainedPair.reencode (id : Nat → Nat) (fun _ => rfl) ?_ h
  intro n
  simp [Function.comp_apply, id_eq, DecodedGraph.verticesWord, OrderedWordScan.listWord,
    FrameWordScansSpec.writeCounted, FrameWordScans.recordStream, ordinalVertices, List.map_map,
    Function.comp_def, tokenPrefix, f]

end TopicsUA.CSP.AffineComponentWords.OrdinalScan

namespace TopicsUA.CSP.AffineComponentWords

namespace RowWitness

open TimeModelSpec FrameEncodingSpec
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- A unary index and target carrier token together with one counted row. -/
def slotArgument (p : (Word × Word) × Word) : Word :=
  separatePair (separatePair p.1, p.2)

/-- Select a token by the previously computed scope position, and compare it
with the requested carrier token. A missing row coordinate fails the test. -/
def slot (counted : Word → Word) (p : (Word × Word) × Word) : Bool :=
  IndexedDomains.lookup (p.1.1, counted p.2) == true :: p.1.2

/-- A supplied checked counted-list conversion allows the same row lookup
on all words, with a missing or malformed lookup giving false. -/
theorem slotTime (counted : Word → Word) (hcounted : polyTime id id counted) :
    polyTime slotArgument decisionBit (slot counted) := by
  have hIdx : polyTime slotArgument id (fun p : (Word × Word) × Word => p.1.1) :=
    polyTime_comp (ScopeMask.pairFirst separatePair id) (ScopeMask.pairFirst id id)
  have hToken : polyTime slotArgument id (fun p : (Word × Word) × Word => p.1.2) :=
    polyTime_comp (ScopeMask.pairFirst separatePair id) RetainedPair.secondTime
  have hRow : polyTime slotArgument id (fun p : (Word × Word) × Word => counted p.2) :=
    polyTime_comp (ScopeMask.pairSecond separatePair id) hcounted
  have hLookup : polyTime slotArgument id (fun p : (Word × Word) × Word =>
      IndexedDomains.lookup (p.1.1, counted p.2)) :=
    polyTime_comp (g := IndexedDomains.lookup) (RetainedPair.fanout (eb := id) (ec := id) hIdx hRow) IndexedDomains.lookupTime
  have hExpected : polyTime slotArgument id (fun p : (Word × Word) × Word => true :: p.1.2) :=
    polyTime_comp hToken (prependTime [true])
  exact polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) hLookup hExpected)
    WordDecision.equalTime

theorem slot_write (counted : Word → Word)
    (hcounted : ∀ row, counted (writeList unary row) =
      FrameWordScansSpec.writeCounted (row.map unary))
    (i token : Nat) (row : List Nat) :
    slot counted ((unary i, unary token), writeList unary row) =
      (row[i]? == some token) := by
  unfold slot
  rw [hcounted, IndexedDomains.lookup_exact, List.getElem?_map]
  cases hr : row[i]? with
  | none => rfl
  | some a =>
    apply Bool.eq_iff_iff.mpr
    simp only [Option.map_some, FrameWordScansSpec.reply, beq_iff_eq, List.cons.injEq,
      true_and, Option.some.injEq]
    exact ⟨fun h => by simpa [unary] using congrArg List.length h,
      fun h => h ▸ rfl⟩

/-- Recover a separately encoded pair from a length-framed word. Insufficient
input is represented by two empty argument fields. -/
def decodePair (input : Word) : Word × Word :=
  (unpairWords input).getD ([], [])

private theorem decodeFieldsTime (parse : Word → Option (Word × Word))
    (hParse : polyTime id optionalPair parse) :
    polyTime id separatePair (fun input => (parse input).getD ([], [])) := by
  have hid : polyTime (id : Word → Word) id id :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hp : polyTime separatePair separatePair (id : Word × Word → Word × Word) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) hid
  have hrun : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map separatePair).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional hp)
    intro p
    cases p <;> rfl
  have h := polyTime_comp (polyTime_comp hParse hrun)
    (ControlSummary.replyOr_polyTime (separatePair ([], [])))
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  unfold ControlSummary.replyOr
  cases hu : parse input with
  | none => simp [hu]
  | some q => cases q; simp [TimeModelSpec.separatePair, hu]

theorem decodePairTime : polyTime id separatePair decodePair :=
  decodeFieldsTime unpairWords TopicsUA.CSP.unpairWords_polyTime

@[simp] theorem decodePair_write (a b : Word) :
    decodePair (pairWords a b) = (a, b) := by
  have h := (TopicsUA.CSP.unpairWords_exact (pairWords a b) a b).mpr rfl
  simp [decodePair, h]

/-- Store two position-token requests as separately length-framed pairs.
Each request is read through the checked row-coordinate lookup. -/
def both (counted : Word → Word) (p : Word × Word) : Bool :=
  let q := decodePair p.1
  slot counted (decodePair q.1, p.2) && slot counted (decodePair q.2, p.2)

theorem bothTime (counted : Word → Word) (hcounted : polyTime id id counted) :
    polyTime separatePair decisionBit (both counted) := by
  have hBothParts : polyTime separatePair separatePair
      (fun p : Word × Word => decodePair p.1) :=
    polyTime_comp (ScopeMask.pairFirst id id) decodePairTime
  have hOne : polyTime separatePair separatePair
      (fun p : Word × Word => decodePair (decodePair p.1).1) :=
    polyTime_comp (polyTime_comp hBothParts (ScopeMask.pairFirst id id)) decodePairTime
  have hTwo : polyTime separatePair separatePair
      (fun p : Word × Word => decodePair (decodePair p.1).2) :=
    polyTime_comp (polyTime_comp hBothParts RetainedPair.secondTime) decodePairTime
  have build (f : Word × Word → Word × Word)
      (hf : polyTime separatePair separatePair f) :
      polyTime separatePair slotArgument (fun p : Word × Word => (f p, p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout (eb := separatePair) (ec := id) hf RetainedPair.secondTime)
  exact WordDecision.binaryTime (· && ·)
    (polyTime_comp (g := slot counted) (build _ hOne) (slotTime counted hcounted))
    (polyTime_comp (g := slot counted) (build _ hTwo) (slotTime counted hcounted))

theorem both_write (counted : Word → Word)
    (hcounted : ∀ row, counted (writeList unary row) =
      FrameWordScansSpec.writeCounted (row.map unary))
    (i j a b : Nat) (row : List Nat) :
    both counted
      (pairWords (pairWords (unary i) (unary a)) (pairWords (unary j) (unary b)),
        writeList unary row) =
      (row[i]? == some a && row[j]? == some b) := by
  simp only [both, decodePair_write, slot_write counted hcounted]

/-- Read the first unary field, with zero as the total default. -/
def readKey (input : Word) : Nat :=
  ((readUnary input).map Prod.fst).getD 0

theorem readKeyTime : polyTime id unary readKey := by
  have h := polyTime_comp FrameEncoding.DomainHeader.unaryPrefixTime
    (ControlSummary.replyOr_polyTime (unary 0))
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  unfold FrameEncoding.DomainHeader.unaryPrefix readKey ControlSummary.replyOr
  cases ht : readUnary input with
  | none => simp [ht]
  | some p => cases p; simp [unary, ht]

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
@[simp] theorem readKey_write (a : Nat) (tail : Word) : readKey (unary a ++ tail) = a := by
  simp [readKey, show readUnary (unary a ++ tail) = some (a, tail) from readUnary_exact.mpr rfl]

/-- Read the original scope prefix of a table word, defaulting to an empty
scope if it is absent. Complete rows are carried separately. -/
def readScope (input : Word) : List Nat :=
  ((readCounted readUnary input).map Prod.fst).getD []

theorem readScopeTime (field : Word → Word) (hfield : polyTime id id field)
    (hexact : ∀ input, field input =
      ((readCounted readUnary input).map fun (xs, _) => writeList unary xs).getD []) :
    polyTime id (writeList unary) readScope := by
  have h := polyTime_comp hfield (ControlSummary.replyOr_polyTime (writeList unary []))
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  simp only [Function.comp_apply, id_eq, hexact, readScope, ControlSummary.replyOr]
  cases readCounted readUnary input with
  | none => rfl
  | some p => rcases p with ⟨xs, tail⟩; simp [writeList, unary]

def scopeIndex (p : Word × Word) : Nat :=
  (readScope p.2).idxOf (readKey p.1)

theorem scopeIndexTime (field : Word → Word) (hfield : polyTime id id field)
    (hexact : ∀ input, field input =
      ((readCounted readUnary input).map fun (xs, _) => writeList unary xs).getD []) :
    polyTime separatePair unary scopeIndex := by
  have hOne : polyTime separatePair unary (fun p : Word × Word => readKey p.1) :=
    polyTime_comp (ScopeMask.pairFirst id id) readKeyTime
  have hTwo : polyTime separatePair (writeList unary) (fun p : Word × Word => readScope p.2) :=
    polyTime_comp RetainedPair.secondTime (readScopeTime field hfield hexact)
  have hConcat := polyTime_comp (RetainedPair.fanout hOne hTwo) RetainedPair.concatTime
  have hInput : polyTime separatePair UnaryIndex.inputWord
      (fun p : Word × Word => (readKey p.1, readScope p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) hConcat
  exact polyTime_comp (g := fun p : Nat × List Nat => p.2.idxOf p.1) hInput UnaryIndex.time

open private readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding in
theorem scopeIndex_write (a : Nat) (T : TableRecord) :
    scopeIndex (unary a, writeTable T) = T.scope.idxOf a := by
  have h : readCounted readUnary (writeTable T) =
      some (T.scope, writeList (writeList unary) T.rows) :=
    (readValues_exact _ _ _).mpr rfl
  have hkey : readKey (unary a) = a := by simpa only [List.append_nil] using readKey_write a []
  simp [scopeIndex, readScope, h, hkey]

open AffineComponentWordsSpec

def rootFields (input : Word) : Word × Word :=
  (splitIdentifier input).getD ([], [])

theorem rootFieldsTime : polyTime id separatePair rootFields :=
  decodeFieldsTime splitIdentifier splitIdentifierTime

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
@[simp] theorem rootFields_write (root : Root) :
    rootFields (writeRoot root) = (unary root.1, unary root.2) := by
  simp [rootFields, splitIdentifier, writeRoot, show
    readUnary (unary root.1 ++ unary root.2) = some (root.1, unary root.2) from
      readUnary_exact.mpr rfl]

def tableRowsField (input : Word) : Word :=
  ((TablePrefix.splitScope input).map Prod.snd).getD []

theorem tableRowsFieldTime : polyTime id id tableRowsField := by
  have hget : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
    intro p
    cases p <;> rfl
  exact polyTime_comp (g := fun p => (p.map Prod.snd).getD []) TablePrefix.splitScopeTime hget

open private readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding in
@[simp] theorem tableRowsField_write (T : TableRecord) :
    tableRowsField (writeTable T) = writeList (writeList unary) T.rows := by
  have h : readCounted readUnary (writeTable T) =
      some (T.scope, writeList (writeList unary) T.rows) :=
    (readValues_exact _ _ _).mpr rfl
  simp [tableRowsField, TablePrefix.splitScope, h]

def countedRows (input : Word) : Word :=
  DomainHeader.unaryPrefix input ++ ((PrefixScan.unaryLists input).map Prod.fst).getD []

theorem countedRowsTime : polyTime id id countedRows := by
  have hFirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    ScopeMask.pairFirst id id
  have hget : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional hFirst)
    intro p
    cases p <;> rfl
  exact polyTime_comp
    (RetainedPair.fanout DomainHeader.unaryPrefixTime (polyTime_comp PrefixScan.unaryListsTime hget))
    RetainedPair.concatTime

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
@[simp] theorem countedRows_write (rows : List (List Nat)) :
    countedRows (writeList (writeList unary) rows) =
      FrameWordScansSpec.writeCounted (rows.map (writeList unary)) := by
  have h : PrefixScan.unaryLists (writeList (writeList unary) rows) =
      some (FrameWordScans.recordStream (rows.map (writeList unary)), []) := by
    simpa using PrefixScan.unaryLists_written rows []
  have hn : readUnary (writeList (writeList unary) rows) =
      some (rows.length, rows.flatMap (writeList unary)) := readUnary_exact.mpr rfl
  simp [countedRows, DomainHeader.unaryPrefix, h, hn, FrameWordScansSpec.writeCounted,
    FrameWordScans.recordStream]

def rootRequest (p : Word × Word) : Word :=
  let fields := rootFields p.1
  pairWords (unary (scopeIndex (fields.1, p.2))) fields.2

theorem rootRequestTime : polyTime separatePair id rootRequest := by
  have hFields : polyTime separatePair separatePair (fun p : Word × Word => rootFields p.1) :=
    polyTime_comp (ScopeMask.pairFirst id id) rootFieldsTime
  have hFirst := polyTime_comp hFields (ScopeMask.pairFirst id id)
  have hSecond := polyTime_comp hFields RetainedPair.secondTime
  have hInput : polyTime separatePair separatePair
      (fun p : Word × Word => ((rootFields p.1).1, p.2)) :=
    RetainedPair.fanout (eb := id) (ec := id) hFirst RetainedPair.secondTime
  have hIndex : polyTime separatePair unary (fun p : Word × Word => scopeIndex ((rootFields p.1).1, p.2)) :=
    polyTime_comp (g := scopeIndex) hInput
      (scopeIndexTime tableScopeField tableScopeFieldTime (by
        intro input
        unfold tableScopeField TablePrefix.splitScope
        cases readCounted readUnary input <;> rfl))
  exact polyTime_comp (RetainedPair.fanout (eb := unary) (ec := id) hIndex hSecond)
    TopicsUA.CSP.pairWords_polyTime

@[simp] theorem rootRequest_write (root : Root) (T : TableRecord) :
    rootRequest (writeRoot root, writeTable T) =
      pairWords (unary (T.scope.idxOf root.1)) (unary root.2) := by
  simp [rootRequest, scopeIndex_write]

def requests (p : Word × Word) : Word :=
  let roots := decodePair p.1
  pairWords (rootRequest (roots.1, p.2)) (rootRequest (roots.2, p.2))

private theorem rootPairTime : polyTime separatePair separatePair (fun p : Word × Word => decodePair p.1) :=
  polyTime_comp (ScopeMask.pairFirst id id) decodePairTime

theorem requestsTime : polyTime separatePair id requests := by
  have hA := polyTime_comp rootPairTime (ScopeMask.pairFirst id id)
  have hB := polyTime_comp rootPairTime RetainedPair.secondTime
  have make (f : Word × Word → Word) (hf : polyTime separatePair id f) :
      polyTime separatePair id (fun p : Word × Word => rootRequest (f p, p.2)) :=
    polyTime_comp (g := rootRequest) (RetainedPair.fanout (eb := id) (ec := id) hf RetainedPair.secondTime)
      rootRequestTime
  exact polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) (make _ hA) (make _ hB))
    TopicsUA.CSP.pairWords_polyTime

/-- Test whether the ordered row list contains a single witness for both
values. Both positions come from the original ordered scope. -/
def tableHasRow (p : Word × Word) : Bool :=
  OrderedWordScan.anyRaw (both PrefixScan.countedNaturals)
    (requests p, countedRows (tableRowsField p.2))

theorem tableHasRowTime : polyTime separatePair decisionBit tableHasRow := by
  have hRows := polyTime_comp RetainedPair.secondTime
    (polyTime_comp tableRowsFieldTime countedRowsTime)
  have hPair : polyTime separatePair separatePair
      (fun p : Word × Word => (requests p, countedRows (tableRowsField p.2))) :=
    RetainedPair.fanout (eb := id) (ec := id) requestsTime hRows
  exact polyTime_comp hPair
    (OrderedWordScan.anyRawTime _ (bothTime _ PrefixScan.countedNaturalsTime))

set_option maxHeartbeats 1000000 in
theorem tableHasRow_write (a b : Root) (T : TableRecord) :
    tableHasRow (pairWords (writeRoot a) (writeRoot b), writeTable T) =
      T.rows.any (fun row => row[T.scope.idxOf a.1]? == some a.2 &&
        row[T.scope.idxOf b.1]? == some b.2) := by
  unfold tableHasRow requests
  simp only [decodePair_write, rootRequest_write, tableRowsField_write, countedRows_write]
  rw [show FrameWordScansSpec.writeCounted (T.rows.map (writeList unary)) =
    OrderedWordScan.listWord (T.rows.map (writeList unary)) from rfl]
  rw [OrderedWordScan.anyRaw_agrees]
  rw [List.any_map]
  apply List.any_congr rfl
  intro row
  exact both_write PrefixScan.countedNaturals PrefixScan.countedNaturals_written
    (T.scope.idxOf a.1) (T.scope.idxOf b.1) a.2 b.2 row

def firstScopeContains (p : Word × Word) : Bool :=
  tableScopeContains ((rootFields (decodePair p.1).1).1, p.2)

def secondScopeContains (p : Word × Word) : Bool :=
  tableScopeContains ((rootFields (decodePair p.1).2).1, p.2)

private theorem containsFromTime (f : Word × Word → Word) (hf : polyTime separatePair id f) :
    polyTime separatePair decisionBit (fun p : Word × Word =>
      tableScopeContains ((rootFields (f p)).1, p.2)) := by
  have hFirst := polyTime_comp (polyTime_comp hf rootFieldsTime) (ScopeMask.pairFirst id id)
  exact polyTime_comp (g := tableScopeContains)
    (RetainedPair.fanout (eb := id) (ec := id) hFirst RetainedPair.secondTime) tableScopeContainsTime

/-- A table-local value-edge test, on total word data. Its value witnesses
must occur in the same original row. -/
def tableEdge (p : Word × Word) : Bool :=
  firstScopeContains p && secondScopeContains p && tableHasRow p

theorem tableEdgeTime : polyTime separatePair decisionBit tableEdge :=
  WordDecision.binaryTime (· && ·)
    (WordDecision.binaryTime (· && ·)
      (containsFromTime _ (polyTime_comp rootPairTime (ScopeMask.pairFirst id id)))
      (containsFromTime _ (polyTime_comp rootPairTime RetainedPair.secondTime)))
    tableHasRowTime

theorem tableEdge_write (a b : Root) (T : TableRecord) :
    tableEdge (pairWords (writeRoot a) (writeRoot b), writeTable T) = rowEdge T a b := by
  simp [tableEdge, firstScopeContains, secondScopeContains, tableScopeContains_write,
    tableHasRow_write, rowEdge]

def frameTablesField (input : Word) : Word :=
  ((PrefixScan.unaryLists input).map Prod.snd).getD []

theorem frameTablesFieldTime : polyTime id id frameTablesField := by
  have hget : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
    intro p
    cases p <;> rfl
  exact polyTime_comp (g := fun p => (p.map Prod.snd).getD []) PrefixScan.unaryListsTime hget

@[simp] theorem frameTablesField_write (R : FrameRecord) :
    frameTablesField (FrameEncodingSpec.writeRecord R) = writeList writeTable R.tables := by
  unfold frameTablesField FrameEncodingSpec.writeRecord
  rw [PrefixScan.unaryLists_written]
  rfl

def countedTables (input : Word) : Word :=
  DomainHeader.unaryPrefix input ++ ((PrefixScan.tables input).map Prod.fst).getD []

theorem countedTablesTime : polyTime id id countedTables := by
  have hFirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    ScopeMask.pairFirst id id
  have hget : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional hFirst)
    intro p
    cases p <;> rfl
  exact polyTime_comp
    (RetainedPair.fanout DomainHeader.unaryPrefixTime (polyTime_comp PrefixScan.tablesTime hget))
    RetainedPair.concatTime

def frameTables (input : Word) : Word :=
  countedTables (frameTablesField input)

theorem frameTablesTime : polyTime id id frameTables :=
  polyTime_comp frameTablesFieldTime countedTablesTime

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
@[simp] theorem frameTables_write (R : FrameRecord) :
    frameTables (FrameEncodingSpec.writeRecord R) =
      FrameWordScansSpec.writeCounted (R.tables.map writeTable) := by
  unfold frameTables
  rw [frameTablesField_write]
  have h : PrefixScan.tables (writeList writeTable R.tables) =
      some (FrameWordScans.recordStream (R.tables.map writeTable), []) := by
    simpa using PrefixScan.tables_written R.tables []
  have hn : readUnary (writeList writeTable R.tables) =
      some (R.tables.length, R.tables.flatMap writeTable) := readUnary_exact.mpr rfl
  simp [countedTables, DomainHeader.unaryPrefix, h, hn, FrameWordScansSpec.writeCounted,
    FrameWordScans.recordStream]

/-- For the graph scan the three fields are the candidate predecessor, the
original frame word, and the candidate next vertex, in that order. -/
def checkedSyntax (p : Word × Word × Word) : Bool :=
  (FrameEncodingSpec.readRecord p.2.1).isSome

def rootFrameTables (p : Word × Word × Word) : Word :=
  frameTables p.2.1

def pairedRoots (p : Word × Word × Word) : Word :=
  pairWords p.2.2 p.1

def anyTableEdge (p : Word × Word × Word) : Bool :=
  OrderedWordScan.anyRaw tableEdge (pairedRoots p, rootFrameTables p)

def sameVariable (p : Word × Word × Word) : Bool :=
  (rootFields p.2.2).1 == (rootFields p.1).1

/-- The table stream is consulted only for a complete original frame and
distinct variables. Both endpoint values must occur in one original row. -/
def rawValueEdge (p : Word × Word × Word) : Bool :=
  checkedSyntax p && (!sameVariable p && anyTableEdge p)

open WordDecision (tripleWord)

private theorem dataTime : polyTime (tripleWord id) id (fun p : Word × Word × Word => p.2.1) :=
  polyTime_comp (ScopeMask.pairSecond id separatePair) (ScopeMask.pairFirst id id)

private theorem nextVertexTime : polyTime (tripleWord id) id (fun p : Word × Word × Word => p.2.2) :=
  polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime

private theorem predecessorTime : polyTime (tripleWord id) id (fun p : Word × Word × Word => p.1) :=
  ScopeMask.pairFirst id separatePair

theorem rawValueEdgeTime : polyTime (tripleWord id) decisionBit rawValueEdge := by
  have hSyntax : polyTime id decisionBit (fun w : Word => (FrameEncodingSpec.readRecord w).isSome) :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.forget FrameEncoding.RecordSyntax.syntaxTime)
  have hData : polyTime (tripleWord id) id rootFrameTables :=
    polyTime_comp dataTime frameTablesTime
  have hRoots : polyTime (tripleWord id) id pairedRoots :=
    polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) nextVertexTime predecessorTime)
      TopicsUA.CSP.pairWords_polyTime
  have hAny : polyTime (tripleWord id) decisionBit anyTableEdge :=
    polyTime_comp (g := OrderedWordScan.anyRaw tableEdge)
      (RetainedPair.fanout (eb := id) (ec := id) hRoots hData)
      (OrderedWordScan.anyRawTime _ tableEdgeTime)
  have hNext := polyTime_comp (polyTime_comp nextVertexTime rootFieldsTime) (ScopeMask.pairFirst id id)
  have hPred := polyTime_comp (polyTime_comp predecessorTime rootFieldsTime) (ScopeMask.pairFirst id id)
  have hSame : polyTime (tripleWord id) decisionBit sameVariable :=
    polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) hNext hPred)
      WordDecision.equalTime
  exact WordDecision.binaryTime (· && ·) (polyTime_comp (g := fun w : Word => (FrameEncodingSpec.readRecord w).isSome) dataTime hSyntax)
    (WordDecision.binaryTime (fun same hit => !same && hit) hSame hAny)

private theorem unaryEqual (a b : Nat) : (unary a == unary b) = (a == b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun h => by simpa [unary] using congrArg List.length h, fun h => h ▸ rfl⟩

set_option maxHeartbeats 1000000 in
theorem rawValueEdge_write (data : Word) (a b : Root) :
    rawValueEdge (writeRoot b, data, writeRoot a) =
      (FrameEncodingSpec.readRecord data).elim false (fun R => valueEdge R a b) := by
  cases hr : FrameEncodingSpec.readRecord data with
  | none => simp [rawValueEdge, checkedSyntax, hr]
  | some R =>
    have hw : data = FrameEncodingSpec.writeRecord R := (FrameEncoding.recordRoundTrip.2 data R hr).symm
    unfold rawValueEdge checkedSyntax
    simp only [hr, Option.isSome_some, Option.elim, Bool.true_and]
    rw [hw]
    unfold sameVariable anyTableEdge pairedRoots rootFrameTables valueEdge
    simp only [rootFields_write, unaryEqual, frameTables_write, bne]
    congr 1
    rw [show FrameWordScansSpec.writeCounted (R.tables.map writeTable) =
      OrderedWordScan.listWord (R.tables.map writeTable) from rfl, OrderedWordScan.anyRaw_agrees,
      List.any_map]
    apply List.any_congr rfl
    intro table
    exact tableEdge_write a b table

end RowWitness

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec
open Polynomial (C X)

namespace PolynomialReports

open private polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

/-- Charge the sum of the encoded reports of a bounded prefix scan.
Every remaining input is a suffix of the original word. -/
private theorem outputBound (readOne : Word → Word → Option (Word × Word)) (p : Polynomial Nat)
    (hbound : ∀ store input out tail, readOne store input = some (out, tail) →
      tail.length ≤ input.length ∧ out.length ≤ p.eval (store.length + input.length))
    (store : Word) (n : Nat) {input tail : Word} {reports : List Word}
    (h : readList (readOne store) n input = some (reports, tail)) :
    tail.length ≤ input.length ∧
      (FrameWordScans.recordStream reports).length ≤
        n * (2 * p.eval (store.length + input.length) + 1) := by
  induction n generalizing input tail reports with
  | zero =>
    change some ([], input) = some (reports, tail) at h
    cases h
    simp [FrameWordScans.recordStream]
  | succ n ih =>
    obtain ⟨⟨out, rest⟩, h₁, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨outs, tail'⟩, h₂, h⟩ := Option.bind_eq_some_iff.mp h
    change some (out :: outs, tail') = some (reports, tail) at h
    cases h
    obtain ⟨hLen, hOut⟩ := hbound store input out rest h₁
    obtain ⟨hRest, hOuts⟩ := ih h₂
    have hMono : p.eval (store.length + rest.length) ≤ p.eval (store.length + input.length) :=
      polynomial_eval_mono p (Nat.add_le_add_left hLen store.length)
    have hCost := Nat.mul_le_mul_left n (show 2 * p.eval (store.length + rest.length) + 1 ≤
        2 * p.eval (store.length + input.length) + 1 by omega)
    refine ⟨hRest.trans hLen, ?_⟩
    have hCons : (FrameWordScans.recordStream (out :: outs)).length =
        2 * out.length + 1 + (FrameWordScans.recordStream outs).length := by
      simp only [FrameWordScans.recordStream, List.flatMap_cons, List.length_append, pairWords_length,
        List.length_nil, Nat.add_zero]
    calc
      _ = 2 * out.length + 1 + (FrameWordScans.recordStream outs).length := hCons
      _ ≤ 2 * p.eval (store.length + input.length) + 1 +
          n * (2 * p.eval (store.length + input.length) + 1) :=
        Nat.add_le_add (by omega) (hOuts.trans hCost)
      _ = _ := (Nat.add_comm _ _).trans (Nat.succ_mul n _).symm

private theorem stateBound (readOne : Word → Word → Option (Word × Word)) (p : Polynomial Nat)
    (hbound : ∀ store input out tail, readOne store input = some (out, tail) →
      tail.length ≤ input.length ∧ out.length ≤ p.eval (store.length + input.length)) :
    ∀ (n : Nat) (state : FrameEncoding.TableScan.ScanState) i, i ≤ n →
      (FrameEncoding.TableScan.encodeState ((FrameEncoding.TableScan.stepState readOne)^[i] state)).length ≤
        (X + C 2 * X * (C 2 * p + C 1)).eval
          (FrameEncoding.CountedWordLoop.encodeWith FrameEncoding.TableScan.encodeState (n, state)).length := by
  intro n state i hi
  rw [FrameEncoding.TableScan.iteratedState_agrees]
  cases state with
  | none =>
    change ((FrameEncoding.TableScan.step readOne)^[i] []).length ≤ _
    rw [Function.iterate_fixed (FrameEncoding.TableScan.step_empty readOne)]
    exact Nat.zero_le _
  | some fields =>
    obtain ⟨store, written, remaining⟩ := fields
    let L := (FrameEncoding.CountedWordLoop.encodeWith FrameEncoding.TableScan.encodeState
      (n, some (store, written, remaining))).length
    change ((FrameEncoding.TableScan.step readOne)^[i]
      (FrameEncoding.TableScan.state store written remaining)).length ≤
      (X + C 2 * X * (C 2 * p + C 1)).eval L
    rw [FrameEncoding.TableScan.iterate_state]
    have hLen : 2 * store.length + 2 * written.length + remaining.length + 3 ≤ L := by
      simp only [L, FrameEncoding.CountedWordLoop.encodeWith, FrameEncoding.TableScan.encodeState,
        List.length_append, FrameEncoding.TableScan.state_length]
      omega
    have hn : n ≤ L := by simp [L, FrameEncoding.CountedWordLoop.encodeWith, unary]
    have hStore : p.eval (store.length + remaining.length) ≤ p.eval L :=
      polynomial_eval_mono p (by omega)
    change _ ≤ (X + C 2 * X * (C 2 * p + C 1)).eval L
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    cases h : readList (readOne store) i remaining with
    | none => exact Nat.zero_le _
    | some r =>
      obtain ⟨reports, tail⟩ := r
      simp only [Option.map_some, Option.getD_some, FrameEncoding.TableScan.state_length,
        List.length_append]
      obtain ⟨htail, hout⟩ := outputBound readOne p hbound store i h
      have hmul := Nat.mul_le_mul_left i
        (show 2 * p.eval (store.length + remaining.length) + 1 ≤ 2 * p.eval L + 1 by omega)
      have hi' := Nat.mul_le_mul_right (2 * p.eval L + 1) (hi.trans hn)
      have hout' := hout.trans (hmul.trans hi')
      change (reports.flatMap (fun report => pairWords report [])).length ≤ _ at hout'
      rw [Nat.mul_assoc 2 L]
      omega

/-- A counted scan may output a polynomial number of bits per record.
The whole loop still has a verified polynomial bound on configurations. -/
theorem collectTime (readOne : Word → Word → Option (Word × Word)) (p : Polynomial Nat)
    (hbound : ∀ store input out tail, readOne store input = some (out, tail) →
      tail.length ≤ input.length ∧ out.length ≤ p.eval (store.length + input.length))
    (hOne : polyTime separatePair optionalPair (fun q : Word × Word => readOne q.1 q.2)) :
    polyTime optionalPair optionalPair (FrameEncoding.TableScan.collect readOne) := by
  open FrameEncoding.TableScan FrameEncoding.CountedWordLoop FrameEncoding.RetainedPair in
  have hprep : polyTime optionalPair (encodeWith encodeState) prepareState :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun _ => rfl) (fun input => by
        unfold encodeWith encode
        change unary (prepare input).1 ++ encodeState (prepareState input).2 =
          unary (prepare input).1 ++ (prepare input).2
        rw [prepareState_enc]) prepareTime
  open FrameEncoding.TableScan FrameEncoding.CountedWordLoop FrameEncoding.RetainedPair in
  have h := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hprep
      (iterateEncodedTime (stepStateTime readOne hOne) _ (stateBound readOne p hbound)))
    (reencode encodeState (fun _ => rfl) (fun _ => rfl) finishTime)
  open FrameEncoding.TableScan FrameEncoding.RetainedPair in
  apply reencode (id : Option (Word × Word) → Option (Word × Word)) (fun _ => rfl) ?_ h
  intro input
  simp only [Function.comp_apply, id_eq, iteratedState_agrees, prepareState_enc]
  exact congrArg optionalPair (FrameEncoding.TableScan.collect_agrees _ _).symm

end PolynomialReports

end TopicsUA.CSP.AffineComponentWords
namespace TopicsUA.CSP.AffineComponentWords.RelabelTable

open TimeModelSpec FrameEncodingSpec AffineComponentWordsSpec WordDecision
open FrameEncoding

open private readUnary_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def report (p : Word × Word) : Word := unary (RowWitness.scopeIndex (p.2, p.1))

private theorem reportTime : polyTime separatePair id report := by
  have h := FrameWordScans.polyTime_comp RetainedPair.swapTime
    (RowWitness.scopeIndexTime tableScopeField tableScopeFieldTime (fun input => by
      unfold tableScopeField FrameEncoding.TablePrefix.splitScope
      cases FrameEncodingSpec.readCounted readUnary input with
      | none => rfl
      | some p => cases p; rfl))
  exact RetainedPair.reencode (id : Word × Word → _) (eb := unary)
    (f := fun p : Word × Word => RowWitness.scopeIndex (p.2, p.1))
    (fun _ => rfl) (fun _ => rfl) h

private theorem reportBound (store head : Word) :
    (report (store, head)).length ≤ 1 * (store.length + head.length + 1) := by
  have hs : (RowWitness.readScope store).length ≤ store.length := by
    unfold RowWitness.readScope
    cases h : FrameEncodingSpec.readCounted readUnary store with
    | none => simp
    | some p =>
      obtain ⟨xs, tail⟩ := p
      simp only [Option.map_some, Option.getD_some]
      have he := (readValues_exact xs store tail).mp h
      simp [he, writeList, unary]
  have hi := (List.idxOf_le_length (a := RowWitness.readKey head)
    (l := RowWitness.readScope store)).trans hs
  simp only [report, RowWitness.scopeIndex, unary, List.length_append, List.length_replicate,
    List.length_singleton, Nat.one_mul]
  omega

private theorem report_written (kept : List Nat) (i : Nat) :
    report (writeList unary kept, unary i) = unary (kept.idxOf i) := by
  have hi : RowWitness.readKey (unary i) = i := by
    simpa using RowWitness.readKey_write i []
  have hk : FrameEncodingSpec.readCounted readUnary (writeList unary kept) = some (kept, []) :=
    (readValues_exact _ _ _).mpr (List.append_nil _).symm
  simp [report, RowWitness.scopeIndex, RowWitness.readScope, hi, hk]

private def reportStream (p : Word × Word) : Word :=
  OrderedWordScan.mappedRaw report (p.1, PrefixScan.countedNaturals p.2)

private theorem reportStreamTime : polyTime separatePair id reportStream :=
  FrameWordScans.polyTime_comp (RetainedPair.mapRight false PrefixScan.countedNaturalsTime)
    (by
      exact RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl)
        (OrderedWordScan.mappedRawTime report 1 reportTime reportBound))

def scope (p : Word × Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (DomainHeader.unaryPrefix p.2 ++ reportStream p))

theorem scopeTime : polyTime separatePair id scope := by
  have hlen := FrameWordScans.polyTime_comp RetainedPair.secondTime DomainHeader.unaryPrefixTime
  have hpair := RetainedPair.fanout hlen reportStreamTime
  have h := FrameWordScans.polyTime_comp hpair
    (FrameWordScans.polyTime_comp RetainedPair.concatTime
      (FrameWordScans.polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime))
  exact RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl) h

theorem scope_written (kept original : List Nat) :
    scope (writeList unary kept, writeList unary original) =
      writeList unary (original.map kept.idxOf) := by
  have hhead : readUnary (writeList unary original) =
      some (original.length, original.flatMap unary) := readUnary_exact.mpr rfl
  have h :=
    OrderedWordScan.mappedRaw_agrees report (writeList unary kept) (original.map unary)
  have hreport : reportStream (writeList unary kept, writeList unary original) =
      FrameWordScans.recordStream ((original.map kept.idxOf).map unary) := by
    unfold reportStream
    rw [PrefixScan.countedNaturals_written]
    change OrderedWordScan.mappedRaw report
      (writeList unary kept, OrderedWordScan.listWord (original.map unary)) = _
    rw [h]
    simp only [List.map_map, Function.comp_def, report_written]
  unfold scope FrameEncoding.DomainHeader.unaryPrefix
  rw [hhead, hreport]
  simp only [Option.map_some, Function.comp_apply, Option.getD_some]
  have he : unary original.length ++ FrameWordScans.recordStream ((original.map kept.idxOf).map unary) =
      FrameWordScansSpec.writeCounted ((original.map kept.idxOf).map unary) := by
    simp [FrameWordScansSpec.writeCounted, FrameWordScans.recordStream]
  rw [he, CountedRecords.flatten_writeCounted]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, writeList, List.flatMap_def]

/-- Relabel the identifiers of one table and copy its original row bytes. -/
def record (p : Word × Word) : Word :=
  scope (p.1, tableScopeField p.2) ++ RowWitness.tableRowsField p.2

theorem recordTime : polyTime separatePair id record := by
  have hs : polyTime separatePair id (fun p : Word × Word => scope (p.1, tableScopeField p.2)) := by
    have h := FrameWordScans.polyTime_comp (RetainedPair.mapRight false tableScopeFieldTime) scopeTime
    exact RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl) h
  have hr := FrameWordScans.polyTime_comp RetainedPair.secondTime RowWitness.tableRowsFieldTime
  exact FrameWordScans.polyTime_comp (RetainedPair.fanout hs hr) RetainedPair.concatTime

theorem record_written (kept : List Nat) (T : TableRecord) :
    record (writeList unary kept, FrameEncodingSpec.writeTable T) =
      FrameEncodingSpec.writeTable (relabelTable kept T) := by
  unfold record
  rw [tableScopeField_write, RowWitness.tableRowsField_write, scope_written]
  rfl

end TopicsUA.CSP.AffineComponentWords.RelabelTable

namespace TopicsUA.CSP.AffineComponentWords.OrderedWordScan

open TimeModelSpec FrameEncoding
open Polynomial (C X)
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

/-- Map a bit transducer over a counted stream, including cases where
individual reports may be polynomially larger than an input record. -/
theorem mappedRawTimePolynomial (report : Word × Word → Word)
    (hreport : polyTime separatePair id report) :
    polyTime separatePair id (mappedRaw report) := by
  obtain ⟨p, hp⟩ := FrameWordScans.encodedOutputSize hreport
  let budget := p.comp (C 2 * X + C 1)
  have hbound : ∀ store input out tail, readReport report store input = some (out, tail) →
      tail.length ≤ input.length ∧ out.length ≤ budget.eval (store.length + input.length) := by
    intro store input out tail hs
    obtain ⟨⟨head, rest⟩, hpair, hout⟩ := Option.bind_eq_some_iff.mp hs
    change some (report (store, head), rest) = some (out, tail) at hout
    cases hout
    have hi := congrArg List.length ((unpairWords_exact _ _ _).mp hpair)
    rw [pairWords_length] at hi
    have harg : (separatePair (store, head)).length ≤ 2 * (store.length + input.length) + 1 := by
      rw [separatePair_length]
      omega
    exact ⟨by omega, (hp (store, head)).trans (by
      simpa [budget] using polynomial_eval_mono p harg)⟩
  have hc := PolynomialReports.collectTime (readReport report) budget hbound
    (readReportTime report hreport)
  have hprep : polyTime separatePair optionalPair (fun p : Word × Word => some p) :=
    RetainedPair.reencode separatePair (eb := (id : Word → Word)) (f := fun w => [true] ++ w)
      (fun _ => rfl) (fun _ => rfl) (prependTime [true])
  have hresult : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
  exact FrameWordScans.polyTime_comp (FrameWordScans.polyTime_comp hprep hc) hresult

theorem mappedTimePolynomial (report : Word × Word → Word)
    (hreport : polyTime separatePair id report) :
    polyTime inputWord id (fun p : Word × List Word =>
      FrameWordScans.recordStream (p.2.map fun x => report (p.1, x))) :=
  RetainedPair.reencode (eb := (id : Word → Word)) (f := mappedRaw report)
    (fun p : Word × List Word => (p.1, listWord p.2))
    (fun _ => rfl) (fun p => (mappedRaw_agrees report p.1 p.2).symm)
    (mappedRawTimePolynomial report hreport)

end TopicsUA.CSP.AffineComponentWords.OrderedWordScan

namespace TopicsUA.CSP.AffineComponentWords.RelabelTable

open TimeModelSpec FrameEncodingSpec AffineComponentWordsSpec WordDecision
open FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

def recordsInput (p : List Nat × List TableRecord) : Word :=
  separatePair (writeList unary p.1, OrderedWordScan.listWord (p.2.map FrameEncodingSpec.writeTable))

/-- Relabel the selected occurrences sequentially and write the original
row payload from each occurrence in its original order. -/
theorem recordsTime :
    polyTime recordsInput (writeList FrameEncodingSpec.writeTable)
      (fun p => p.2.map (relabelTable p.1)) := by
  have hreport := OrderedWordScan.mappedTimePolynomial record recordTime
  have hMap : polyTime recordsInput id (fun p => FrameWordScans.recordStream
      ((p.2.map (relabelTable p.1)).map FrameEncodingSpec.writeTable)) := by
    apply RetainedPair.reencode
      (fun p : List Nat × List TableRecord => (writeList unary p.1, p.2.map FrameEncodingSpec.writeTable))
      (fun _ => rfl) ?_ hreport
    rintro ⟨kept, tables⟩
    simp [List.map_map, Function.comp_def, record_written]
  have hlen : polyTime recordsInput unary (fun p => p.2.length) := by
    have h := FrameWordScans.polyTime_comp RetainedPair.secondTime DomainHeader.unaryPrefixTime
    apply RetainedPair.reencode
      (fun p : List Nat × List TableRecord => (writeList unary p.1,
        OrderedWordScan.listWord (p.2.map FrameEncodingSpec.writeTable))) (fun _ => rfl) ?_ h
    rintro ⟨kept, tables⟩
    unfold OrderedWordScan.listWord FrameWordScansSpec.writeCounted DomainHeader.unaryPrefix
    simp only [List.length_map, Function.comp_apply, id_eq]
    rw [readUnary_exact.mpr rfl]
    rfl
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hlen hMap)
    (FrameWordScans.polyTime_comp RetainedPair.concatTime
      (FrameWordScans.polyTime_comp CountedRecords.flattenTime QueryDispatch.stripTime))
  apply RetainedPair.reencode (id : List Nat × List TableRecord → _) (fun _ => rfl) ?_ h
  rintro ⟨kept, tables⟩
  simp only [Function.comp_apply, id_eq]
  have hh : unary tables.length ++ FrameWordScans.recordStream
      ((tables.map (relabelTable kept)).map FrameEncodingSpec.writeTable) =
    FrameWordScansSpec.writeCounted ((tables.map (relabelTable kept)).map FrameEncodingSpec.writeTable) := by
    simp [FrameWordScansSpec.writeCounted, FrameWordScans.recordStream]
  rw [hh, CountedRecords.flatten_writeCounted]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, writeList, List.flatMap_def]

end TopicsUA.CSP.AffineComponentWords.RelabelTable

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec WordDecision
open FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- An edge comes from a shared nonrepeated scope occurrence. The input
contains the second endpoint, original table stream, and first endpoint. -/
def scopeGraphEdge (p : Word × Word × Word) : Bool :=
  (p.2.2 != p.1) && scopeWitnessStream (TimeModelSpec.pairWords p.2.2 p.1, p.2.1)

theorem scopeGraphEdgeTime : polyTime (tripleWord id) decisionBit scopeGraphEdge := by
  have hRight : polyTime (tripleWord id) separatePair
      (Prod.snd : Word × Word × Word → Word × Word) :=
    ScopeMask.pairSecond id separatePair
  have ha : polyTime (tripleWord id) id (fun p : Word × Word × Word => p.2.2) :=
    FrameWordScans.polyTime_comp hRight RetainedPair.secondTime
  have hb : polyTime (tripleWord id) id (Prod.fst : Word × Word × Word → Word) :=
    ScopeMask.pairFirst id separatePair
  have hd : polyTime (tripleWord id) id (fun p : Word × Word × Word => p.2.1) :=
    FrameWordScans.polyTime_comp hRight (ScopeMask.pairFirst id id)
  have hEq := FrameWordScans.polyTime_comp (pairTime ha hb) equalTime
  have hPacked : polyTime (tripleWord id) id
      (fun p : Word × Word × Word => TimeModelSpec.pairWords p.2.2 p.1) :=
    FrameWordScans.polyTime_comp (pairTime ha hb) TopicsUA.CSP.pairWords_polyTime
  have hWitness := FrameWordScans.polyTime_comp (pairTime hPacked hd) scopeWitnessStreamTime
  exact binaryTime (fun a b => !a && b) hEq hWitness

def scopeGraphSemantics (data : Word) (a b : Nat) : Bool :=
  scopeGraphEdge (unary b, data, unary a)

private theorem unary_key_injective : Function.Injective TimeModelSpec.unary := by
  intro a b h
  simpa [TimeModelSpec.unary] using congrArg List.length h

theorem scopeGraphReachTime :
    polyTime (DecodedGraph.initialWord unary) (DecodedGraph.stateWord unary)
      (fun p : (List Nat × Word) × Nat =>
        (p.1, reach p.1.1 (scopeGraphSemantics p.1.2) p.2)) :=
  DecodedGraph.componentTime unary (by intro i; simp [TimeModelSpec.unary])
    unary_key_injective scopeGraphEdge scopeGraphEdgeTime scopeGraphSemantics (fun _ _ _ => rfl)

theorem scopeGraphSemantics_write (R : FrameRecord) (a b : Nat) :
    scopeGraphSemantics (FrameWordScansSpec.writeCounted (R.tables.map writeTable)) a b =
      AffineComponentWordsSpec.scopeEdge R a b := by
  change ((unary a != unary b) &&
    scopeWitnessStream (TimeModelSpec.pairWords (unary a) (unary b),
      FrameWordScansSpec.writeCounted (R.tables.map writeTable))) = _
  rw [scopeWitnessStream_write]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, unary_key_injective.ne_iff]

/-- The encoded scope kernel uses the explicit variable count and exactly the
scope relation of the original record, including its isolated variables. -/
theorem scopeGraphReach_write (R : FrameRecord) (root : Nat) :
    reach (List.range R.domains.length)
      (scopeGraphSemantics (FrameWordScansSpec.writeCounted (R.tables.map writeTable))) root =
    reach (List.range R.domains.length) (AffineComponentWordsSpec.scopeEdge R) root := by
  congr 1
  funext a b
  exact scopeGraphSemantics_write R a b

private theorem frameTableFieldTime :
    polyTime FrameEncodingSpec.writeRecord (writeList writeTable) FrameRecord.tables := by
  have hStrip : polyTime (fun p : Word × Word => TimeModelSpec.optionalPair (some p))
      id Prod.snd := by
    apply RetainedPair.reencode (fun p : Word × Word => some p) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.runOptional RetainedPair.secondTime)
  have h := FrameWordScans.polyTime_comp PrefixScan.frameFieldsTime hStrip
  exact RetainedPair.reencode (id : FrameRecord → FrameRecord) (eb := (id : Word → Word))
    (f := fun R : FrameRecord => writeList writeTable R.tables)
    (g := FrameRecord.tables) (fun _ => rfl) (fun _ => rfl) h

private theorem frameVariableCountTime :
    polyTime FrameEncodingSpec.writeRecord unary (fun R : FrameRecord => R.domains.length) := by
  apply RetainedPair.reencode FrameEncodingSpec.writeRecord (fun _ => rfl) ?_
    DomainHeader.unaryPrefixTime
  intro R
  have hread :
      readUnary (FrameEncodingSpec.writeRecord R) =
        some (R.domains.length,
          R.domains.flatMap (writeList unary) ++ writeList writeTable R.tables) := by
    apply readUnary_exact.mpr
    rw [FrameEncodingSpec.writeRecord, writeList, List.append_assoc]
  simp [DomainHeader.unaryPrefix, hread]

/-- The original scope graph uses all variable ordinals, then scans its
unmodified table occurrence stream to compute the set seen from the root. -/
theorem scopeGraphRecordTime
    (countedOrdinals : polyTime unary (DecodedGraph.verticesWord unary) List.range) :
    polyTime (pairWord FrameEncodingSpec.writeRecord unary) (DecodedGraph.stateWord unary)
      (fun p : FrameRecord × Nat =>
        ((List.range p.1.domains.length, FrameWordScansSpec.writeCounted (p.1.tables.map writeTable)),
          reach (List.range p.1.domains.length) (AffineComponentWordsSpec.scopeEdge p.1) p.2)) := by
  let enc := pairWord FrameEncodingSpec.writeRecord unary
  have hFrame : polyTime enc FrameEncodingSpec.writeRecord
      (Prod.fst : FrameRecord × Nat → FrameRecord) :=
    ScopeMask.pairFirst FrameEncodingSpec.writeRecord unary
  have hRoot : polyTime enc unary (Prod.snd : FrameRecord × Nat → Nat) :=
    ScopeMask.pairSecond FrameEncodingSpec.writeRecord unary
  have hVertices := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hFrame frameVariableCountTime) countedOrdinals
  have hTables := FrameWordScans.polyTime_comp
    (FrameWordScans.polyTime_comp hFrame frameTableFieldTime) countedTableRecordsTime
  have hGraph := pairTime hVertices hTables
  have hInit : polyTime enc (DecodedGraph.initialWord unary)
      (fun p : FrameRecord × Nat =>
        ((List.range p.1.domains.length, FrameWordScansSpec.writeCounted (p.1.tables.map writeTable)),
          p.2)) :=
    RetainedPair.reencode (id : FrameRecord × Nat → _) (fun _ => rfl) (fun _ => rfl)
      (pairTime hGraph hRoot)
  have h := FrameWordScans.polyTime_comp hInit scopeGraphReachTime
  refine RetainedPair.reencode (id : FrameRecord × Nat → _) (fun _ => rfl) ?_ h
  intro p
  simp only [Function.comp_apply, id_eq, scopeGraphReach_write]

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec WordDecision
open FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

namespace ScopeSelection

private theorem idTime : polyTime (id : Word → Word) id id :=
  FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime

private def seenContains (p : Word × Word) : Bool :=
  OrderedWordScan.anyRaw (fun q => q.1 == q.2) p

private theorem seenContainsTime : polyTime separatePair decisionBit seenContains :=
  OrderedWordScan.anyRawTime _ WordDecision.equalTime

private theorem seenContains_word (key : Nat) (seen : List Nat) :
    seenContains (unary key, DecodedGraph.verticesWord unary seen) = seen.contains key := by
  change OrderedWordScan.anyRaw (fun q => q.1 == q.2)
    (unary key, OrderedWordScan.listWord (seen.map unary)) = _
  rw [OrderedWordScan.anyRaw_agrees, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_iff_mem, Function.comp_apply, beq_iff_eq]
  constructor
  · rintro ⟨x, hx, he⟩
    have eq : key = x := by simpa [TimeModelSpec.unary] using congrArg List.length he
    exact eq.symm ▸ hx
  · exact fun h => ⟨key, h, rfl⟩

private theorem notTime : polyTime decisionBit decisionBit (!·) := by
  let eval (w : Word) := decisionBit (w ≠ [true])
  have h : polyTime id id eval := by
    apply ControlSummary.boundedLookup 1 _ [true] ?_ (fun _ => Or.inl (List.cons_ne_nil _ _))
    intro bits hb
    have hne : bits ≠ [true] := fun h => by rw [h] at hb; simp at hb
    simp [hne]
  apply RetainedPair.reencode decisionBit (fun _ => rfl) ?_ h
  intro b
  cases b <;> rfl

private theorem optionalDecisionTime {α : Type} {enc : α → Word}
    {test : α → Bool} (hTest : polyTime enc decisionBit test) :
    polyTime (fun p : Option α => frameReply (p.map enc))
      decisionBit (fun p => p.any test) := by
  let eval (w : Word) := decisionBit (w = [true])
  have hEval : polyTime id id eval := by
    apply ControlSummary.boundedLookup 1 _ [false] ?_ (fun _ => Or.inl (List.cons_ne_nil _ _))
    intro bits hb
    have hne : bits ≠ [true] := fun h => by rw [h] at hb; simp at hb
    simp [hne]
  have h := FrameWordScans.polyTime_comp (RetainedPair.runOptional hTest) hEval
  apply RetainedPair.reencode (id : Option α → _) (fun p => by cases p <;> rfl) ?_ h
  intro p
  cases p with
  | none => rfl
  | some a => cases hta : test a <;> simp [eval, hta, TimeModelSpec.decisionBit]

private def decodedScope (word : Word) : Option (List Nat) :=
  (readCounted readUnary word).map Prod.fst

private theorem decodedScopeTime : polyTime id (fun p => frameReply (p.map (writeList unary)))
    decodedScope := by
  have h := RetainedPair.mapOptionalTime (ScopeMask.pairFirst (id : Word → Word) id)
  have hdrop : polyTime TimeModelSpec.optionalPair (fun p => frameReply p)
      (Option.map (Prod.fst : Word × Word → Word)) :=
    RetainedPair.reencode (id : Option (Word × Word) → _) (fun p => by cases p <;> rfl)
      (fun p => by cases p <;> rfl) h
  have hfull := FrameWordScans.polyTime_comp TablePrefix.splitScopeTime hdrop
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ hfull
  intro word
  simp only [decodedScope, TablePrefix.splitScope, Function.comp_apply, id_eq]
  cases hread : readCounted readUnary word with
  | none => rfl
  | some p => cases p; rfl

private def tableDecode (p : Word × Word) : Option (Word × List Nat) :=
  (decodedScope p.2).map (fun s => (p.1, s))

private theorem tableDecodeTime :
    polyTime separatePair
      (fun p => frameReply (p.map (pairWord id (writeList unary)))) tableDecode := by
  let staged (p : Word × Word) := (p.1, decodedScope p.2)
  have hStage : polyTime separatePair (fun p : Word × Option (List Nat) =>
      separatePair (p.1, frameReply (p.2.map (writeList unary)))) staged := by
    have h := RetainedPair.mapRightEncoded false id some (fun _ => rfl) decodedScopeTime
    exact RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl) h
  have hTag := RetainedPair.promoteEncodedTime (writeList unary)
  have h := FrameWordScans.polyTime_comp hStage hTag
  apply RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) ?_ h
  intro p
  simp only [tableDecode, staged, Function.comp_apply, id_eq]
  cases decodedScope p.2 <;> rfl

private theorem nonemptyScopeTime :
    polyTime (writeList unary) decisionBit (fun xs : List Nat => !xs.isEmpty) := by
  let eval (w : Word) := decisionBit (w ≠ [false])
  have evalTime : polyTime id id eval := by
    apply ControlSummary.boundedLookup 1 _ [true] ?_ (fun _ => Or.inl (List.cons_ne_nil _ _))
    intro bits hb
    have hne : bits ≠ [false] := fun h => by rw [h] at hb; simp at hb
    simp [hne]
  have h := FrameWordScans.polyTime_comp DomainHeader.unaryPrefixTime evalTime
  refine RetainedPair.reencode (writeList unary) (fun _ => rfl) ?_ h
  intro xs
  have hr : readUnary (writeList unary xs) = some (xs.length, xs.flatMap unary) :=
    readUnary_exact.mpr rfl
  cases xs <;> simp [DomainHeader.unaryPrefix, hr, eval, TimeModelSpec.unary,
    TimeModelSpec.decisionBit]

private def missing (p : Word × Word) : Bool := !seenContains (p.2, p.1)

private theorem missingTime : polyTime separatePair decisionBit missing := by
  have hCall : polyTime separatePair decisionBit ((fun b : Bool => !b) ∘ seenContains) :=
    FrameWordScans.polyTime_comp (f := seenContains) seenContainsTime notTime
  exact FrameWordScans.polyTime_comp (f := fun p : Word × Word => (p.2, p.1))
    (g := fun p : Word × Word => !seenContains p) RetainedPair.swapTime hCall

private def selectedScope (p : Word × List Nat) : Bool :=
  !p.2.isEmpty && !OrderedWordScan.anyRaw missing
    (p.1, FrameWordScansSpec.writeCounted (p.2.map unary))

private theorem selectedScopeTime :
    polyTime (pairWord id (writeList unary)) decisionBit selectedScope := by
  let enc := pairWord (id : Word → Word) (writeList unary)
  have hSeen : polyTime enc id (Prod.fst : Word × List Nat → Word) :=
    ScopeMask.pairFirst id (writeList unary)
  have hScope : polyTime enc (writeList unary) (Prod.snd : Word × List Nat → List Nat) :=
    ScopeMask.pairSecond id (writeList unary)
  have hTokens := FrameWordScans.polyTime_comp hScope (prefixCountedTime unary unaryRecordsTime)
  have hPair : polyTime enc separatePair
      (fun p : Word × List Nat => (p.1, FrameWordScansSpec.writeCounted (p.2.map unary))) :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := FrameWordScansSpec.writeCounted)
      hSeen hTokens
  have hMissing := FrameWordScans.polyTime_comp hPair (OrderedWordScan.anyRawTime missing missingTime)
  have hNonempty : polyTime enc decisionBit (fun p : Word × List Nat => !p.2.isEmpty) :=
    FrameWordScans.polyTime_comp (g := fun xs : List Nat => !xs.isEmpty) hScope nonemptyScopeTime
  exact binaryTime (fun a b => a && !b) hNonempty hMissing

private theorem selectedScope_word (seen scope : List Nat) :
    selectedScope (DecodedGraph.verticesWord unary seen, scope) =
      (!scope.isEmpty && scope.all seen.contains) := by
  unfold selectedScope
  congr 1
  change (!OrderedWordScan.anyRaw missing
    (DecodedGraph.verticesWord unary seen, OrderedWordScan.listWord (scope.map unary))) = _
  rw [OrderedWordScan.anyRaw_agrees, List.any_map]
  simp only [Function.comp_def, missing, seenContains_word]
  induction scope with
  | nil => rfl
  | cons a rest ih =>
    cases h : seen.contains a <;>
      simp only [List.any_cons, List.all_cons, h, Bool.not_true, Bool.not_false,
        Bool.true_or, Bool.false_or, Bool.false_and, Bool.true_and, ih]

/-- Read the original occurrence scope and check that each of its vertices
is visited. A scope must be nonempty, even when no variables are visited. -/
def selectedTable (p : Word × Word) : Bool :=
  (tableDecode p).any selectedScope

theorem selectedTableTime : polyTime separatePair decisionBit selectedTable :=
  FrameWordScans.polyTime_comp tableDecodeTime (optionalDecisionTime selectedScopeTime)

theorem selectedTable_write (seen : List Nat) (T : TableRecord) :
    selectedTable (DecodedGraph.verticesWord unary seen, writeTable T) =
      (!T.scope.isEmpty && T.scope.all seen.contains) := by
  have h : readCounted readUnary (writeTable T) =
      some (T.scope, writeList (writeList unary) T.rows) := (readValues_exact _ _ _).mpr rfl
  simp only [selectedTable, tableDecode, decodedScope, h, Option.map_some,
    Option.any_some, selectedScope_word]

private theorem writeTable_ne_nil (T : TableRecord) : writeTable T ≠ [] := by
  simp [writeTable, writeList, TimeModelSpec.unary]

private theorem unary_ne_nil (n : Nat) : unary n ≠ [] := by
  simp [TimeModelSpec.unary]

def encodeTables (ts : List TableRecord) : Word :=
  FrameWordScansSpec.writeCounted (ts.map writeTable)

def selectedFrom (p : List Nat × List TableRecord) : List TableRecord :=
  p.2.filter fun T => !T.scope.isEmpty && T.scope.all p.1.contains

theorem selectedFromTime :
    polyTime (pairWord (DecodedGraph.verticesWord unary) encodeTables)
      (fun ts => true :: encodeTables ts) selectedFrom := by
  have h := OrderedWordScan.filterTime selectedTable selectedTableTime
  refine RetainedPair.reencode
    (fun p : List Nat × List TableRecord => (DecodedGraph.verticesWord unary p.1, p.2.map writeTable))
    (fun _ => rfl) ?_ h
  intro p
  have hmap : (p.2.map writeTable).filter (fun x =>
      selectedTable (DecodedGraph.verticesWord unary p.1, x) && !x.isEmpty) =
        (selectedFrom p).map writeTable := by
    rw [List.filter_map]
    unfold selectedFrom
    congr 1
    apply congrArg (fun pred => p.2.filter pred)
    funext T
    simp [selectedTable_write, writeTable_ne_nil]
  simp only [OrderedWordScan.listWord, encodeTables, hmap]

def usedIn (p : List TableRecord × List Nat) : List Nat :=
  p.2.filter fun i => p.1.any (fun T => T.scope.contains i)

theorem usedInTime :
    polyTime (pairWord encodeTables (DecodedGraph.verticesWord unary))
      (fun ids => true :: DecodedGraph.verticesWord unary ids) usedIn := by
  have hTest := FrameWordScans.polyTime_comp RetainedPair.swapTime scopeUsedStreamTime
  have h := OrderedWordScan.filterTime (fun p => scopeUsedStream (p.2, p.1)) hTest
  refine RetainedPair.reencode
    (fun p : List TableRecord × List Nat => (encodeTables p.1, p.2.map unary))
    (fun _ => rfl) ?_ h
  intro p
  have hmap : (p.2.map unary).filter (fun x =>
      scopeUsedStream (x, encodeTables p.1) && !x.isEmpty) = (usedIn p).map unary := by
    rw [List.filter_map]
    unfold usedIn
    congr 1
    apply congrArg (fun pred => p.2.filter pred)
    funext i
    simp [encodeTables, scopeUsedStream_write, unary_ne_nil]
  simp only [DecodedGraph.verticesWord, hmap]

private theorem untagTime {α : Type} (encode : α → Word) :
    polyTime (fun a => true :: encode a) encode (id : α → α) :=
  RetainedPair.reencode (fun a => some (encode a)) (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.runOptional idTime)

/-- Remove independently framed ordinal tokens after the ordered vertex
filter and preserve their original unary values and increasing order. -/
theorem flattenOrdinalsTime :
    polyTime (DecodedGraph.verticesWord unary) (writeList unary) (id : List Nat → List Nat) := by
  have hFlatten : polyTime (DecodedGraph.verticesWord unary) (fun xs => true :: writeList unary xs)
      (id : List Nat → List Nat) := by
    refine RetainedPair.reencode (DecodedGraph.verticesWord unary) (fun _ => rfl) ?_
      CountedRecords.flattenTime
    intro xs
    unfold DecodedGraph.verticesWord OrderedWordScan.listWord
    simp [CountedRecords.flatten_writeCounted, writeList, List.flatMap_def]
  exact FrameWordScans.polyTime_comp hFlatten (untagTime (writeList unary))

def selectionWord (p : List Nat × List TableRecord) : Word :=
  pairWord (writeList unary) encodeTables p

/-- Select the original occurrences, then scan every original ordinal against
those occurrences. This computes the exact retained order and table order,
including the empty selection when the root is unused. -/
theorem selectedForTime
    (countedOrdinals : polyTime unary (DecodedGraph.verticesWord unary) List.range) :
    polyTime (pairWord FrameEncodingSpec.writeRecord unary) selectionWord
      (fun p : FrameRecord × Nat =>
        (retainedOrdinals p.1 p.2, scopeTables p.1 p.2)) := by
  let enc := pairWord FrameEncodingSpec.writeRecord unary
  have hFrame : polyTime enc FrameEncodingSpec.writeRecord
      (Prod.fst : FrameRecord × Nat → FrameRecord) :=
    ScopeMask.pairFirst FrameEncodingSpec.writeRecord unary
  have hSeen : polyTime enc (DecodedGraph.verticesWord unary)
      (fun p : FrameRecord × Nat =>
        reach (List.range p.1.domains.length) (AffineComponentWordsSpec.scopeEdge p.1) p.2) :=
    FrameWordScans.polyTime_comp (scopeGraphRecordTime countedOrdinals)
      (ScopeMask.pairSecond (DecodedGraph.graphWord unary) (DecodedGraph.verticesWord unary))
  have hRepack : polyTime (writeList writeTable) encodeTables (id : List TableRecord → List TableRecord) :=
    RetainedPair.reencode (id : List TableRecord → List TableRecord)
      (eb := FrameWordScansSpec.writeCounted) (f := List.map writeTable)
      (fun _ => rfl) (fun _ => rfl) countedTableRecordsTime
  have hRawTables : polyTime enc (writeList writeTable) (fun p : FrameRecord × Nat => p.1.tables) :=
    FrameWordScans.polyTime_comp hFrame frameTableFieldTime
  have hTables : polyTime enc encodeTables (fun p : FrameRecord × Nat => p.1.tables) :=
    FrameWordScans.polyTime_comp (g := id) hRawTables hRepack
  have hSelect : polyTime enc encodeTables (fun p : FrameRecord × Nat => scopeTables p.1 p.2) := by
    exact FrameWordScans.polyTime_comp (pairTime hSeen hTables)
      (FrameWordScans.polyTime_comp selectedFromTime (untagTime encodeTables))
  have hVertices : polyTime enc (DecodedGraph.verticesWord unary)
      (fun p : FrameRecord × Nat => List.range p.1.domains.length) :=
    FrameWordScans.polyTime_comp hFrame
      (FrameWordScans.polyTime_comp frameVariableCountTime countedOrdinals)
  have hUsed : polyTime enc (writeList unary) (fun p : FrameRecord × Nat => retainedOrdinals p.1 p.2) := by
    exact FrameWordScans.polyTime_comp (pairTime hSelect hVertices)
      (FrameWordScans.polyTime_comp usedInTime (FrameWordScans.polyTime_comp
        (untagTime (DecodedGraph.verticesWord unary)) flattenOrdinalsTime))
  exact pairTime hUsed hSelect

end ScopeSelection

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

namespace CapsInput

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec
open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (writeCounted emit)
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
open private stream_roundTrip from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private splitPrefix_exact readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Read the complete ordered mask and reject any leftover input. -/
def readWholeMask (input : Word) : Option (List (List Bool)) := do
  let (mask, []) ← readMask input | none
  pure mask

private theorem mask_written (mask : List (List Bool)) :
    readWholeMask (writeMask mask) = some mask := by
  unfold readWholeMask
  rw [(readMask_exact mask (writeMask mask) []).mpr (List.append_nil _).symm]
  rfl

private theorem readWholeMask_exact {input : Word} {mask : List (List Bool)} :
    readWholeMask input = some mask ↔ input = writeMask mask := by
  constructor
  · intro h
    unfold readWholeMask at h
    obtain ⟨⟨pieces, rest⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
    cases rest with
    | nil =>
      change some pieces = some mask at h
      obtain rfl := Option.some.inj h
      simpa only [List.append_nil] using (readMask_exact pieces input []).mp hp
    | cons bit tail => contradiction
  · rintro rfl
    exact mask_written _

private theorem writeMask_counted (mask : List (List Bool)) :
    writeMask mask = writeCounted mask := by
  simp only [writeMask, writeList, writeCounted, unary, TimeModelSpec.pairWords, List.append_nil]

/-- Drop the unary number of mask rows. The emit scan will reconstruct it
from the actual length-framed Boolean rows in the remaining word. -/
private def maskBody (input : Word) : Word :=
  ((splitIdentifier input).map Prod.snd).getD []

private theorem maskBodyTime : polyTime id id maskBody := by
  have h : polyTime optionalPair id (fun q : Option (Word × Word) => (q.map Prod.snd).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
    intro q
    cases q <;> rfl
  exact polyTime_comp (g := fun q => (q.map Prod.snd).getD []) splitIdentifierTime h

private theorem maskBody_written (mask : List (List Bool)) :
    maskBody (writeMask mask) = recordStream mask := by
  rw [writeMask_counted]
  unfold maskBody splitIdentifier writeCounted
  rw [show readUnary (unary mask.length ++ mask.flatMap (fun w => pairWords w [])) =
    some (mask.length, recordStream mask) from readUnary_exact.mpr rfl]
  rfl

private def maskCheck (input : Word) : Bool :=
  emit (maskBody input) == true :: input

private theorem maskCheckTime : polyTime id decisionBit maskCheck :=
  polyTime_comp (RetainedPair.fanout
    (polyTime_comp maskBodyTime (RetainedPair.forget FrameWordScans.emitTime))
    (prependTime [true])) WordDecision.equalTime

private theorem maskCheck_exact (input : Word) :
    maskCheck input = (readWholeMask input).isSome := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    have he : emit (maskBody input) = true :: input := beq_iff_eq.mp h
    unfold emit at he
    cases hstream : readStream (maskBody input).length (maskBody input) with
    | none => simp [hstream, FrameWordScansSpec.reply] at he
    | some masks =>
      have hi : input = writeMask masks := by
        simp [hstream, FrameWordScansSpec.reply] at he
        rw [writeMask_counted]
        exact he.symm
      rw [hi, mask_written]
      rfl
  · intro h
    cases hr : readWholeMask input with
    | none => simp [hr] at h
    | some masks =>
      obtain rfl := readWholeMask_exact.mp hr
      have hstream : readStream (maskBody (writeMask masks)).length (maskBody (writeMask masks)) =
          some masks := by
        rw [maskBody_written]
        exact stream_roundTrip masks _ (recordStream_length_ge masks)
      unfold maskCheck emit
      rw [hstream]
      simp [writeMask_counted, FrameWordScansSpec.reply]

private def acceptTag (w : Word) : Word :=
  if w = [true] then [true] else []

private theorem acceptTagTime : polyTime id id acceptTag := by
  refine ControlSummary.boundedLookup 1 _ [] ?_ (fun _ => Or.inr rfl)
  intro w hw
  have hne : w ≠ [true] := by rintro rfl; simp at hw
  simp [acceptTag, hne]

def maskEnvelope (p : Option (List (List Bool))) : Word :=
  frameReply (p.map writeMask)

/-- Parse the mask grammar on all input words using its canonical
length-framed Boolean encoding. -/
theorem maskEnvelopeTime : polyTime id maskEnvelope readWholeMask := by
  have h := polyTime_comp (RetainedPair.fanout (prependTime [true])
    (polyTime_comp maskCheckTime (RetainedPair.reencode decisionBit
      (fun _ => rfl) (fun _ => rfl) acceptTagTime))) RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  simp only [Function.comp_apply, id_eq, maskCheck_exact]
  unfold maskEnvelope RetainedPair.selectPayload acceptTag
  cases hr : readWholeMask input with
  | none => simp [frameReply, TimeModelSpec.decisionBit]
  | some masks =>
    have hw := readWholeMask_exact.mp hr
    simp [hw, frameReply, TimeModelSpec.decisionBit]

def readQuery (input : Word) : Option (Root × List (List Bool)) := do
  let (root, tail) ← readRoot input
  let mask ← readWholeMask tail
  pure (root, mask)

def queryEnvelope (out : Option (Root × List (List Bool))) : Word :=
  optionalPair (out.map fun p => (writeRoot p.1, writeMask p.2))

/-- Parse the two unary root fields followed by the complete ordered mask.
The returned word separates the root token from the mask. -/
theorem queryEnvelopeTime : polyTime id queryEnvelope readQuery := by
  let encode (p : Word × Option (List (List Bool))) :=
    separatePair (p.1, maskEnvelope p.2)
  have hmask : polyTime separatePair encode
      (fun p : Word × Word => (p.1, readWholeMask p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id some (fun _ => rfl) maskEnvelopeTime)
  have hp : polyTime encode optionalPair
      (fun p : Word × Option (List (List Bool)) => p.2.map fun mask => (p.1, writeMask mask)) :=
    RetainedPair.promoteEncodedTime writeMask
  have hop := RetainedPair.runOptional (polyTime_comp hmask hp)
  let first (p : Option (Word × Word)) := (p.map fun (root, tail) =>
    optionalPair ((readWholeMask tail).map fun mask => (root, writeMask mask))).getD []
  have hstep : polyTime optionalPair id first :=
    RetainedPair.reencode (id : Option (Word × Word) → _) (fun p => by cases p <;> rfl)
      (fun _ => rfl) hop
  have h := polyTime_comp RootScan.splitRootTime hstep
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases hr : readRoot input with
  | none => simp [queryEnvelope, readQuery, RootScan.splitRoot, first, hr, TimeModelSpec.optionalPair]
  | some q =>
    obtain ⟨root, tail⟩ := q
    cases hm : readWholeMask tail <;>
      simp [queryEnvelope, readQuery, RootScan.splitRoot, first, hr, hm, TimeModelSpec.optionalPair]

def queryWord (p : Root × List (List Bool)) : Word :=
  separatePair (writeRoot p.1, writeMask p.2)

private def queryPair (p : Word × Word) : Option (Word × Word) :=
  (readQuery p.2).map fun q => (p.1, queryWord q)

private theorem queryPairTime : polyTime separatePair optionalPair queryPair := by
  let encode (p : Word × Option (Root × List (List Bool))) :=
    separatePair (p.1, queryEnvelope p.2)
  have hparse : polyTime separatePair encode
      (fun p : Word × Word => (p.1, readQuery p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id some (fun _ => rfl) queryEnvelopeTime)
  have hprom : polyTime encode optionalPair
      (fun p : Word × Option (Root × List (List Bool)) => p.2.map fun q => (p.1, queryWord q)) :=
    RetainedPair.reencode (id : Word × Option (Root × List (List Bool)) → _)
      (fun p => by rcases p with ⟨w, q⟩; cases q <;> rfl) (fun _ => rfl)
      (RetainedPair.promoteEncodedTime queryWord)
  exact polyTime_comp hparse hprom

def payloadWord (p : FrameRecord × Root × List (List Bool)) : Word :=
  separatePair (FrameEncodingSpec.writeRecord p.1, queryWord p.2)

private def framePair (p : Word × Word) : Option (Word × Word) :=
  (FrameEncodingSpec.readRecord p.1).map fun R => (FrameEncodingSpec.writeRecord R, p.2)

private theorem framePairTime : polyTime separatePair optionalPair framePair := by
  let encode (p : Word × Option FrameRecord) :=
    separatePair (p.1, frameReply (p.2.map FrameEncodingSpec.writeRecord))
  have hparse : polyTime separatePair encode
      (fun p : Word × Word => (p.1, FrameEncodingSpec.readRecord p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id some (fun _ => rfl) frameEnvelopeTime)
  have hprom : polyTime encode optionalPair
      (fun p : Word × Option FrameRecord => p.2.map fun R => (p.1, FrameEncodingSpec.writeRecord R)) :=
    RetainedPair.promoteEncodedTime FrameEncodingSpec.writeRecord
  have hswap : polyTime optionalPair optionalPair
      (Option.map fun p : Word × Word => (p.2, p.1)) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime RetainedPair.swapTime)
  have h := polyTime_comp RetainedPair.swapTime
    (polyTime_comp hparse (polyTime_comp hprom hswap))
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨frame, query⟩
  simp only [framePair, Function.comp_apply, id_eq]
  cases FrameEncodingSpec.readRecord frame <;> rfl

private theorem bindPairTime {f : Word × Word → Option (Word × Word)}
    (hf : polyTime separatePair optionalPair f) :
    polyTime optionalPair optionalPair (fun p : Option (Word × Word) => p.bind f) := by
  have h := RetainedPair.runOptional hf
  apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun p => by cases p <;> rfl) ?_ h
  intro p
  cases p <;> rfl

def readCapsInput (input : Word) : Option (FrameRecord × Root × List (List Bool)) := do
  let (frame, query) ← unpairWords input
  let parsed ← readQuery query
  let R ← FrameEncodingSpec.readRecord frame
  pure (R, parsed)

def capsEnvelope (out : Option (FrameRecord × Root × List (List Bool))) : Word :=
  frameReply (out.map payloadWord)

/-- Parse the complete cap request, maintaining the original frame and
ordered mask encodings in distinct payloads. -/
theorem capsEnvelopeTime : polyTime id capsEnvelope readCapsInput := by
  have h := polyTime_comp TopicsUA.CSP.unpairWords_polyTime
    (polyTime_comp (bindPairTime queryPairTime) (bindPairTime framePairTime))
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases hp : unpairWords input with
  | none => simp [readCapsInput, capsEnvelope, hp, TimeModelSpec.optionalPair, frameReply]
  | some p =>
    obtain ⟨frame, query⟩ := p
    cases hq : readQuery query <;> cases hr : FrameEncodingSpec.readRecord frame <;>
      simp [readCapsInput, capsEnvelope, hp, hq, hr, queryPair, framePair, payloadWord,
        frameReply, TimeModelSpec.optionalPair]

/-- A checked computation on parsed frames, roots and masks implements the
complete cap word routine, with rejection on malformed input. -/
theorem capsWordTime_of_payload
    (hpayload : polyTime payloadWord id
      (fun p : FrameRecord × Root × List (List Bool) =>
        frameReply ((capRecord p.1 p.2.1 p.2.2).map writeMask))) :
    FrameEncodingSpec.RetainingTime AffineComponentWordsSpec.capsWord := by
  let result (p : FrameRecord × Root × List (List Bool)) :=
    frameReply ((capRecord p.1 p.2.1 p.2.2).map writeMask)
  let machineResult (p : Option (FrameRecord × Root × List (List Bool))) :=
    (p.map result).getD []
  have hcall : polyTime capsEnvelope id machineResult := by
    apply RetainedPair.reencode (id : Option (FrameRecord × Root × List (List Bool)) → _)
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.runOptional hpayload)
  have h := polyTime_comp capsEnvelopeTime hcall
  apply RetainedPair.retain
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases hp : unpairWords input with
  | none =>
    simp [AffineComponentWordsSpec.capsWord, readCapsInput, machineResult, frameReply, hp]
  | some p =>
    obtain ⟨frame, query⟩ := p
    cases hroot : readRoot query with
    | none =>
      simp [AffineComponentWordsSpec.capsWord, readCapsInput, readQuery, machineResult,
        frameReply, hp, hroot]
    | some rest =>
      obtain ⟨root, tail⟩ := rest
      cases hm : readMask tail with
      | none =>
        simp [AffineComponentWordsSpec.capsWord, readCapsInput, readQuery, readWholeMask,
          machineResult, frameReply, hp, hroot, hm]
      | some q =>
        obtain ⟨mask, rem⟩ := q
        cases rem with
        | nil =>
          cases hr : FrameEncodingSpec.readRecord frame with
          | none =>
            simp [AffineComponentWordsSpec.capsWord, readCapsInput, readQuery, readWholeMask,
              machineResult, frameReply, hp, hroot, hm, hr]
          | some R =>
            cases hc : capRecord R root mask <;>
              simp [AffineComponentWordsSpec.capsWord, readCapsInput, readQuery, readWholeMask,
                machineResult, result, frameReply, hp, hroot, hm, hr, hc]
        | cons b rem =>
          simp [AffineComponentWordsSpec.capsWord, readCapsInput, readQuery, readWholeMask,
            machineResult, frameReply, hp, hroot, hm]

end CapsInput

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords.DomainRoots

open TimeModelSpec FrameEncodingSpec AffineComponentWordsSpec
open FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def rootsStream (p : Word × Word) : Word :=
  OrderedWordScan.mappedRaw (fun r : Word × Word => r.1 ++ r.2)
    (p.1, PrefixScan.countedNaturals p.2)

private theorem rootsStreamTime : polyTime separatePair id rootsStream := by
  have hmap := OrderedWordScan.mappedRawTime
    (fun r : Word × Word => r.1 ++ r.2) 1 RetainedPair.concatTime
    (fun store head => by simp)
  have h := FrameWordScans.polyTime_comp (RetainedPair.mapRight false PrefixScan.countedNaturalsTime) hmap
  exact RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl) h

/-- Convert one canonical domain to its ordered root tokens, using the
already supplied unary parent ordinal for every value in the domain. -/
def counted (p : Word × Word) : Word :=
  DomainHeader.unaryPrefix p.2 ++ rootsStream p

theorem countedTime : polyTime separatePair id counted := by
  have hcount := FrameWordScans.polyTime_comp RetainedPair.secondTime DomainHeader.unaryPrefixTime
  exact FrameWordScans.polyTime_comp (RetainedPair.fanout hcount rootsStreamTime)
    RetainedPair.concatTime

theorem counted_written (i : Nat) (domain : List Nat) :
    counted (unary i, writeList unary domain) =
      DecodedGraph.verticesWord writeRoot (domain.map fun a => (i, a)) := by
  unfold counted DomainHeader.unaryPrefix rootsStream
  rw [show readUnary (writeList unary domain) =
    some (domain.length, domain.flatMap unary) from readUnary_exact.mpr rfl,
    PrefixScan.countedNaturals_written]
  change unary domain.length ++ OrderedWordScan.mappedRaw (fun r : Word × Word => r.1 ++ r.2)
    (unary i, OrderedWordScan.listWord (domain.map unary)) = _
  rw [OrderedWordScan.mappedRaw_agrees]
  simp [DecodedGraph.verticesWord, OrderedWordScan.listWord, FrameWordScansSpec.writeCounted,
    FrameWordScans.recordStream, List.map_map, Function.comp_def, writeRoot]

end TopicsUA.CSP.AffineComponentWords.DomainRoots

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec (polyTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding
open AffineComponentWordsSpec
open WordDecision OrderedWordScan

namespace LinkedWordScan

/-- Encoded comparison uses the shared original variable identifier, with
the remaining root fields left untouched. -/
def sameVariable (p : Word × Word) : Bool :=
  DomainHeader.unaryPrefix p.1 == DomainHeader.unaryPrefix p.2

private theorem sameVariableTime : polyTime separatePair decisionBit sameVariable := by
  have h := polyTime_comp (RetainedPair.mapPair
    DomainHeader.unaryPrefixTime DomainHeader.unaryPrefixTime) WordDecision.equalTime
  exact h

open private TopicsUA.CSP.readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel in
private theorem prefix_writeRoot (a : Root) :
    DomainHeader.unaryPrefix (writeRoot a) = TimeModelSpec.unary a.1 := by
  unfold DomainHeader.unaryPrefix writeRoot
  rw [TopicsUA.CSP.readUnary_encode]
  rfl

private theorem unary_injective : Function.Injective TimeModelSpec.unary := by
  intro a b hab
  have hlen := congrArg List.length hab
  simp [TimeModelSpec.unary] at hlen
  exact hlen

private theorem sameVariable_writeRoot (a b : Root) :
    sameVariable (writeRoot a, writeRoot b) = (a.1 == b.1) := by
  simp only [sameVariable, prefix_writeRoot]
  apply Bool.eq_iff_iff.mpr
  simp [unary_injective.eq_iff]

private theorem root_injective : Function.Injective writeRoot := by
  intro a b hab
  apply Prod.ext
  · exact unary_injective ((prefix_writeRoot a).symm.trans
      ((congrArg DomainHeader.unaryPrefix hab).trans (prefix_writeRoot b)))
  · have hf : a.1 = b.1 := unary_injective ((prefix_writeRoot a).symm.trans
      ((congrArg DomainHeader.unaryPrefix hab).trans (prefix_writeRoot b)))
    exact unary_injective (List.append_cancel_left (by simpa only [writeRoot, hf] using hab))

private def missing (p : Word × Word × Word) : Bool :=
  sameVariable (p.1, p.2.1) &&
    !(anyRaw (fun q => q.1 == q.2) (p.1, p.2.2))

private theorem missingTime : polyTime (tripleWord id) decisionBit missing := by
  have ha : polyTime (tripleWord id) id (Prod.fst : Word × Word × Word → Word) :=
    ScopeMask.pairFirst id separatePair
  have hb : polyTime (tripleWord id) id (fun p : Word × Word × Word => p.2.1) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) (ScopeMask.pairFirst id id)
  have hc : polyTime (tripleWord id) id (fun p : Word × Word × Word => p.2.2) :=
    polyTime_comp (ScopeMask.pairSecond id separatePair) RetainedPair.secondTime
  have hSame := polyTime_comp (pairTime ha hb) sameVariableTime
  have hSeen := polyTime_comp (pairTime ha hc) (anyRawTime _ equalTime)
  have h := binaryTime (fun a b => a && !b) hSame hSeen
  exact h

/-- The input for component reachability consists of the framed graph
and the root key. The graph explicitly stores the complete ordered root list. -/
def graph (data roots : Word) : Word := pairWords data roots

private def failingRoot (component : Word × Word → Word) (p : Word × Word) : Bool :=
  withPairOnLeft (fun q : (Word × Word) × Word × Word =>
    anyRaw (withPairOnLeft missing) (pairWords q.1.2 (component q.1), q.2.2)) (p.1, p)

private theorem failingRootTime (component : Word × Word → Word)
    (hComp : polyTime separatePair id component) :
    polyTime separatePair decisionBit (failingRoot component) := by
  let stage := tripleWord (separatePair : Word × Word → Word)
  have hP : polyTime stage separatePair (Prod.fst : (Word × Word) × Word × Word → Word × Word) :=
    ScopeMask.pairFirst separatePair separatePair
  have hRoot := polyTime_comp hP RetainedPair.secondTime
  have hSeen := polyTime_comp hP hComp
  have hPayload := polyTime_comp (pairTime hRoot hSeen) TopicsUA.CSP.pairWords_polyTime
  have hRoots : polyTime stage id (fun q : (Word × Word) × Word × Word => q.2.2) :=
    polyTime_comp (ScopeMask.pairSecond separatePair separatePair) RetainedPair.secondTime
  have hAny := polyTime_comp (pairTime hPayload hRoots)
    (anyRawTime _ (withPairOnLeftTime id missing missingTime))
  have hid : polyTime separatePair separatePair (id : Word × Word → Word × Word) :=
    pairTime (ScopeMask.pairFirst id id) RetainedPair.secondTime
  have hPrep := pairTime (ScopeMask.pairFirst (id : Word → Word) id) hid
  have h := polyTime_comp hPrep (withPairOnLeftTime separatePair _ hAny)
  exact h

/-- The inner and outer sweeps preserve the complete original vertex list.
Every root receives a separate invocation of the supplied component routine. -/
def decideLinked (component : Word × Word → Word) (p : Word × Word) : Bool :=
  !(anyRaw (failingRoot component) (graph p.1 p.2, p.2))

theorem time (component : Word × Word → Word)
    (hComp : polyTime separatePair id component) :
    polyTime separatePair decisionBit (decideLinked component) := by
  have hPrep := pairTime TopicsUA.CSP.pairWords_polyTime RetainedPair.secondTime
  have h := polyTime_comp hPrep (anyRawTime (failingRoot component)
    (failingRootTime component hComp))
  exact binaryTime (fun a _ => !a) h h

private theorem withPairOnLeft_pack {α : Type}
    (f : α × Word × Word → Bool) (a : α) (x y : Word) :
    withPairOnLeft f (pairWords x y, a) = f (a, x, y) := by
  simp only [withPairOnLeft, (TopicsUA.CSP.unpairWords_exact _ _ _).mpr rfl, Option.elim_some]

private theorem anyMember (a : Root) (xs : List Root) :
    anyRaw (fun q => q.1 == q.2) (writeRoot a, listWord (xs.map writeRoot)) = xs.contains a := by
  rw [anyRaw_agrees, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true, root_injective.eq_iff]

/-- Match the exact linked test when a checked root routine computes its
ordered reached list using the original frame graph. -/
theorem agrees (component : Word × Word → Word) (data : Word)
    (R : FrameEncodingSpec.FrameRecord)
    (hComp : ∀ a ∈ valueVertices R,
      component (graph data (listWord ((valueVertices R).map writeRoot)), writeRoot a) =
        listWord ((reach (valueVertices R) (valueEdge R) a).map writeRoot)) :
    decideLinked component (data, listWord ((valueVertices R).map writeRoot)) =
      linkedRecord R := by
  unfold decideLinked graph linkedRecord
  rw [anyRaw_agrees, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.any_eq_false, List.all_eq_true, Function.comp_apply]
  apply forall₂_congr
  intro a ha
  unfold failingRoot
  rw [withPairOnLeft_pack]
  change (¬ anyRaw (withPairOnLeft missing)
      (pairWords (writeRoot a) (component (graph data (listWord ((valueVertices R).map writeRoot)),
        writeRoot a)), listWord ((valueVertices R).map writeRoot)) = true) ↔ _
  rw [hComp a ha, anyRaw_agrees, List.any_map]
  simp only [Bool.not_eq_true, List.any_eq_false]
  apply forall₂_congr
  intro b hb
  rw [Function.comp_apply, withPairOnLeft_pack]
  simp only [missing, sameVariable_writeRoot, anyMember]
  by_cases hae : a.1 = b.1
  · rw [hae]
    cases (reach (valueVertices R) (valueEdge R) a).contains b <;> simp
  · have hne := Ne.symm hae
    simp [hae, hne]

/-- Prepare the graph store and original ordered roots without altering the
frame record. Failed frame parses remain rejected. -/
def prepare (encodeData : FrameEncodingSpec.FrameRecord → Word) (input : Word) :
    Option (Word × Word) :=
  (FrameEncodingSpec.readRecord input).map fun R =>
    (encodeData R, listWord ((valueVertices R).map writeRoot))

/-- Compose the two ordered graph sweeps with a verified frame reader
and a verified reached-list subroutine. -/
theorem wordTime_of (encodeData : FrameEncodingSpec.FrameRecord → Word)
    (component : Word × Word → Word)
    (hPrepare : polyTime (id : Word → Word) optionalPair (prepare encodeData))
    (hTime : polyTime separatePair id component)
    (hComp : ∀ (R : FrameEncodingSpec.FrameRecord) a, a ∈ valueVertices R →
      component (graph (encodeData R) (listWord ((valueVertices R).map writeRoot)),
        writeRoot a) = listWord ((reach (valueVertices R) (valueEdge R) a).map writeRoot)) :
    FrameEncodingSpec.RetainingTime AffineComponentWordsSpec.linkedWord := by
  apply RetainedPair.retain
  have hOpt : polyTime optionalPair decisionBit
      (fun p : Option (Word × Word) => p.elim false (decideLinked component)) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_ (fun _ => rfl)
      (optionalTime (time component hTime))
    intro p
    cases p <;> rfl
  have h := polyTime_comp hPrepare hOpt
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  cases hx : FrameEncodingSpec.readRecord input with
  | none => simp [prepare, AffineComponentWordsSpec.linkedWord, hx]
  | some R =>
    simp only [id_eq, AffineComponentWordsSpec.linkedWord, hx, Option.elim_some,
      Function.comp_apply, prepare, Option.map_some]
    rw [agrees component (encodeData R) R (hComp R)]

end LinkedWordScan

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

namespace ValueReach

open AffineComponentWordsSpec TimeModelSpec FrameEncodingSpec
open FrameEncoding FrameWordScans WordDecision
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def rootComplete (input : Word) : Bool :=
  (RootScan.splitRoot input).elim false fun p => p.2.isEmpty

private theorem rootCompleteTime : polyTime id decisionBit rootComplete := by
  have hconst : polyTime (id : Word → Word) id (fun _ : Word => ([] : Word)) :=
    ControlSummary.boundedLookup 0 _ _ (fun _ _ => rfl) (fun _ => Or.inr rfl)
  have h := polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime) hconst)
    WordDecision.equalTime
  have hisEmpty : polyTime (id : Word → Word) decisionBit List.isEmpty := by
    apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
    intro w
    cases w <;> rfl
  have hp := optionalTime (polyTime_comp RetainedPair.secondTime hisEmpty)
  have hp' : polyTime optionalPair decisionBit
      (fun p : Option (Word × Word) => p.elim false fun q => q.2.isEmpty) :=
    RetainedPair.reencode (id : Option (Word × Word) → _) (fun p => by cases p <;> rfl)
      (fun _ => rfl) hp
  have h := polyTime_comp RootScan.splitRootTime hp'
  exact h

private def checked (p : Word × Word) : Bool :=
  (FrameEncodingSpec.readRecord p.1).isSome && rootComplete p.2

private theorem checkedTime : polyTime separatePair decisionBit checked := by
  have hsyntax : polyTime (id : Word → Word) decisionBit
      (fun w => (FrameEncodingSpec.readRecord w).isSome) := by
    have h := RetainedPair.forget RecordSyntax.syntaxTime
    exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) h
  exact binaryTime (· && ·)
    (polyTime_comp (ScopeMask.pairFirst id id) hsyntax)
    (polyTime_comp RetainedPair.secondTime rootCompleteTime)

private def typedQuery (p : Word × Word) : Option (FrameRecord × Root) := do
  let R ← FrameEncodingSpec.readRecord p.1
  let (r, []) ← readRoot p.2 | none
  some (R, r)

private def queryWord (p : Option (FrameRecord × Root)) : Word :=
  (p.map fun value => true :: inputWord value).getD []

private theorem typedQueryTime : polyTime separatePair queryWord typedQuery := by
  have hPayload : polyTime separatePair id (fun p : Word × Word => true :: separatePair p) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) (prependTime [true])
  have hAccept := RetainedPair.reencode decisionBit (fun _ => rfl) (fun _ => rfl) acceptBitTagTime
  have h := polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      hPayload (polyTime_comp checkedTime hAccept))
    RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨frame, root⟩
  cases hframe : FrameEncodingSpec.readRecord frame with
  | none =>
    simp [typedQuery, queryWord, checked, hframe, acceptBitTag, TimeModelSpec.decisionBit,
      RetainedPair.selectPayload]
  | some R =>
    have heFrame := FrameEncoding.recordRoundTrip.2 frame R hframe
    cases hroot : readRoot root with
    | none =>
      simp [typedQuery, queryWord, checked, rootComplete, RootScan.splitRoot, hroot, hframe,
        acceptBitTag, TimeModelSpec.decisionBit, RetainedPair.selectPayload]
    | some q =>
      obtain ⟨r, tail⟩ := q
      cases tail with
      | nil =>
        have heRoot : root = writeRoot r := by simpa using readRoot_exact.mp hroot
        simpa [typedQuery, queryWord, checked, rootComplete, RootScan.splitRoot, hroot, hframe,
          acceptBitTag, TimeModelSpec.decisionBit, RetainedPair.selectPayload,
          inputWord, heFrame, Function.comp_def] using congrArg (fun w : Word => separatePair (frame, w)) heRoot.symm
      | cons b rest =>
        simp [typedQuery, queryWord, checked, rootComplete, RootScan.splitRoot, hroot, hframe,
          acceptBitTag, TimeModelSpec.decisionBit, RetainedPair.selectPayload, Function.comp_def]

/-- On a valid framed graph and root, return the reached list in counted-key
encoding. Malformed frame or root syntax yields the empty word. -/
def component (p : Word × Word) : Word :=
  let frame := (RowWitness.decodePair p.1).1
  (typedQuery (frame, p.2)).elim [] fun q =>
    DecodedGraph.verticesWord writeRoot (reach (valueVertices q.1) (valueEdge q.1) q.2)

theorem componentTime_of_edgeTime
    (wordEdge : Word × Word × Word → Bool)
    (hwordEdge : polyTime (tripleWord id) decisionBit wordEdge)
    (hcorrect : ∀ data a b, wordEdge (writeRoot b, data, writeRoot a) = edge data a b) :
    polyTime separatePair id component := by
  have hProj : polyTime separatePair id
      (fun p : Word × Word => (RowWitness.decodePair p.1).1) :=
    polyTime_comp
      (polyTime_comp (ScopeMask.pairFirst id id) RowWitness.decodePairTime)
      (ScopeMask.pairFirst id id)
  have hParse := polyTime_comp (pairTime hProj RetainedPair.secondTime) typedQueryTime
  have h := polyTime_comp hParse
    (RetainedPair.runOptional (time_of_edgeTime wordEdge hwordEdge hcorrect))
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  simp only [component, Function.comp_apply, id_eq]
  cases typedQuery ((RowWitness.decodePair p.1).1, p.2) <;> rfl

theorem component_exact (R : FrameRecord) (r : Root) (roots : Word) :
    component (pairWords (FrameEncodingSpec.writeRecord R) roots, writeRoot r) =
      DecodedGraph.verticesWord writeRoot (reach (valueVertices R) (valueEdge R) r) := by
  have hr : readRoot (writeRoot r) = some (r, []) :=
    readRoot_exact.mpr (List.append_nil _).symm
  simp [component, typedQuery, FrameEncoding.recordRoundTrip.1, hr]

end ValueReach

namespace LinkedWordScan

open AffineComponentWordsSpec TimeModelSpec FrameEncodingSpec
open FrameEncoding FrameWordScans WordDecision

private theorem prepareTime : polyTime id optionalPair (prepare FrameEncodingSpec.writeRecord) := by
  have hPayload : polyTime FrameEncodingSpec.writeRecord separatePair
      (fun R => (FrameEncodingSpec.writeRecord R, OrderedWordScan.listWord ((valueVertices R).map writeRoot))) := by
    have hId : polyTime FrameEncodingSpec.writeRecord id FrameEncodingSpec.writeRecord :=
      RetainedPair.reencode FrameEncodingSpec.writeRecord (fun _ => rfl) (fun _ => rfl)
        (polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime)
    have hRoots := RootScan.countedTime
    have h := pairTime hId hRoots
    exact RetainedPair.reencode (id : FrameRecord → FrameRecord)
      (fun _ => rfl) (fun _ => rfl) h
  have hMap : polyTime (fun p : Option FrameRecord => frameReply (p.map FrameEncodingSpec.writeRecord)) optionalPair
      (Option.map (fun R => (FrameEncodingSpec.writeRecord R, OrderedWordScan.listWord ((valueVertices R).map writeRoot)))) := by
    refine RetainedPair.reencode (id : Option FrameRecord → _)
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime hPayload)
  exact polyTime_comp frameEnvelopeTime hMap

theorem linkedWordTime_of_edgeTime
    (wordEdge : Word × Word × Word → Bool)
    (hwordEdge : polyTime (tripleWord id) decisionBit wordEdge)
    (hcorrect : ∀ data a b, wordEdge (writeRoot b, data, writeRoot a) = ValueReach.edge data a b) :
    FrameEncodingSpec.RetainingTime AffineComponentWordsSpec.linkedWord :=
  wordTime_of FrameEncodingSpec.writeRecord ValueReach.component prepareTime
    (ValueReach.componentTime_of_edgeTime wordEdge hwordEdge hcorrect) fun R a _ =>
      ValueReach.component_exact R a _

end LinkedWordScan

theorem linkedWordTime : FrameEncodingSpec.RetainingTime AffineComponentWordsSpec.linkedWord :=
  LinkedWordScan.linkedWordTime_of_edgeTime RowWitness.rawValueEdge
    RowWitness.rawValueEdgeTime RowWitness.rawValueEdge_write

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open TimeModelSpec (polyTime unary)
open FrameWordScans (polyTime_comp)
open FrameEncoding WordDecision OrderedWordScan

namespace ComponentMaskScan

private def memberReport (p : Word × Word) : Word :=
  decisionBit (anyRaw (fun q => q.1 == q.2) (p.2, p.1))

private theorem memberReportTime : polyTime separatePair id memberReport := by
  have h := polyTime_comp RetainedPair.swapTime (OrderedWordScan.anyRawTime _ equalTime)
  exact RetainedPair.reencode (eb := decisionBit) (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h

/-- The reached-list store is queried at each domain key, preserving all
Boolean positions including nonmembers. The output is one mask field
with a unary count followed by the mask bits. -/
def field (p : Word × Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (QueryDispatch.strip
    (CountedRecords.dropEmpty (mappedRaw memberReport p))))

theorem time : polyTime separatePair id field := by
  have houtput := mappedRawTime memberReport 1 memberReportTime (fun store head => by
    simp [memberReport, TimeModelSpec.decisionBit])
  have h := polyTime_comp houtput <| polyTime_comp CountedRecords.dropEmptyTime <|
    polyTime_comp QueryDispatch.stripTime <| polyTime_comp CountedRecords.flattenTime
    QueryDispatch.stripTime
  exact h

/-- Every bit in the ordered mask denotes membership in the original
reached list at that key. -/
theorem agrees {X : Type} [DecidableEq X] (key : X → Word) (hinj : Function.Injective key)
    (seen roots : List X) :
    field (listWord (seen.map key), listWord (roots.map key)) =
      unary roots.length ++ roots.map (fun a => seen.contains a) := by
  have hmem (a : X) : anyRaw (fun q => q.1 == q.2) (key a, listWord (seen.map key)) =
      seen.contains a := by
    rw [anyRaw_agrees, List.any_map]
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true, hinj.eq_iff]
  have hmap : ((roots.map key).map (fun x => memberReport (listWord (seen.map key), x))) =
      roots.map (fun a => [seen.contains a]) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro a _
    exact congrArg decisionBit (hmem a)
  have hfilter : (roots.map (fun a => [seen.contains a])).filter (fun x => !x.isEmpty) =
      roots.map (fun a => [seen.contains a]) := by
    apply List.filter_eq_self.mpr
    simp
  have hFlatten (xs : List X) :
      (xs.map (fun a => [seen.contains a])).flatten = xs.map (fun a => seen.contains a) := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.flatten_cons, List.singleton_append, ih]
  unfold field
  rw [mappedRaw_agrees, hmap, CountedRecords.dropEmpty_recordStream, hfilter]
  simp only [QueryDispatch.strip, RetainedPair.nextArgument, ite_true, Option.getD_some]
  rw [CountedRecords.flatten_writeCounted, List.length_map, hFlatten]
  rfl

end ComponentMaskScan

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

namespace ComponentMaskScan

open TimeModelSpec (polyTime)
open FrameWordScansSpec Turing Polynomial
open Function (update)

set_option backward.isDefEq.respectTransparency false

private inductive MaskPort
  | left | right | buffer | reversed | output
  deriving DecidableEq, Fintype

private inductive MaskLabel
  | decode | bit | pushFalse | pushTrue | place
  | left | right (a : Bool) | write (bit : Bool) | clearLeft | clearRight | finish | halt
  deriving DecidableEq, Fintype

private def maskCode : MaskLabel → Instruction MaskPort MaskLabel
  | .decode => .pop .right (unaryNext .bit .place .halt)
  | .bit => .pop .right (unaryNext .pushTrue .pushFalse .halt)
  | .pushFalse => .push .buffer false .decode
  | .pushTrue => .push .buffer true .decode
  | .place => .transfer .buffer .left (by decide) .left
  | .left => .pop .left (fun a => a.elim .clearLeft .right)
  | .right a => .pop .right (fun b => b.elim .clearLeft (fun v => .write (a && v)))
  | .write b => .push .reversed b .left
  | .clearLeft => .discard .left .clearRight
  | .clearRight => .discard .right .finish
  | .finish => .transfer .reversed .output (by decide) .halt
  | .halt => .stop

private def maskStock (left right reversed output : Word) : MaskPort → Word
  | .left => left
  | .right => right
  | .reversed => reversed
  | .output => output
  | .buffer => []

@[simp] private theorem maskStock_left (a b c d w : Word) :
    update (maskStock a b c d) MaskPort.left w = maskStock w b c d := by
  funext k
  cases k <;> rfl

@[simp] private theorem maskStock_right (a b c d w : Word) :
    update (maskStock a b c d) MaskPort.right w = maskStock a w c d := by
  funext k
  cases k <;> rfl

@[simp] private theorem maskStock_reversed (a b c d w : Word) :
    update (maskStock a b c d) MaskPort.reversed w = maskStock a b w d := by
  funext k
  cases k <;> rfl

@[simp] private theorem maskStock_output (a b c d w : Word) :
    update (maskStock a b c d) MaskPort.output w = maskStock a b c w := by
  funext k
  cases k <;> rfl

private theorem finishMask (a b bits : Word) (reg : Option Bool) :
    Runs maskCode ⟨some .clearLeft, reg, maskStock a b bits []⟩
      ⟨none, none, maskStock [] [] [] bits.reverse⟩
      (a.length + b.length + bits.length + 4) := by
  have hA := discard_runs maskCode MaskLabel.clearLeft MaskLabel.clearRight MaskPort.left
    rfl (maskStock a b bits []) reg
  have hp : ExactRuns maskCode ⟨some .clearLeft, reg, maskStock a b bits []⟩
      ⟨some .clearRight, none, maskStock [] b bits []⟩ (a.length + 1) := by
    simpa only [maskStock_left, maskStock] using hA
  have hB := discard_runs maskCode MaskLabel.clearRight MaskLabel.finish MaskPort.right
    rfl (maskStock [] b bits []) none
  have hq : ExactRuns maskCode ⟨some .clearRight, none, maskStock [] b bits []⟩
      ⟨some .finish, none, maskStock [] [] bits []⟩ (b.length + 1) := by
    simpa only [maskStock_right, maskStock] using hB
  have hC := transfer_runs maskCode MaskLabel.finish MaskLabel.halt
    MaskPort.reversed MaskPort.output (by decide) rfl (maskStock [] [] bits []) none
  have hr : ExactRuns maskCode ⟨some .finish, none, maskStock [] [] bits []⟩
      ⟨some .halt, none, maskStock [] [] [] bits.reverse⟩ (bits.length + 1) := by
    simpa only [maskStock_reversed, maskStock_output, maskStock, List.append_nil] using hC
  have hs : ExactRuns maskCode ⟨some .halt, none, maskStock [] [] [] bits.reverse⟩
      ⟨none, none, maskStock [] [] [] bits.reverse⟩ 1 := ExactRuns.one rfl
  exact (((hp.append hq).append hr).append hs).bounded (by omega)

private def intersect (p : Word × Word) : Word := List.zipWith (· && ·) p.1 p.2

private theorem loopMask (a b bits : Word) (reg : Option Bool) :
    Runs maskCode ⟨some .left, reg, maskStock a b bits []⟩
      ⟨none, none, maskStock [] [] [] (bits.reverse ++ intersect (a, b))⟩
      (5 * (a.length + b.length + bits.length + 1)) := by
  induction a generalizing b bits reg with
  | nil =>
    have h : Runs maskCode ⟨some .left, reg, maskStock [] b bits []⟩
        ⟨some .clearLeft, none, maskStock [] b bits []⟩ 1 := Runs.one (by
      simp [maskCode, compile, maskStock])
    simp only [intersect, List.zipWith_nil_left, List.append_nil]
    exact (h.append (finishMask [] b bits none)).mono (by simp; omega)
  | cons x xs ih =>
    have hA : Runs maskCode ⟨some .left, reg, maskStock (x :: xs) b bits []⟩
        ⟨some (.right x), some x, maskStock xs b bits []⟩ 1 := Runs.one (by
      simp [maskCode, compile, maskStock])
    cases b with
    | nil =>
      have hB : Runs maskCode ⟨some (.right x), some x, maskStock xs [] bits []⟩
          ⟨some .clearLeft, none, maskStock xs [] bits []⟩ 1 := Runs.one (by
        simp [maskCode, compile, maskStock])
      simp only [intersect, List.zipWith_nil_right, List.append_nil]
      exact ((hA.append hB).append (finishMask xs [] bits none)).mono (by simp; omega)
    | cons y ys =>
      have hB : Runs maskCode ⟨some (.right x), some x, maskStock xs (y :: ys) bits []⟩
          ⟨some (.write (x && y)), some y, maskStock xs ys bits []⟩ 1 := Runs.one (by
        simp [maskCode, compile, maskStock])
      have hC : Runs maskCode ⟨some (.write (x && y)), some y, maskStock xs ys bits []⟩
          ⟨some .left, some y, maskStock xs ys ((x && y) :: bits) []⟩ 1 := Runs.one (by
        simp [maskCode, compile, maskStock])
      have hnext := (((hA.append hB).append hC).append (ih ys ((x && y) :: bits) (some y)))
      refine Runs.mono (n := 1 + 1 + 1 + 5 *
        (xs.length + ys.length + ((x && y) :: bits).length + 1)) ?_ (by simp; omega)
      simpa only [intersect, List.reverse_cons, List.zipWith_cons_cons,
        List.append_assoc, List.singleton_append] using hnext

/-- Bitwise intersection runs in linear time and aligns the two masks at
their original index positions, with the usual shorter-list zip length. -/
theorem intersectionTime :
    polyTime separatePair id (fun p : Word × Word => List.zipWith (· && ·) p.1 p.2) := by
  let tm := machine maskCode MaskPort.right MaskPort.output MaskLabel.decode
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 9 * X + C 9)
  rintro ⟨a, b⟩
  let input := separatePair (a, b)
  change Runs maskCode (initList tm (input.map id))
    (haltList tm ((intersect (a, b)).map id)) _
  simp only [List.map_id_fun, id_eq, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_X]
  have hi : initList tm input =
      (⟨some .decode, none, maskStock [] input [] []⟩ : Config _ _) := by
    unfold initList
    congr 1
    funext k
    change MaskPort at k
    cases k <;> rfl
  have ho : haltList tm (intersect (a, b)) =
      (⟨none, none, maskStock [] [] [] (intersect (a, b))⟩ : Config _ _) := by
    unfold haltList
    congr 1
    funext k
    change MaskPort at k
    cases k <;> rfl
  have h := FrameWordScans.separatePairDecodeTime maskCode MaskPort.right MaskPort.left MaskPort.buffer
    (by decide) (by decide) (by decide) MaskLabel.decode MaskLabel.bit MaskLabel.pushFalse
    MaskLabel.pushTrue MaskLabel.place MaskLabel.left MaskLabel.halt
    rfl rfl rfl rfl rfl (maskStock [] [] [] []) none input rfl
  have hsep : readSeparatePair input = some (a, b) :=
    (FrameWordScans.separatePairCodec _ _ _).2 rfl
  rw [hsep] at h
  have hp : Runs maskCode ⟨some .decode, none, maskStock [] input [] []⟩
      ⟨some .left, none, maskStock a b [] []⟩ (4 * (input.length + 1)) := by
    simpa only [maskStock_right, maskStock_left, maskStock, List.append_nil] using h
  have h1 := loopMask a b [] none
  rw [hi, ho]
  simp only [List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at h1
  have hlen : input.length = 2 * a.length + 1 + b.length := separatePair_length _ _
  apply (hp.append h1).mono
  change 4 * (input.length + 1) + 5 * (a.length + b.length + 1) ≤ 9 * input.length + 9
  omega

end ComponentMaskScan

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

namespace MaskShape

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec
open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (writeCounted)
open private stream_roundTrip from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Reframe the original domain records so they can be scanned once per
domain in the order supplied by the canonical frame. -/
def frameDomains (input : Word) : Word :=
  DomainHeader.unaryPrefix input ++ ((PrefixScan.unaryLists input).map Prod.fst).getD []

theorem frameDomainsTime : polyTime id id frameDomains := by
  have hFirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    ScopeMask.pairFirst id id
  have hget : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.fst).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional hFirst)
    intro p
    cases p <;> rfl
  exact polyTime_comp
    (RetainedPair.fanout DomainHeader.unaryPrefixTime (polyTime_comp PrefixScan.unaryListsTime hget))
    RetainedPair.concatTime

theorem frameDomains_write (R : FrameRecord) :
    frameDomains (FrameEncodingSpec.writeRecord R) =
      writeCounted (R.domains.map (writeList unary)) := by
  have hi : readUnary (FrameEncodingSpec.writeRecord R) =
      some (R.domains.length, R.domains.flatMap (writeList unary) ++ writeList writeTable R.tables) :=
    readUnary_exact.mpr (by simp [FrameEncodingSpec.writeRecord, writeList, List.append_assoc])
  have hx : PrefixScan.unaryLists (FrameEncodingSpec.writeRecord R) =
      some (recordStream (R.domains.map (writeList unary)), writeList writeTable R.tables) :=
    PrefixScan.unaryLists_written R.domains (writeList writeTable R.tables)
  simp [frameDomains, DomainHeader.unaryPrefix, hi, hx, writeCounted, recordStream]

private theorem scopePrefixBound (input : Word) :
    (DomainHeader.unaryPrefix input).length ≤ input.length := by
  unfold DomainHeader.unaryPrefix
  cases hr : readUnary input with
  | none => simp
  | some q =>
    obtain ⟨n, rest⟩ := q
    have hi := readUnary_exact.mp hr
    simp [hi]

/-- Extract the length header from each of the ordered domain lists. -/
theorem domainShapeTime :
    polyTime FrameEncodingSpec.writeRecord id
      (fun R => recordStream ((R.domains.map List.length).map unary)) := by
  let report (p : Word × Word) := DomainHeader.unaryPrefix p.2
  have hreport : polyTime separatePair id report :=
    polyTime_comp RetainedPair.secondTime DomainHeader.unaryPrefixTime
  have hscale : ∀ store head, (report (store, head)).length ≤ 1 * (store.length + head.length + 1) := by
    intro store head
    simpa [report] using (scopePrefixBound head).trans
      (show head.length ≤ store.length + head.length + 1 by omega)
  have hstart : polyTime FrameEncodingSpec.writeRecord OrderedWordScan.inputWord
      (fun R => ([], R.domains.map (writeList unary))) := by
    have h := polyTime_comp frameDomainsTime (prependTime [false])
    refine RetainedPair.reencode FrameEncodingSpec.writeRecord (fun _ => rfl) ?_ h
    intro R
    simp [Function.comp_apply, id_eq, frameDomains_write, OrderedWordScan.inputWord,
      OrderedWordScan.listWord]
  have h := polyTime_comp hstart (OrderedWordScan.mappedTime report 1 hreport hscale)
  apply RetainedPair.reencode (id : FrameRecord → FrameRecord) (fun _ => rfl) ?_ h
  intro R
  simp only [Function.comp_apply, id_eq, List.map_map]
  apply congrArg recordStream
  apply List.map_congr_left
  intro xs _
  have hs : readUnary (writeList unary xs) = some (xs.length, xs.flatMap unary) :=
    readUnary_exact.mpr rfl
  simp [report, DomainHeader.unaryPrefix, hs]

private theorem lengthTime : polyTime (id : Word → Word) unary List.length := by
  have h := polyTime_comp RetainedPair.frameReportTime DomainHeader.unaryPrefixTime
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  have hi : readUnary (TimeModelSpec.pairWords input []) = some (input.length, input) :=
    readUnary_exact.mpr (by simp [TimeModelSpec.pairWords, unary])
  simp [DomainHeader.unaryPrefix, hi]

/-- Compute the length of each original mask row, preserving the mask
group order even when some groups are empty. -/
theorem suppliedShapeTime :
    polyTime writeMask id (fun mask => recordStream ((mask.map List.length).map unary)) := by
  let report (p : Word × Word) := unary p.2.length
  have hreport : polyTime separatePair id report := by
    exact RetainedPair.reencode (id : Word × Word → Word × Word) (eb := unary) (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp RetainedPair.secondTime lengthTime)
  have hscale : ∀ store head, (report (store, head)).length ≤ 1 * (store.length + head.length + 1) := by
    intro store head
    simp [report, unary]
  have hstart : polyTime writeMask OrderedWordScan.inputWord
      (fun mask : List Word => ([], mask)) := by
    refine RetainedPair.reencode writeMask (fun _ => rfl) ?_ (prependTime [false])
    intro mask
    simp [OrderedWordScan.inputWord, OrderedWordScan.listWord,
      writeMask, writeCounted, writeList, unary, TimeModelSpec.pairWords]
  have h := polyTime_comp hstart (OrderedWordScan.mappedTime report 1 hreport hscale)
  exact RetainedPair.reencode (id : List Word → List Word) (fun _ => rfl)
    (fun mask => by simp [Function.comp_def, report, List.map_map]) h

private theorem unary_injective : Function.Injective unary := by
  intro a b h
  simpa [unary] using congrArg List.length h

private theorem stream_injective : Function.Injective recordStream := by
  intro a b eq
  have ha := stream_roundTrip a (recordStream a).length (recordStream_length_ge a)
  have hb := stream_roundTrip b (recordStream b).length (recordStream_length_ge b)
  rw [eq, hb] at ha
  exact (Option.some.inj ha).symm

private theorem eqShapes (d m : List Nat) :
    (recordStream (d.map unary) == recordStream (m.map unary)) = (d == m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact (stream_injective.comp (List.map_injective_iff.mpr unary_injective)).eq_iff

/-- Decide that the caller supplied exactly one bit per original value at
each original variable. This distinguishes all empty groups and frames. -/
theorem maskMatchesTime :
    polyTime CapsInput.payloadWord decisionBit
      (fun p : FrameRecord × Root × List (List Bool) => maskMatches p.1 p.2.2) := by
  have hFrame : polyTime CapsInput.payloadWord FrameEncodingSpec.writeRecord
      (Prod.fst : FrameRecord × Root × List (List Bool) → FrameRecord) :=
    ScopeMask.pairFirst FrameEncodingSpec.writeRecord CapsInput.queryWord
  have hMask : polyTime CapsInput.payloadWord writeMask
      (fun p : FrameRecord × Root × List (List Bool) => p.2.2) :=
    polyTime_comp (ScopeMask.pairSecond FrameEncodingSpec.writeRecord CapsInput.queryWord)
      (ScopeMask.pairSecond writeRoot writeMask)
  have h := polyTime_comp (RetainedPair.fanout (eb := id) (ec := id)
    (polyTime_comp hMask suppliedShapeTime) (polyTime_comp hFrame domainShapeTime))
    WordDecision.equalTime
  apply RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _) (fun _ => rfl) ?_ h
  intro p
  change decisionBit (p.2.2.map List.length == p.1.domains.map List.length) =
    decisionBit (recordStream ((p.2.2.map List.length).map unary) ==
      recordStream ((p.1.domains.map List.length).map unary))
  rw [eqShapes]

end MaskShape

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords.CapsGroup

open TimeModelSpec FrameEncodingSpec AffineComponentWordsSpec WordDecision
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def lookup (p : Word × Word) : Word :=
  QueryDispatch.strip (IndexedDomains.lookup p)

private theorem lookupTime : polyTime separatePair id lookup :=
  polyTime_comp IndexedDomains.lookupTime QueryDispatch.stripTime

private theorem lookup_written (i : Nat) (xs : List Word) :
    lookup (unary i, FrameWordScansSpec.writeCounted xs) = xs[i]?.getD [] := by
  unfold lookup
  rw [IndexedDomains.lookup_exact]
  cases xs[i]? <;> rfl

private def project (p : Word × Word) : Word × Word × Word :=
  let first := RowWitness.decodePair p.1
  (first.1, RowWitness.decodePair first.2)

private theorem projectTime : polyTime separatePair (tripleWord id) project := by
  have hd : polyTime separatePair separatePair (fun p : Word × Word => RowWitness.decodePair p.1) :=
    polyTime_comp (ScopeMask.pairFirst id id) RowWitness.decodePairTime
  have hnext : polyTime separatePair (tripleWord id)
      (fun p : Word × Word => (p.1, RowWitness.decodePair p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
      (f := fun p : Word × Word => (p.1, separatePair (RowWitness.decodePair p.2)))
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id some (fun _ => rfl) RowWitness.decodePairTime)
  exact polyTime_comp hd hnext

private def group (p : Word × Word) : Word :=
  let (seen, domains, masks) := project p
  let keys := DomainRoots.counted (p.2, lookup (p.2, domains))
  let allowed := (RowWitness.rootFields (ComponentMaskScan.field (seen, keys))).2
  ComponentMaskScan.intersect (lookup (p.2, masks), allowed)

private theorem groupTime : polyTime separatePair id group := by
  have hseen := polyTime_comp projectTime (DecodedGraph.tripleFirst id)
  have hdomains := polyTime_comp projectTime (DecodedGraph.tripleSecond id)
  have hmasks := polyTime_comp projectTime (DecodedGraph.tripleThird id)
  have hkey : polyTime separatePair id (Prod.snd : Word × Word → Word) :=
    RetainedPair.secondTime
  have hdomain := polyTime_comp (pairTime hkey hdomains) lookupTime
  have hmask := polyTime_comp (pairTime hkey hmasks) lookupTime
  have hkeys := polyTime_comp (pairTime hkey hdomain) DomainRoots.countedTime
  have hraw := polyTime_comp (pairTime hseen hkeys) ComponentMaskScan.time
  have hbits := polyTime_comp (polyTime_comp hraw RowWitness.rootFieldsTime) RetainedPair.secondTime
  have h := polyTime_comp (pairTime hmask hbits) ComponentMaskScan.intersectionTime
  exact RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h

private def reached (p : FrameRecord × Root × List (List Bool)) : List Root :=
  reach (valueVertices p.1) (valueEdge p.1) p.2.1

private def store (p : FrameRecord × Root × List (List Bool)) : Word :=
  pairWords (DecodedGraph.verticesWord writeRoot (reached p))
    (pairWords (FrameWordScansSpec.writeCounted (p.1.domains.map (writeList unary)))
      (writeMask p.2.2))

private theorem storeTime : polyTime CapsInput.payloadWord id store := by
  have hf : polyTime CapsInput.payloadWord FrameEncodingSpec.writeRecord
      (Prod.fst : FrameRecord × Root × List (List Bool) → FrameRecord) :=
    ScopeMask.pairFirst FrameEncodingSpec.writeRecord (pairWord writeRoot writeMask)
  have hrest : polyTime CapsInput.payloadWord (pairWord writeRoot writeMask)
      (Prod.snd : FrameRecord × Root × List (List Bool) → Root × List (List Bool)) :=
    ScopeMask.pairSecond FrameEncodingSpec.writeRecord (pairWord writeRoot writeMask)
  have hroot := polyTime_comp hrest (ScopeMask.pairFirst writeRoot writeMask)
  have hm : polyTime CapsInput.payloadWord id
      (fun p : FrameRecord × Root × List (List Bool) => writeMask p.2.2) :=
    RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _)
      (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp hrest (ScopeMask.pairSecond writeRoot writeMask))
  have hr : polyTime CapsInput.payloadWord ValueReach.inputWord
      (fun p : FrameRecord × Root × List (List Bool) => (p.1, p.2.1)) :=
    pairTime hf hroot
  have hseen : polyTime CapsInput.payloadWord id
      (fun p => DecodedGraph.verticesWord writeRoot (reached p)) :=
    RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _)
      (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp hr (ValueReach.time_of_edgeTime RowWitness.rawValueEdge
        RowWitness.rawValueEdgeTime RowWitness.rawValueEdge_write))
  have hd : polyTime FrameEncodingSpec.writeRecord id
      (fun R => FrameWordScansSpec.writeCounted (R.domains.map (writeList unary))) :=
    RetainedPair.reencode FrameEncodingSpec.writeRecord (eb := (id : Word → Word))
      (f := MaskShape.frameDomains) (fun _ => rfl)
      (fun R => (MaskShape.frameDomains_write R).symm) MaskShape.frameDomainsTime
  have hd' := polyTime_comp hf hd
  have htail := polyTime_comp (pairTime hd' hm) TopicsUA.CSP.pairWords_polyTime
  have h := polyTime_comp (pairTime hseen htail) TopicsUA.CSP.pairWords_polyTime
  exact RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _)
    (fun _ => rfl) (fun _ => rfl) h

/-- Generate each capped group at its original ordinal. Each query reads
the original domain payload and the supplied mask payload at that ordinal. -/
def payload (p : FrameRecord × Root × List (List Bool)) : Word :=
  writeMask ((List.range p.1.domains.length).map fun i => group (store p, unary i))

set_option maxHeartbeats 1000000 in
theorem payloadTime : polyTime CapsInput.payloadWord id payload := by
  have hf : polyTime CapsInput.payloadWord FrameEncodingSpec.writeRecord
      (Prod.fst : FrameRecord × Root × List (List Bool) → FrameRecord) :=
    ScopeMask.pairFirst FrameEncodingSpec.writeRecord (pairWord writeRoot writeMask)
  have hn := polyTime_comp hf frameVariableCountTime
  have hv := polyTime_comp hn OrdinalScan.countedTime
  have hp : polyTime CapsInput.payloadWord OrderedWordScan.inputWord
      (fun p : FrameRecord × Root × List (List Bool) =>
        (store p, (List.range p.1.domains.length).map unary)) :=
    RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _)
      (fun _ => rfl) (fun _ => rfl) (pairTime storeTime hv)
  have hm := polyTime_comp hp (OrderedWordScan.mappedTimePolynomial group groupTime)
  have ht := polyTime_comp (RetainedPair.fanout hn hm) RetainedPair.concatTime
  apply RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _)
    (fun _ => rfl) ?_ ht
  intro p
  simp [payload, writeMask, writeList, FrameWordScans.recordStream,
    TimeModelSpec.pairWords, unary, List.flatMap_map, List.append_assoc]

private theorem group_exact (R : FrameRecord) (root : Root) (mask : List (List Bool))
    (i : Nat) (hi : i < R.domains.length) (hm : i < mask.length) :
    group (store (R, root, mask), unary i) =
      (R.domains[i].zip mask[i]).map fun (a, b) =>
        b && (reached (R, root, mask)).contains (i, a) := by
  let ds := R.domains[i]
  let bits := mask[i]
  let seen := reached (R, root, mask)
  have hds : lookup (unary i,
      FrameWordScansSpec.writeCounted (R.domains.map (writeList unary))) = writeList unary ds := by
    rw [lookup_written, List.getElem?_map, List.getElem?_eq_getElem hi]
    rfl
  have hmask : lookup (unary i, writeMask mask) = bits := by
    have hwrite : writeMask mask = FrameWordScansSpec.writeCounted mask := by
      simp [writeMask, writeList, FrameWordScansSpec.writeCounted, TimeModelSpec.pairWords, unary]
    rw [hwrite, lookup_written, List.getElem?_eq_getElem hm]
    rfl
  have hproj : project (store (R, root, mask), unary i) =
      (DecodedGraph.verticesWord writeRoot seen,
        FrameWordScansSpec.writeCounted (R.domains.map (writeList unary)), writeMask mask) := by
    simp [project, store, RowWitness.decodePair_write, seen]
  unfold group
  rw [hproj]
  change ComponentMaskScan.intersect
    (lookup (unary i, writeMask mask),
      (RowWitness.rootFields (ComponentMaskScan.field
        (DecodedGraph.verticesWord writeRoot seen,
          DomainRoots.counted (unary i, lookup (unary i,
            FrameWordScansSpec.writeCounted (R.domains.map (writeList unary))))))).2) = _
  rw [hds, hmask, DomainRoots.counted_written]
  rw [show ComponentMaskScan.field
        (DecodedGraph.verticesWord writeRoot seen,
          DecodedGraph.verticesWord writeRoot (ds.map fun a => (i, a))) =
      unary (ds.map fun a => (i, a)).length ++
        (ds.map fun a => (i, a)).map (fun a => seen.contains a) from
    ComponentMaskScan.agrees writeRoot ValueReach.rootKeyInjective _ _]
  have hsplit (n : Nat) (w : Word) : (RowWitness.rootFields (unary n ++ w)).2 = w := by
    unfold RowWitness.rootFields splitIdentifier
    rw [readUnary_exact.mpr rfl]
    rfl
  rw [hsplit]
  simp only [ComponentMaskScan.intersect, List.map_map, Function.comp_def]
  suffices ∀ (d : List Nat) (b : Word), List.zipWith (· && ·) b (d.map (fun a => seen.contains (i, a))) =
      (d.zip b).map (fun (a, z) => z && seen.contains (i, a)) from this ds bits
  intro d b
  induction d generalizing b with
  | nil => simp
  | cons a xs ih =>
    cases b with
    | nil => rfl
    | cons b bs =>
      exact congrArg (List.cons (b && seen.contains (i, a))) (ih bs)

theorem payloadExact (p : FrameRecord × Root × List (List Bool))
    (h : maskMatches p.1 p.2.2 = true) :
    payload p = writeMask ((p.1.domains.zipIdx.zip p.2.2).map fun ((ds, i), bits) =>
      (ds.zip bits).map fun (a, b) => b && (reached p).contains (i, a)) := by
  obtain ⟨R, root, mask⟩ := p
  have hcount : R.domains.length = mask.length := by
    have he := beq_iff_eq.mp h
    have hl := congrArg List.length he
    simpa using hl.symm
  unfold payload
  congr 1
  apply List.ext_getElem
  · simp [hcount]
  · intro i hi hj
    have hi' : i < R.domains.length := by simpa using hi
    have hj' : i < mask.length := hcount ▸ hi'
    simp only [List.getElem_map, List.getElem_range, List.getElem_zip, List.getElem_zipIdx, Nat.zero_add]
    exact group_exact R root mask i hi' hj'

end TopicsUA.CSP.AffineComponentWords.CapsGroup

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec WordDecision
open FrameEncoding

open private gatherList_exact prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace ScopeSelection

private def domainStore (ds : List (List Nat)) : Word :=
  FrameWordScansSpec.writeCounted (ds.map (writeList unary))

private theorem domainStoreTime :
    polyTime FrameEncodingSpec.writeRecord domainStore FrameRecord.domains := by
  let bodies := fun R : FrameRecord =>
    FrameWordScans.recordStream (R.domains.map (writeList unary))
  have hFst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    ScopeMask.pairFirst id id
  have hStrip : polyTime (fun p : Word × Word => TimeModelSpec.optionalPair (some p))
      id Prod.fst :=
    RetainedPair.reencode (fun p : Word × Word => some p) (fun _ => rfl) (fun _ => rfl)
      (ea := fun p : Option (Word × Word) => (p.map fun a => true :: separatePair a).getD [])
      (eb := (id : Word → Word)) (f := fun p : Option (Word × Word) => (p.map (id ∘ Prod.fst)).getD [])
      (RetainedPair.runOptional hFst)
  have hBodies : polyTime FrameEncodingSpec.writeRecord id bodies :=
    FrameWordScans.polyTime_comp (g := Prod.fst) PrefixScan.frameFieldsTime hStrip
  have hPair := RetainedPair.fanout (eb := unary) (ec := (id : Word → Word)) frameVariableCountTime hBodies
  have h := FrameWordScans.polyTime_comp hPair RetainedPair.concatTime
  exact RetainedPair.reencode (id : FrameRecord → FrameRecord) (eb := (id : Word → Word))
    (f := fun R : FrameRecord => unary R.domains.length ++ bodies R)
    (g := FrameRecord.domains) (fun _ => rfl)
    (fun ds => by simp [domainStore, FrameWordScansSpec.writeCounted, bodies, FrameWordScans.recordStream]) h

private theorem mapM_domains (ds : List (List Nat)) (kept : List Nat)
    (hvalid : ∀ i ∈ kept, i < ds.length) :
    kept.mapM (fun i => IndexedDomains.readReply (IndexedDomains.lookup (unary i, domainStore ds))) =
      some ((kept.map fun i => ds[i]?.getD []).map (writeList unary)) := by
  induction kept with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.mapM_cons, domainStore, IndexedDomains.lookup_exact,
      IndexedDomains.readReply_reply, List.getElem?_map]
    have hlt := hvalid i List.mem_cons_self
    have hrest := ih (fun j hj => hvalid j (List.mem_cons_of_mem _ hj))
    simp only [domainStore, IndexedDomains.lookup_exact, IndexedDomains.readReply_reply,
      List.getElem?_map] at hrest
    simp [List.getElem?_eq_getElem hlt, hrest]

private theorem gatherDomains_write (ds : List (List Nat)) (kept : List Nat)
    (hvalid : ∀ i ∈ kept, i < ds.length) :
    IndexedDomains.gather (writeList unary kept, domainStore ds) =
      true :: writeList (writeList unary) (kept.map fun i => ds[i]?.getD []) := by
  have hread := gatherList_exact (domainStore ds) kept []
  rw [List.append_nil, mapM_domains ds kept hvalid] at hread
  have hn : readUnary (writeList unary kept) = some (kept.length, kept.flatMap unary) :=
    readUnary_exact.mpr rfl
  unfold IndexedDomains.gather
  simp only [hn, Option.bind_eq_bind, Option.bind_some, hread,
    Option.map_some, FrameWordScansSpec.reply]
  simp [writeList, List.flatMap_def]

def retainedDomains (p : FrameRecord × Nat) : List (List Nat) :=
  (retainedOrdinals p.1 p.2).map fun i => p.1.domains[i]?.getD []

/-- Copy the original domain word at each retained ordinal in increasing
order. The domain store is not rebuilt or reordered during the gather. -/
theorem retainedDomainsTime
    (countedOrdinals : polyTime unary (DecodedGraph.verticesWord unary) List.range) :
    polyTime (pairWord FrameEncodingSpec.writeRecord unary) (writeList (writeList unary))
      retainedDomains := by
  let enc := pairWord FrameEncodingSpec.writeRecord unary
  have hFrame : polyTime enc FrameEncodingSpec.writeRecord (Prod.fst : FrameRecord × Nat → _) :=
    ScopeMask.pairFirst FrameEncodingSpec.writeRecord unary
  have hStore := FrameWordScans.polyTime_comp hFrame domainStoreTime
  have hKept : polyTime enc (writeList unary)
      (fun p : FrameRecord × Nat => retainedOrdinals p.1 p.2) :=
    FrameWordScans.polyTime_comp (selectedForTime countedOrdinals)
      (ScopeMask.pairFirst (writeList unary) encodeTables)
  have hArg : polyTime enc separatePair
      (fun p : FrameRecord × Nat => (writeList unary (retainedOrdinals p.1 p.2), domainStore p.1.domains)) :=
    RetainedPair.fanout (eb := writeList unary) (ec := domainStore) hKept hStore
  have hRaw := FrameWordScans.polyTime_comp hArg IndexedDomains.gatherTime
  have hTagged : polyTime enc (fun ds => true :: writeList (writeList unary) ds) retainedDomains := by
    refine RetainedPair.reencode (id : FrameRecord × Nat → _) (fun _ => rfl) ?_ hRaw
    intro p
    apply (gatherDomains_write p.1.domains (retainedOrdinals p.1 p.2) ?_).symm
    intro i hi
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  have hStrip : polyTime (fun ds => true :: writeList (writeList unary) ds)
      (writeList (writeList unary)) (id : List (List Nat) → List (List Nat)) :=
    RetainedPair.reencode (fun ds => some (writeList (writeList unary) ds))
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.runOptional
        (FrameWordScans.polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime))
  exact FrameWordScans.polyTime_comp hTagged hStrip

end ScopeSelection

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

open AffineComponentWordsSpec FrameEncodingSpec TimeModelSpec WordDecision ScopeSelection
open FrameEncoding

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

namespace RetainedRuntime

open CapsInput (framePair framePairTime bindPairTime)

private def unaryPair (p : Nat × Nat) : Word := unary p.1 ++ unary p.2

private theorem unaryLessTime : polyTime unaryPair decisionBit (fun p : Nat × Nat => decide (p.1 < p.2)) := by
  let observed (w : Word) := decisionBit (w = true :: FrameWordScansSpec.orderCode .lt)
  have hObserved : polyTime id id observed := by
    apply ControlSummary.boundedLookup 3 _ [false] ?_ (fun _ => Or.inl (List.cons_ne_nil _ _))
    intro bits hs
    have hne : bits ≠ true :: FrameWordScansSpec.orderCode .lt := by intro he; subst bits; contradiction
    simp [hne]
  have hCompare : polyTime id id FrameWordScansSpec.compareIdentifiers :=
    RetainedPair.forget FrameWordScans.compareIdentifiersTime
  have h := FrameWordScans.polyTime_comp hCompare hObserved
  refine RetainedPair.reencode unaryPair (fun _ => rfl) ?_ h
  rintro ⟨a, b⟩
  have ha : readUnary (unaryPair (a, b)) = some (a, unary b) := readUnary_exact.mpr rfl
  have hb : readUnary (unary b) = some (b, []) := readUnary_exact.mpr (List.append_nil _).symm
  simp only [Function.comp_apply, id_eq, observed, FrameWordScansSpec.compareIdentifiers, ha, hb,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, FrameWordScansSpec.reply]
  have hlt : (a < b) = (compare a b = .lt) := propext compare_lt_iff_lt.symm
  apply congrArg decisionBit
  apply decide_eq_decide.mpr
  rw [hlt]
  cases compare a b <;> simp [FrameWordScansSpec.orderCode]

def inputEncoding : FrameRecord × Nat → Word :=
  pairWord FrameEncodingSpec.writeRecord unary

private theorem rootFieldTime : polyTime inputEncoding unary (Prod.snd : FrameRecord × Nat → Nat) :=
  ScopeMask.pairSecond FrameEncodingSpec.writeRecord unary

private theorem frameFieldTime : polyTime inputEncoding FrameEncodingSpec.writeRecord
    (Prod.fst : FrameRecord × Nat → FrameRecord) :=
  ScopeMask.pairFirst FrameEncodingSpec.writeRecord unary

def guard (p : FrameRecord × Nat) : Bool :=
  decide (p.2 < p.1.domains.length) && scopeUsed p.1 p.2

theorem guardTime : polyTime inputEncoding decisionBit guard := by
  have hCount := FrameWordScans.polyTime_comp frameFieldTime frameVariableCountTime
  have hPair := RetainedPair.fanout (eb := unary) (ec := unary) rootFieldTime hCount
  have hCat := FrameWordScans.polyTime_comp hPair RetainedPair.concatTime
  have hBounds : polyTime inputEncoding unaryPair
      (fun p : FrameRecord × Nat => (p.2, p.1.domains.length)) :=
    RetainedPair.reencode (id : FrameRecord × Nat → _) (fun _ => rfl) (fun _ => rfl) hCat
  have hLess := FrameWordScans.polyTime_comp hBounds unaryLessTime
  have hQuery := RetainedPair.fanout (eb := unary) (ec := FrameEncodingSpec.writeRecord)
    rootFieldTime frameFieldTime
  have hUsedRaw := FrameWordScans.polyTime_comp hQuery scopeUsedFrameTime
  have hUsed : polyTime inputEncoding decisionBit (fun p : FrameRecord × Nat => scopeUsed p.1 p.2) :=
    RetainedPair.reencode (id : FrameRecord × Nat → _) (fun _ => rfl)
      (fun p => congrArg decisionBit (scopeUsedFrame_write p.2 p.1).symm) hUsedRaw
  exact binaryTime (· && ·) hLess hUsed

private theorem guardPayloadTime {α : Type} {enc : α → Word} (f : α → Word) (condition : α → Bool)
    (hF : polyTime enc id f) (hC : polyTime enc decisionBit condition) :
    polyTime enc id (fun a => if condition a then f a else []) := by
  have hTag : polyTime decisionBit id (acceptBitTag ∘ decisionBit) :=
    RetainedPair.reencode decisionBit (fun _ => rfl) (fun _ => rfl) acceptBitTagTime
  have h := FrameWordScans.polyTime_comp (RetainedPair.fanout hF
    (FrameWordScans.polyTime_comp hC hTag)) RetainedPair.selectPayloadTime
  refine RetainedPair.reencode (id : α → α) (fun _ => rfl) ?_ h
  intro a
  cases hs : condition a <;> simp [hs, acceptBitTag, RetainedPair.selectPayload, TimeModelSpec.decisionBit]

/-- Encode the exact successful retained result with the frame payload first
and its original increasing ordinal map second. -/
def reply (p : FrameRecord × Nat) : Word :=
  frameReply ((retainedRecord p.1 p.2).map fun (ids, C) =>
    TimeModelSpec.pairWords (FrameEncodingSpec.writeRecord C) (writeList unary ids))

/-- Compile the typed retention operation using the checked ordinal generator
and a timed relabeling of the selected ordered table stream. -/
theorem replyTime
    (countedOrdinals : polyTime unary (DecodedGraph.verticesWord unary) List.range)
    (relabelTime : polyTime selectionWord (writeList writeTable)
      (fun p : List Nat × List TableRecord => p.2.map (relabelTable p.1))) :
    polyTime inputEncoding id reply := by
  let retained (p : FrameRecord × Nat) : FrameRecord :=
    ⟨retainedDomains p, (scopeTables p.1 p.2).map (relabelTable (retainedOrdinals p.1 p.2))⟩
  have hDomains := retainedDomainsTime countedOrdinals
  have hSelection := selectedForTime countedOrdinals
  have hTables := FrameWordScans.polyTime_comp hSelection relabelTime
  have hParts := RetainedPair.fanout (eb := writeList (writeList unary)) (ec := writeList writeTable)
    hDomains hTables
  have hConcat := FrameWordScans.polyTime_comp hParts RetainedPair.concatTime
  have hFrame : polyTime inputEncoding FrameEncodingSpec.writeRecord retained :=
    RetainedPair.reencode (id : FrameRecord × Nat → _) (eb := (id : Word → Word))
      (f := FrameEncodingSpec.writeRecord ∘ retained) (g := retained)
      (fun _ => rfl) (fun _ => rfl) hConcat
  have hMap : polyTime inputEncoding (writeList unary)
      (fun p : FrameRecord × Nat => retainedOrdinals p.1 p.2) :=
    FrameWordScans.polyTime_comp hSelection (ScopeMask.pairFirst (writeList unary) encodeTables)
  have hBoth := RetainedPair.fanout (eb := FrameEncodingSpec.writeRecord) (ec := writeList unary)
    hFrame hMap
  have hPack := FrameWordScans.polyTime_comp hBoth TopicsUA.CSP.pairWords_polyTime
  have hFlag := FrameWordScans.polyTime_comp hPack (prependTime [true])
  have hFinal := guardPayloadTime _ guard hFlag guardTime
  refine RetainedPair.reencode (id : FrameRecord × Nat → _) (fun _ => rfl) ?_ hFinal
  intro p
  have hg : (decide (p.2 < p.1.domains.length) && scopeUsed p.1 p.2) = guard p := rfl
  simp only [reply, retainedRecord, hg, id_eq]
  cases guard p <;> rfl

private def readOrdinal (input : Word) : Option Nat := do
  let (root, []) ← readUnary input | none
  some root

private theorem emptyWordTime : polyTime (id : Word → Word) decisionBit List.isEmpty := by
  let f (word : Word) := decisionBit word.isEmpty
  have h : polyTime id id f := by
    apply ControlSummary.boundedLookup 0 _ [false] ?_ (fun _ => Or.inl (List.cons_ne_nil _ _))
    intro word hw
    cases word with
    | nil => contradiction
    | cons b rest => rfl
  exact RetainedPair.reencode (id : Word → Word) (eb := (id : Word → Word))
    (f := f) (g := List.isEmpty) (fun _ => rfl) (fun _ => rfl) h

private theorem ordinalEnvelopeTime :
    polyTime id (fun p => frameReply (p.map unary)) readOrdinal := by
  have hFirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    ScopeMask.pairFirst id id
  have hFlag := FrameWordScans.polyTime_comp hFirst (prependTime [true])
  have hEmpty := FrameWordScans.polyTime_comp RetainedPair.secondTime emptyWordTime
  have hGuard := guardPayloadTime _ (fun p : Word × Word => p.2.isEmpty) hFlag hEmpty
  have hCall : polyTime TimeModelSpec.optionalPair id
      (fun p : Option (Word × Word) => (p.map fun (token, rest) =>
        if rest.isEmpty then true :: token else []).getD []) := by
    apply RetainedPair.reencode (id : Option (Word × Word) → _) ?_ ?_
      (RetainedPair.runOptional hGuard)
    · intro p
      cases p <;> rfl
    · intro p
      cases p with
      | none => rfl
      | some p => cases p; rfl
  have h := FrameWordScans.polyTime_comp splitIdentifierTime hCall
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  unfold readOrdinal splitIdentifier
  simp only [Function.comp_apply, id_eq]
  cases hread : readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨root, tail⟩ := p
    cases tail <;> rfl

private def ordinalPair (p : Word × Word) : Option (Word × Word) :=
  (readOrdinal p.2).map fun n => (p.1, unary n)

private theorem ordinalPairTime : polyTime separatePair TimeModelSpec.optionalPair ordinalPair := by
  let encode (p : Word × Option Nat) := separatePair (p.1, frameReply (p.2.map unary))
  have hParse : polyTime separatePair encode (fun p : Word × Word => (p.1, readOrdinal p.2)) :=
    RetainedPair.reencode (id : Word × Word → _) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false id some (fun _ => rfl) ordinalEnvelopeTime)
  exact FrameWordScans.polyTime_comp hParse (RetainedPair.promoteEncodedTime unary)

private def request (input : Word) : Option (FrameRecord × Nat) := do
  let (frame, word) ← TimeModelSpec.unpairWords input
  let root ← readOrdinal word
  let R ← FrameEncodingSpec.readRecord frame
  some (R, root)

private def requestEncoding (p : Option (FrameRecord × Nat)) : Word :=
  frameReply (p.map inputEncoding)

private theorem requestTime : polyTime id requestEncoding request := by
  have h := FrameWordScans.polyTime_comp TopicsUA.CSP.unpairWords_polyTime
    (FrameWordScans.polyTime_comp (bindPairTime ordinalPairTime) (bindPairTime framePairTime))
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  change requestEncoding (request input) =
    TimeModelSpec.optionalPair (((TimeModelSpec.unpairWords input).bind ordinalPair).bind framePair)
  unfold request requestEncoding
  cases hu : TimeModelSpec.unpairWords input with
  | none => rfl
  | some p =>
    obtain ⟨frame, key⟩ := p
    cases hr : readOrdinal key with
    | none => simp [TimeModelSpec.optionalPair, ordinalPair, hr, frameReply]
    | some root =>
      cases hf : FrameEncodingSpec.readRecord frame <;>
        simp [ordinalPair, framePair, hr, hf, TimeModelSpec.optionalPair,
          frameReply, inputEncoding, WordDecision.pairWord]

/-- Compile the complete retained request parser and its guarded response
on arbitrary input words. Malformed requests, unused ordinals and bounds
failures produce the empty word. -/
theorem wordTime
    (countedOrdinals : polyTime unary (DecodedGraph.verticesWord unary) List.range)
    (relabelTime : polyTime selectionWord (writeList writeTable)
      (fun p : List Nat × List TableRecord => p.2.map (relabelTable p.1))) :
    FrameEncodingSpec.RetainingTime retainedWord := by
  apply RetainedPair.retain
  have hReply : polyTime requestEncoding id (fun p : Option (FrameRecord × Nat) => (p.map reply).getD []) := by
    apply RetainedPair.reencode (id : Option (FrameRecord × Nat) → _) ?_
      (fun _ => rfl) (RetainedPair.runOptional (replyTime countedOrdinals relabelTime))
    intro p
    cases p <;> rfl
  have h := FrameWordScans.polyTime_comp requestTime hReply
  refine RetainedPair.reencode (id : Word → Word) (g := retainedWord) (fun _ => rfl) ?_ h
  intro input
  unfold retainedWord AffineComponentWordsSpec.retainedWord request
  simp only [Function.comp_apply, id_eq]
  cases hu : TimeModelSpec.unpairWords input with
  | none => rfl
  | some p =>
    obtain ⟨frame, key⟩ := p
    unfold readOrdinal
    cases hr : readUnary key with
    | none => simp [hr, frameReply]
    | some rootData =>
      obtain ⟨root, tail⟩ := rootData
      cases tail with
      | cons b tail => simp [hr, frameReply]
      | nil =>
        cases hf : FrameEncodingSpec.readRecord frame with
        | none => simp [hr, hf, frameReply]
        | some R => simp [hr, hf, reply, Option.map_eq_bind, Option.pure_def]

end RetainedRuntime

end TopicsUA.CSP.AffineComponentWords

namespace TopicsUA.CSP.AffineComponentWords

namespace CapsInput

open TimeModelSpec AffineComponentWordsSpec FrameEncodingSpec
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- The supplied root is valid exactly when its two tokens occur together
in the original ordered vertex enumeration. -/
def rootValid (p : FrameRecord × Root × List (List Bool)) : Bool :=
  (valueVertices p.1).contains p.2.1

private theorem rootWrite_injective : Function.Injective writeRoot := by
  intro a b h
  have ha : readRoot (writeRoot a) = some (a, []) :=
    readRoot_exact.mpr (List.append_nil _).symm
  have hb : readRoot (writeRoot b) = some (b, []) :=
    readRoot_exact.mpr (List.append_nil _).symm
  rw [h, hb] at ha
  exact congrArg Prod.fst (Option.some.inj ha).symm

theorem rootValidTime : polyTime payloadWord decisionBit rootValid := by
  have hframe : polyTime payloadWord FrameEncodingSpec.writeRecord
      (Prod.fst : FrameRecord × Root × List (List Bool) → FrameRecord) :=
    ScopeMask.pairFirst FrameEncodingSpec.writeRecord queryWord
  have hroot : polyTime payloadWord writeRoot
      (fun p : FrameRecord × Root × List (List Bool) => p.2.1) :=
    polyTime_comp (ScopeMask.pairSecond FrameEncodingSpec.writeRecord queryWord)
      (ScopeMask.pairFirst writeRoot writeMask)
  have hlist := polyTime_comp hframe RootScan.countedTime
  have h := polyTime_comp (RetainedPair.fanout hroot hlist)
    (OrderedWordScan.anyRawTime _ WordDecision.equalTime)
  apply RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _) (fun _ => rfl) ?_ h
  intro p
  change decisionBit (rootValid p) =
    decisionBit (OrderedWordScan.anyRaw (fun q : Word × Word => q.1 == q.2)
      (writeRoot p.2.1, OrderedWordScan.listWord ((valueVertices p.1).map writeRoot)))
  congr 1
  rw [OrderedWordScan.anyRaw_agrees, List.any_map]
  apply Bool.eq_iff_iff.mpr
  simp only [rootValid, List.contains_iff_mem, List.any_eq_true, Function.comp_apply, beq_iff_eq,
    rootWrite_injective.eq_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨x, hx, he⟩ => he.symm ▸ hx⟩

def checkCaps (p : FrameRecord × Root × List (List Bool)) : Bool :=
  rootValid p && maskMatches p.1 p.2.2

theorem checkCapsTime : polyTime payloadWord decisionBit checkCaps :=
  WordDecision.binaryTime (· && ·) rootValidTime MaskShape.maskMatchesTime

/-- Put the successful payload behind its tag only after the exact root
and mask-shape checks. The complete result is empty on all failing inputs. -/
theorem capsWordTime_of_groupedPayload (payload : FrameRecord × Root × List (List Bool) → Word)
    (hPayloadTime : polyTime payloadWord id payload)
    (hPayloadExact : ∀ p, maskMatches p.1 p.2.2 = true →
      payload p = writeMask ((p.1.domains.zipIdx.zip p.2.2).map fun ((ds,i),bits) =>
        (ds.zip bits).map fun (a,b) =>
          b && (reach (valueVertices p.1) (valueEdge p.1) p.2.1).contains (i,a))) :
    FrameEncodingSpec.RetainingTime AffineComponentWordsSpec.capsWord := by
  apply capsWordTime_of_payload
  have hLeft := polyTime_comp hPayloadTime (prependTime [true])
  have hRight := polyTime_comp checkCapsTime (RetainedPair.reencode decisionBit
    (fun _ => rfl) (fun _ => rfl) acceptTagTime)
  have h := polyTime_comp (RetainedPair.fanout (eb := id) (ec := id) hLeft hRight)
    RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : FrameRecord × Root × List (List Bool) → _) (fun _ => rfl) ?_ h
  intro p
  change frameReply ((capRecord p.1 p.2.1 p.2.2).map writeMask) =
    RetainedPair.selectPayload (true :: payload p, acceptTag (TimeModelSpec.decisionBit (checkCaps p)))
  have hone : checkCaps p = ((valueVertices p.1).contains p.2.1 && maskMatches p.1 p.2.2) := rfl
  unfold capRecord
  dsimp only
  rw [← hone]
  cases hc : checkCaps p
  · rfl
  · have hmask : maskMatches p.1 p.2.2 = true := (Bool.and_eq_true_iff.mp (hone.symm ▸ hc)).2
    rw [hPayloadExact p hmask]
    rfl

end CapsInput

end TopicsUA.CSP.AffineComponentWords


namespace TopicsUA.CSP.AffineComponentWords

theorem retainedWordTime : FrameEncodingSpec.RetainingTime retainedWord :=
  RetainedRuntime.wordTime OrdinalScan.countedTime RelabelTable.recordsTime

theorem capsWordTime : FrameEncodingSpec.RetainingTime capsWord :=
  CapsInput.capsWordTime_of_groupedPayload CapsGroup.payload CapsGroup.payloadTime CapsGroup.payloadExact

theorem wordTime : AffineComponentWordsSpec.WordTime :=
  ⟨retainedWordTime, linkedWordTime, rootsWordTime, capsWordTime⟩

end TopicsUA.CSP.AffineComponentWords
