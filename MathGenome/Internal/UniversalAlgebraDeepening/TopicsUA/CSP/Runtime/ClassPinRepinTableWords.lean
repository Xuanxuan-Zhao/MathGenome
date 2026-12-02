import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ClassPinRepinTableWords
import Batteries.Tactic.OpenPrivate


namespace TopicsUA.CSP.ClassPinPreparationWords.RepinTables

open FrameEncoding
open FrameEncodingSpec (TableRecord writeList writeTable readTable readCounted frameReply)
open FrameWordScansSpec (reply writeCounted readSeparatePair)
open FrameWordScans (polyTime_comp)
open TimeModelSpec (Word unary readUnary readList separatePair optionalPair decisionBit
  polyTime unpairWords pairWords)
open ClassPinRepinTableWordsSpec (arguments keyTable rawTable rowFits RepinTableWords)
open ExternalStreamCompilation (validScope scopeOrderTime)

open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private length_flatMap_le RetainedPair.truePrefixTime
  readTable_exact readValues_exact readValueLists_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

private theorem scopeBlocks {X : Type} (put : X → Word) (default : X)
    (values : List X) (scope : List Nat) (bound : ∀ i ∈ scope, i < values.length) :
    scope.mapM (fun i => IndexedDomains.readReply
      (IndexedDomains.lookup (unary i, writeCounted (values.map put)))) =
      some (scope.map (fun i => put (values[i]?.getD default))) := by
  induction scope with
  | nil => rfl
  | cons i scope ih =>
    have hi := bound i (by simp)
    have hscope : ∀ j ∈ scope, j < values.length := fun j hj => bound j (by simp [hj])
    rw [List.mapM_cons]
    simp only [Option.bind_eq_bind, ih hscope]
    simp [IndexedDomains.lookup_exact, List.getElem?_map, List.getElem?_eq_getElem hi]

/-- Gather encoded ordinal-indexed values in the table's local scope order. -/
theorem gather_exact {X : Type} (put : X → Word) (default : X) (values : List X) (scope : List Nat)
    (bound : ∀ i ∈ scope, i < values.length) :
    IndexedDomains.gather (writeList unary scope, writeCounted (values.map put)) =
      reply (some (writeList put (scope.map fun i => values[i]?.getD default))) := by
  rw [IndexedDomains.gather_scope]
  unfold IndexedDomains.tableInput
  rw [scopeBlocks put default values scope bound]
  simp [writeList, List.flatMap_def, List.map_map, Function.comp_def]

/-- Remove the success tag while keeping the collected list in its canonical encoding. -/
def collectFields (p : Word × Word) : Word :=
  QueryDispatch.strip (IndexedDomains.gather p)

theorem collectFieldsTime : polyTime separatePair id collectFields :=
  FrameWordScans.polyTime_comp IndexedDomains.gatherTime QueryDispatch.stripTime

theorem collectFields_exact {X : Type} (put : X → Word) (default : X) (values : List X)
    (scope : List Nat) (bound : ∀ i ∈ scope, i < values.length) :
    collectFields (writeList unary scope, writeCounted (values.map put)) =
      writeList put (scope.map fun i => values[i]?.getD default) := by
  simp [collectFields, gather_exact put default values scope bound, QueryDispatch.strip,
    RetainedPair.nextArgument, FrameWordScansSpec.reply]

/-- Bound a counted list by its number of entries and a uniform field width. -/
theorem writeList_length_le {X : Type*} (put : X → Word) (values : List X) (width : Nat)
    (h : ∀ v ∈ values, (put v).length ≤ width) :
    (writeList put values).length ≤ (values.length + 1) + values.length * width := by
  simpa only [writeList, List.length_append, unary, List.length_replicate,
    List.length_cons, List.length_nil, Nat.zero_add] using
    Nat.add_le_add_left (length_flatMap_le values put width h) (values.length + 1)

private theorem readWhole_written {store : Word} {fields : List Word}
    (h : FrameWordScansSpec.readWhole store = some fields) : store = writeCounted fields := by
  unfold FrameWordScansSpec.readWhole at h
  cases hc : FrameWordScansSpec.readCounted store with
  | none => simp [hc] at h
  | some data =>
    obtain ⟨blocks, tail⟩ := data
    cases tail with
    | nil =>
      have hb : blocks = fields := by simpa [hc] using h
      subst blocks
      simpa only [List.append_nil] using FrameWordScans.codec.2.1 _ _ _ hc
    | cons b tail => simp [hc] at h

private theorem lookup_length (store : Word) (i : Nat) (block : Word)
    (h : IndexedDomains.readReply (IndexedDomains.lookup (unary i, store)) = some block) :
    block.length ≤ store.length := by
  simp only [IndexedDomains.lookup, FrameWordScansSpec.access, readUnary_encode,
    Option.bind_eq_bind, Option.bind_some, IndexedDomains.readReply_reply] at h
  cases hs : FrameWordScansSpec.readWhole store with
  | none => simp [hs] at h
  | some fields =>
    have hi : fields[i]? = some block := by simpa [hs] using h
    have hmem : TimeModelSpec.pairWords block [] ∈
        fields.map (fun f => TimeModelSpec.pairWords f []) :=
      List.mem_map.mpr ⟨block, List.mem_of_getElem? hi, rfl⟩
    have hflat := (List.sublist_flatten_of_mem hmem).length_le
    change (TimeModelSpec.pairWords block []).length ≤
      (fields.flatMap fun f => TimeModelSpec.pairWords f []).length at hflat
    rw [readWhole_written hs]
    simp only [writeCounted, List.length_append]
    have hsmall : block.length ≤ (TimeModelSpec.pairWords block []).length := by
      simp [TimeModelSpec.pairWords]
    exact (hsmall.trans hflat).trans (Nat.le_add_left _ _)

private theorem scopeBlocks_length {store : Word} {scope : List Nat} {blocks : List Word}
    (h : scope.mapM (fun i => IndexedDomains.readReply
      (IndexedDomains.lookup (unary i, store))) = some blocks) :
    blocks.flatten.length ≤ scope.length * store.length := by
  induction scope generalizing blocks with
  | nil =>
    cases h
    simp
  | cons i scope ih =>
    rw [List.mapM_cons] at h
    cases hp : IndexedDomains.readReply (IndexedDomains.lookup (unary i, store)) with
    | none => simp [hp] at h
    | some block =>
      cases ht : scope.mapM (fun j => IndexedDomains.readReply
          (IndexedDomains.lookup (unary j, store))) with
      | none => simp [hp, ht] at h
      | some tail =>
        have he : block :: tail = blocks := by simpa [hp, ht] using h
        subst blocks
        simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
        exact (Nat.add_le_add (lookup_length _ _ _ hp) (ih ht)).trans_eq (Nat.add_comm _ _)

/-- Selection repeats at most one store-sized field per scope entry, even
when the dictionary word is malformed. -/
theorem collectFields_length (store : Word) (scope : List Nat) :
    (collectFields (writeList unary scope, store)).length ≤
      (scope.length + 1) + scope.length * store.length := by
  rw [collectFields, IndexedDomains.gather_scope]
  unfold IndexedDomains.tableInput
  cases hs : scope.mapM (fun i => IndexedDomains.readReply
      (IndexedDomains.lookup (unary i, store))) with
  | none => simp [QueryDispatch.strip, FrameWordScansSpec.reply, RetainedPair.nextArgument]
  | some blocks =>
    change (unary scope.length ++ blocks.flatten ++ []).length ≤ _
    simpa only [List.append_nil, List.length_append, unary, List.length_replicate,
      List.length_cons, List.length_nil, Nat.zero_add] using
      Nat.add_le_add_left (scopeBlocks_length hs) (scope.length + 1)

private theorem fstTime : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
  show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
    polyTime_comp RetainedPair.swapTime RetainedPair.secondTime

private def payloadEncoding (p : Word × Word × Word) : Word :=
  separatePair (p.1, separatePair p.2)

private theorem payloadFirstTime :
    polyTime payloadEncoding id (fun p : Word × Word × Word => p.2.1) :=
  polyTime_comp (RetainedPair.reencode (fun p : Word × Word × Word => (p.1, separatePair p.2))
    (eb := (id : Word → Word)) (f := Prod.snd) (fun _ => rfl) (fun _ => rfl)
    RetainedPair.secondTime) fstTime

private theorem payloadLastTime :
    polyTime payloadEncoding id (fun p : Word × Word × Word => p.2.2) :=
  polyTime_comp (RetainedPair.reencode (fun p : Word × Word × Word => (p.1, separatePair p.2))
    (eb := (id : Word → Word)) (f := Prod.snd) (fun _ => rfl) (fun _ => rfl)
    RetainedPair.secondTime) RetainedPair.secondTime

private theorem gatheredTime :
    polyTime payloadEncoding id (fun p : Word × Word × Word => collectFields (p.2.1, p.1)) := by
  have h : polyTime payloadEncoding separatePair (fun p : Word × Word × Word => (p.1, p.2.1)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) fstTime
  have hswap : polyTime payloadEncoding separatePair (fun p : Word × Word × Word => (p.2.1, p.1)) :=
    polyTime_comp h RetainedPair.swapTime
  exact polyTime_comp (g := collectFields) hswap collectFieldsTime

private def keyPayload (p : Word × Word × Word) : Word :=
  collectFields (p.2.1, p.1) ++ p.2.2

private theorem keyPayloadTime : polyTime payloadEncoding id keyPayload :=
  polyTime_comp (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    gatheredTime payloadLastTime) RetainedPair.concatTime

/-- A local row kernel has at most k cap fields of at most B bits each,
together with its counted row block. The outer delimiter encodes this pair. -/
private def localBudget (k B : Nat) : Nat :=
  2 * (k + 1 + k * B) + B + 1

private def filterPayload (k B : Nat) (input : Word) : Word :=
  if input.length ≤ localBudget k B then
    (do
      let (capWord, rowWord) ← readSeparatePair input
      let (caps, []) ← readCounted (readCounted readUnary) capWord | none
      let (rows, []) ← readCounted (readCounted readUnary) rowWord | none
      some (writeList (writeList unary) (rows.filter (rowFits caps)))).getD []
  else []

private theorem filterPayloadTime (k B : Nat) : polyTime id id (filterPayload k B) := by
  have h : FrameLocalTablesSpec.RetainingTime (filterPayload k B) :=
    FrameLocalTables.finiteLookupTime (localBudget k B) (filterPayload k B)
      (fun input h => by simp [filterPayload, Nat.not_le_of_lt h])
  exact polyTime_comp h RetainedPair.secondTime

private def rawPayload (k B : Nat) (p : Word × Word × Word) : Word :=
  p.2.1 ++ filterPayload k B (separatePair (collectFields (p.2.1, p.1), p.2.2))

private theorem rawPayloadTime (k B : Nat) : polyTime payloadEncoding id (rawPayload k B) :=
  polyTime_comp
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
      payloadFirstTime (polyTime_comp
        (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
          gatheredTime payloadLastTime) (RetainedPair.reencode separatePair
            (eb := (id : Word → Word)) (f := filterPayload k B) (fun _ => rfl) (fun _ => rfl)
            (filterPayloadTime k B))))
    RetainedPair.concatTime

private def scopedEncoding (p : Word × List Nat × Word) : Word :=
  payloadEncoding (p.1, writeList unary p.2.1, p.2.2)

private theorem checkScopeTime (k : Nat) :
    polyTime scopedEncoding decisionBit (fun p => validScope k p.2.1) := by
  have h : polyTime scopedEncoding (writeList unary) (fun p => p.2.1) :=
    RetainedPair.reencode (fun p : Word × List Nat × Word => (p.1, writeList unary p.2.1, p.2.2))
      (eb := (id : Word → Word)) (f := fun p => p.2.1)
      (fun _ => rfl) (fun _ => rfl) payloadFirstTime
  exact polyTime_comp h (scopeOrderTime k)

private def tagWord (w : Word) : Word := if w = [true] then [true] else []

private theorem tagWordTime : polyTime id id tagWord := by
  have h : FrameLocalTablesSpec.RetainingTime tagWord :=
    FrameLocalTables.finiteLookupTime 1 tagWord (fun w h => by
      have hw : w ≠ [true] := by
        rintro rfl
        simp at h
      simp [tagWord, hw])
  exact polyTime_comp h RetainedPair.secondTime

private def tagEncoding {X : Type} (encode : X → Word) (p : Option X) : Word :=
  (p.map (fun x => true :: encode x)).getD []

private theorem guardTime {X : Type} {encode : X → Word} {test : X → Bool}
    (htest : polyTime encode decisionBit test) :
    polyTime encode (tagEncoding encode) (fun x => if test x then some x else none) := by
  have hp : polyTime encode (fun x => true :: encode x) (id : X → X) :=
    RetainedPair.reencode encode (eb := (id : Word → Word))
      (f := fun w => true :: w) (fun _ => rfl) (fun _ => rfl) RetainedPair.truePrefixTime
  have ht : polyTime decisionBit id (tagWord ∘ decisionBit) :=
    RetainedPair.reencode decisionBit (eb := (id : Word → Word))
      (f := tagWord) (fun _ => rfl) (fun _ => rfl) tagWordTime
  have h := polyTime_comp (RetainedPair.fanout (eb := fun x => true :: encode x)
    (ec := (id : Word → Word)) hp (polyTime_comp htest ht)) RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : X → X) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  intro x
  cases hx : test x <;>
    simp [tagEncoding, hx, Function.comp_def, RetainedPair.selectPayload, tagWord, TimeModelSpec.decisionBit]

private def tablePayload (T : TableRecord) : List Nat × Word :=
  (T.scope, writeList (writeList unary) T.rows)

private def scopePayloadEncoding (p : List Nat × Word) : Word :=
  separatePair (writeList unary p.1, p.2)

private theorem tablePayloadTime : polyTime writeTable scopePayloadEncoding tablePayload := by
  have h : polyTime writeTable optionalPair (fun T => TablePrefix.splitScope (writeTable T)) :=
    RetainedPair.reencode writeTable (fun _ => rfl) (fun _ => rfl) TablePrefix.splitScopeTime
  have h' : polyTime writeTable id (fun T =>
      QueryDispatch.strip (optionalPair (TablePrefix.splitScope (writeTable T)))) :=
    polyTime_comp h (RetainedPair.reencode optionalPair (fun _ => rfl) (fun _ => rfl)
      QueryDispatch.stripTime)
  apply RetainedPair.reencode (id : TableRecord → TableRecord) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h'
  intro T
  have hs : readCounted readUnary (writeTable T) =
      some (T.scope, writeList (writeList unary) T.rows) := (readValues_exact _ _ _).mpr rfl
  simp [TablePrefix.splitScope, hs, TimeModelSpec.optionalPair, QueryDispatch.strip, RetainedPair.nextArgument,
    scopePayloadEncoding, tablePayload]

private def tableInputEncoding (p : Word × TableRecord) : Word :=
  separatePair (p.1, writeTable p.2)

private theorem tableInputTime :
    polyTime tableInputEncoding scopedEncoding (fun p => (p.1, tablePayload p.2)) := by
  have h := RetainedPair.mapRightEncoded false writeTable some (fun _ => rfl) tablePayloadTime
  exact RetainedPair.reencode (id : Word × TableRecord → Word × TableRecord)
    (eb := separatePair) (fun _ => rfl) (fun _ => rfl) h

private def itemEncoding (p : Word × TableRecord × Word) : Word :=
  separatePair (p.1, separatePair (writeTable p.2.1, p.2.2))

private def readOccurrence (k : Nat) (payload : Word × Word × Word → Word)
    (store input : Word) : Option (Word × Word) := do
  let (T, tail) ← readTable input
  if validScope k T.scope then
    some (payload (store, writeList unary T.scope, writeList (writeList unary) T.rows), tail)
  else none

private theorem readOccurrenceTime (k : Nat) {payload : Word × Word × Word → Word}
    (hp : polyTime payloadEncoding id payload) :
    polyTime separatePair optionalPair (fun p : Word × Word => readOccurrence k payload p.1 p.2) := by
  let entry (p : Word × Word) := (p.1, readTable p.2)
  let tableWire (p : TableRecord × Word) := separatePair (writeTable p.1, p.2)
  let entryWire (p : Word × Option (TableRecord × Word)) :=
    separatePair (p.1, FrameEncodingSpec.frameReply (p.2.map tableWire))
  have hparse : polyTime (id : Word → Word) (fun p : Option (TableRecord × Word) =>
      FrameEncodingSpec.frameReply (p.map tableWire)) readTable := by
    apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ TablePrefix.splitTime
    intro input
    cases h : readTable input with
    | none => simp [TablePrefix.split, h, FrameEncodingSpec.frameReply, TimeModelSpec.optionalPair]
    | some p =>
      cases p
      simp [TablePrefix.split, h, tableWire, FrameEncodingSpec.frameReply, TimeModelSpec.optionalPair]
  have hentry : polyTime separatePair entryWire entry :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
      (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl) hparse)
  let activate (p : Word × Option (TableRecord × Word)) :=
    p.2.map (fun t => (p.1, t))
  have hactivate : polyTime entryWire (tagEncoding itemEncoding) activate := by
    apply RetainedPair.reencode (id : (Word × Option (TableRecord × Word)) →
      (Word × Option (TableRecord × Word))) (eb := optionalPair) (fun _ => rfl) ?_
      (RetainedPair.promoteEncodedTime tableWire)
    rintro ⟨store, p⟩
    cases p <;> rfl
  let tableInput (p : Word × TableRecord × Word) := (p.1, p.2.1)
  have htable : polyTime itemEncoding tableInputEncoding tableInput := by
    have htableWord : polyTime tableWire id (fun p : TableRecord × Word => writeTable p.1) :=
      RetainedPair.reencode (fun p : TableRecord × Word => (writeTable p.1, p.2))
        (eb := (id : Word → Word)) (f := Prod.fst) (fun _ => rfl) (fun _ => rfl) fstTime
    exact RetainedPair.reencode (id : Word × TableRecord × Word → Word × TableRecord × Word)
      (eb := separatePair) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.mapRightEncoded false tableWire some (fun _ => rfl) htableWord)
  have hcheck : polyTime itemEncoding decisionBit (fun p => validScope k p.2.1.scope) :=
    polyTime_comp (polyTime_comp htable tableInputTime) (checkScopeTime k)
  have hpayload : polyTime scopedEncoding id
      (fun p : Word × List Nat × Word => payload (p.1, writeList unary p.2.1, p.2.2)) :=
    RetainedPair.reencode (fun p : Word × List Nat × Word => (p.1, writeList unary p.2.1, p.2.2))
      (fun _ => rfl) (fun _ => rfl) hp
  have htail : polyTime itemEncoding id (fun p : Word × TableRecord × Word => p.2.2) :=
    polyTime_comp (RetainedPair.reencode (fun p : Word × TableRecord × Word => (p.1, tableWire p.2))
      (eb := (id : Word → Word)) (f := Prod.snd) (fun _ => rfl) (fun _ => rfl)
      RetainedPair.secondTime)
      (RetainedPair.reencode (fun p : TableRecord × Word => (writeTable p.1, p.2))
        (eb := (id : Word → Word)) (f := Prod.snd) (fun _ => rfl) (fun _ => rfl)
        RetainedPair.secondTime)
  have hreport := RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word))
    (polyTime_comp (polyTime_comp htable tableInputTime) hpayload) htail
  have hmandatory : polyTime itemEncoding optionalPair (fun p : Word × TableRecord × Word =>
      some (payload (p.1, writeList unary p.2.1.scope, writeList (writeList unary) p.2.1.rows), p.2.2)) :=
    polyTime_comp hreport (RetainedPair.reencode separatePair (eb := (id : Word → Word))
      (f := fun w => true :: w) (fun _ => rfl) (fun _ => rfl) RetainedPair.truePrefixTime)
  have hconditional := polyTime_comp (guardTime hcheck) (RetainedPair.runOptional hmandatory)
  have hfinal := polyTime_comp (polyTime_comp hentry hactivate) (RetainedPair.runOptional hconditional)
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ hfinal
  intro p
  unfold readOccurrence
  cases h : readTable p.2 with
  | none => simp [entry, activate, h, Function.comp_def, TimeModelSpec.optionalPair]
  | some x =>
    obtain ⟨T, tail⟩ := x
    cases hv : validScope k T.scope <;>
      simp [entry, activate, h, hv, Function.comp_def, TimeModelSpec.optionalPair]

def readKey (k : Nat) : Word → Word → Option (Word × Word) :=
  readOccurrence k keyPayload

def readRaw (k B : Nat) : Word → Word → Option (Word × Word) :=
  readOccurrence k (rawPayload k B)

theorem readKeyTime (k : Nat) :
    polyTime separatePair optionalPair (fun p : Word × Word => readKey k p.1 p.2) :=
  readOccurrenceTime k keyPayloadTime

theorem readRawTime (k B : Nat) :
    polyTime separatePair optionalPair (fun p : Word × Word => readRaw k B p.1 p.2) :=
  readOccurrenceTime k (rawPayloadTime k B)

theorem readKey_exact (k : Nat) (retained : List Nat) (T : TableRecord) (tail : Word)
    (horder : T.scope.Pairwise (· < ·)) (hk : T.scope.length ≤ k)
    (hind : ∀ i ∈ T.scope, i < retained.length) :
    readKey k (writeCounted (retained.map unary)) (writeTable T ++ tail) =
      some (writeTable (keyTable retained T), tail) := by
  have hr : readTable (writeTable T ++ tail) = some (T, tail) := readTable_exact.mpr rfl
  unfold readKey readOccurrence
  rw [hr]
  simp [validScope, hk, horder, keyPayload,
    collectFields_exact unary 0 retained T.scope hind, writeTable, keyTable]

private theorem filterPayload_written (k B : Nat) (caps rows : List (List Nat))
    (h : (separatePair (writeList (writeList unary) caps,
      writeList (writeList unary) rows)).length ≤ localBudget k B) :
    filterPayload k B (separatePair (writeList (writeList unary) caps,
      writeList (writeList unary) rows)) =
      writeList (writeList unary) (rows.filter (rowFits caps)) := by
  have hp := (FrameWordScans.separatePairCodec
    (separatePair (writeList (writeList unary) caps, writeList (writeList unary) rows))
    (writeList (writeList unary) caps) (writeList (writeList unary) rows)).mpr rfl
  have hc : readCounted (readCounted readUnary) (writeList (writeList unary) caps) =
      some (caps, []) := (readValueLists_exact _ _ _).mpr (List.append_nil _).symm
  have hr : readCounted (readCounted readUnary) (writeList (writeList unary) rows) =
      some (rows, []) := (readValueLists_exact _ _ _).mpr (List.append_nil _).symm
  simp [filterPayload, h, hp, hc, hr]

theorem readRaw_exact (k B : Nat) (caps : List (List Nat)) (T : TableRecord) (tail : Word)
    (horder : T.scope.Pairwise (· < ·)) (hk : T.scope.length ≤ k)
    (hind : ∀ i ∈ T.scope, i < caps.length)
    (hcap : ∀ cap ∈ caps, (writeList unary cap).length ≤ B)
    (hrows : (writeList (writeList unary) T.rows).length ≤ B) :
    readRaw k B (writeCounted (caps.map (writeList unary))) (writeTable T ++ tail) =
      some (writeTable (rawTable caps T), tail) := by
  let localCaps := T.scope.map (fun i => caps[i]?.getD [])
  have hmem : ∀ cap ∈ localCaps, (writeList unary cap).length ≤ B := by
    intro cap hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    rw [List.getElem?_eq_getElem (hind i hi), Option.getD_some]
    exact hcap _ (List.getElem_mem _)
  have hlen := writeList_length_le (writeList unary) localCaps B hmem
  have hc : localCaps.length ≤ k := by simpa [localCaps] using hk
  have hmul := Nat.mul_le_mul_right B hc
  have hcombined : (separatePair (writeList (writeList unary) localCaps,
      writeList (writeList unary) T.rows)).length ≤ localBudget k B := by
    rw [TopicsUA.CSP.separatePair_length]
    dsimp [localBudget]
    omega
  have hr : readTable (writeTable T ++ tail) = some (T, tail) := readTable_exact.mpr rfl
  unfold readRaw readOccurrence
  rw [hr]
  simp [validScope, horder, hk, rawPayload, collectFields_exact (writeList unary) [] caps T.scope hind,
    filterPayload_written k B localCaps T.rows hcombined, writeTable, rawTable, localCaps]

private theorem filterPayload_length (k B : Nat) :
    ∃ bound : Nat, ∀ input, (filterPayload k B input).length ≤ bound := by
  obtain ⟨size, hsize⟩ := FrameWordScans.encodedOutputSize (filterPayloadTime k B)
  refine ⟨size.eval (localBudget k B), ?_⟩
  intro input
  by_cases h : input.length ≤ localBudget k B
  · exact (hsize input).trans (FrameWordScans.polynomial_eval_mono size h)
  · simp [filterPayload, h]

theorem readKey_bound (k : Nat) :
    ∀ store input report tail, readKey k store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ (k + 2) * (store.length + input.length + 1) := by
  intro store input report tail h
  unfold readKey readOccurrence at h
  cases hr : readTable input with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨T, rest⟩ := p
    cases hv : validScope k T.scope
    · simp [hr, hv] at h
    · simp only [hr, Option.bind_eq_bind, Option.bind_some, hv, ite_true, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinput := congrArg List.length (readTable_exact.mp hr)
      simp only [writeTable, List.length_append] at hinput
      have hk : T.scope.length ≤ k := ((decide_eq_true_eq.mp hv) :
        T.scope.length ≤ k ∧ T.scope.Pairwise (· < ·)).1
      have hg := collectFields_length store T.scope
      have hm := Nat.mul_le_mul_right store.length hk
      have hs := Nat.mul_le_mul_left (k + 2) (show 1 ≤ store.length + input.length + 1 by omega)
      simp only [keyPayload, List.length_append]
      constructor
      · omega
      · calc
          _ ≤ (k + 1) + k * store.length + input.length := by omega
          _ ≤ (k + 2) * (store.length + input.length + 1) := by
            rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
            have hl := Nat.mul_le_mul_right store.length (show k ≤ k + 2 by omega)
            have hi := Nat.mul_le_mul_right input.length (show 1 ≤ k + 2 by omega)
            rw [Nat.one_mul] at hi
            omega

theorem readRaw_bound (k B : Nat) :
    ∃ c, ∀ store input report tail, readRaw k B store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1) := by
  obtain ⟨b, hb⟩ := filterPayload_length k B
  refine ⟨b + 1, ?_⟩
  intro store input report tail h
  unfold readRaw readOccurrence at h
  cases hr : readTable input with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨T, rest⟩ := p
    cases hv : validScope k T.scope
    · simp [hr, hv] at h
    · simp only [hr, Option.bind_eq_bind, Option.bind_some, hv, ite_true, Option.some.injEq,
        Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hinput := congrArg List.length (readTable_exact.mp hr)
      simp only [writeTable, List.length_append] at hinput
      have hlocal := hb (separatePair (collectFields (writeList unary T.scope, store),
        writeList (writeList unary) T.rows))
      simp only [rawPayload, List.length_append]
      constructor
      · omega
      · calc
          _ ≤ input.length + b := by omega
          _ ≤ (b + 1) * (store.length + input.length + 1) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
            omega

private theorem readReports_exact (readOne : Word → Word → Option (Word × Word))
    (store : Word) (render : TableRecord → TableRecord) (valid : TableRecord → Prop)
    (hread : ∀ T, valid T → ∀ tail,
      readOne store (writeTable T ++ tail) = some (writeTable (render T), tail))
    (tables : List TableRecord) (hvalid : ∀ T ∈ tables, valid T) (suffix : Word) :
    readList (readOne store) tables.length (tables.flatMap writeTable ++ suffix) =
      some ((tables.map render).map writeTable, suffix) := by
  induction tables with
  | nil => rfl
  | cons T tables ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList,
      List.map_cons, hread _ (hvalid _ (List.mem_cons_self ..)), Option.bind_eq_bind,
      Option.bind_some]
    rw [ih (fun U hU => hvalid U (List.mem_cons_of_mem T hU))]
    rfl

private theorem collectReports_exact (readOne : Word → Word → Option (Word × Word))
    (store : Word) (render : TableRecord → TableRecord) (valid : TableRecord → Prop)
    (hread : ∀ T, valid T → ∀ tail,
      readOne store (writeTable T ++ tail) = some (writeTable (render T), tail))
    (tables : List TableRecord) (hvalid : ∀ T ∈ tables, valid T) :
    TableScan.collect readOne (some (store, writeList writeTable tables)) =
      some (store, FrameWordScans.recordStream ((tables.map render).map writeTable)) := by
  have hcount : readUnary (writeList writeTable tables) =
      some (tables.length, tables.flatMap writeTable) := readUnary_exact.mpr rfl
  have hreports := readReports_exact readOne store render valid hread tables hvalid []
  rw [List.append_nil] at hreports
  simp only [TableScan.collect, Option.bind_eq_bind, Option.bind_some, hcount, hreports]

private def flattenReports (stream : Word) : Word :=
  QueryDispatch.strip (CountedRecords.flatten (QueryDispatch.strip (CountedRecords.dropEmpty stream)))

private theorem flattenReportsTime : polyTime id id flattenReports := by
  have hcounted : polyTime id id (QueryDispatch.strip ∘ CountedRecords.dropEmpty) :=
    FrameWordScans.polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime
  have hflat : polyTime id id (CountedRecords.flatten ∘ (QueryDispatch.strip ∘ CountedRecords.dropEmpty)) :=
    FrameWordScans.polyTime_comp hcounted CountedRecords.flattenTime
  exact FrameWordScans.polyTime_comp hflat QueryDispatch.stripTime

private theorem flattenReports_exact (tables : List TableRecord) :
    flattenReports (FrameWordScans.recordStream (tables.map writeTable)) =
      writeList writeTable tables := by
  have hne : ∀ T : TableRecord, writeTable T ≠ [] := by
    intro T
    simp [writeTable, writeList, unary]
  have hfilter : (tables.map writeTable).filter (fun report => !report.isEmpty) =
      tables.map writeTable := by
    apply List.filter_eq_self.mpr
    intro report hreport
    obtain ⟨T, _, rfl⟩ := List.mem_map.mp hreport
    simpa using hne T
  rw [flattenReports, CountedRecords.dropEmpty_recordStream, hfilter]
  change QueryDispatch.strip (CountedRecords.flatten
    (FrameWordScansSpec.writeCounted (tables.map writeTable))) = _
  rw [CountedRecords.flatten_writeCounted]
  simp [QueryDispatch.strip, RetainedPair.nextArgument, writeList, List.flatMap_def]

/-- Return the unmarked counted tables without the dictionary retained by the scan. -/
private def finishReports (reports : Option (Word × Word)) : Word :=
  (reports.map (fun p => flattenReports p.2)).getD []

private theorem finishReportsTime : polyTime optionalPair id finishReports := by
  have hflat : polyTime separatePair id (flattenReports ∘ (Prod.snd : Word × Word → Word)) :=
    FrameWordScans.polyTime_comp RetainedPair.secondTime flattenReportsTime
  have h := RetainedPair.runOptional hflat
  apply RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
    (fun p => by cases p <;> rfl) (fun _ => rfl) h

private theorem finishReports_exact (store : Word) (tables : List TableRecord) :
    finishReports (some (store, FrameWordScans.recordStream (tables.map writeTable))) =
      writeList writeTable tables :=
  flattenReports_exact tables

private abbrev Reader := Word → Word → Option (Word × Word)

private def scan (readOne : Reader) (p : Word × Word) : Word :=
  finishReports (TableScan.collect readOne (some p))

private theorem scanTime (readOne : Reader) (c : Nat)
    (htime : polyTime separatePair optionalPair (fun p : Word × Word => readOne p.1 p.2))
    (hbound : ∀ store input report tail, readOne store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1)) :
    polyTime separatePair id (scan readOne) := by
  have hcollect := TableScan.collectTypedTime readOne c hbound (TableScan.stepStateTime readOne htime)
  have h := polyTime_comp hcollect finishReportsTime
  have htag : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) RetainedPair.truePrefixTime
  have hscan := polyTime_comp htag h
  exact hscan

private def fieldEncoding (p : Word × (Word × Word)) : Word :=
  separatePair (p.1, separatePair p.2)

private def renderFields (key raw : Reader) (p : Word × (Word × Word)) : Word :=
  separatePair (scan key (p.2.1, p.1), scan raw (p.2.2, p.1))

private theorem selectDictionaryTime {f : Word × Word → Word}
    (hf : polyTime separatePair id f) :
    polyTime fieldEncoding separatePair (fun p => (f p.2, p.1)) := by
  have hread : polyTime fieldEncoding separatePair (fun p => (p.1, f p.2)) :=
    RetainedPair.mapRightEncoded false separatePair some (fun _ => rfl) hf
  exact polyTime_comp hread RetainedPair.swapTime

private theorem renderFieldsTime (key raw : Reader)
    (hkey : polyTime separatePair id (scan key))
    (hraw : polyTime separatePair id (scan raw)) :
    polyTime fieldEncoding id (renderFields key raw) := by
  have hleft := polyTime_comp (selectDictionaryTime (ScopeMask.pairFirst (id : Word → Word)
    (id : Word → Word))) hkey
  have hright := polyTime_comp (selectDictionaryTime RetainedPair.secondTime) hraw
  exact RetainedPair.reencode (eb := separatePair) id (fun _ => rfl) (fun _ => rfl)
    (RetainedPair.fanout (eb := (id : Word → Word)) (ec := (id : Word → Word)) hleft hright)

private def unpack (p : Word × Word) : Option (Word × (Word × Word)) :=
  (unpairWords p.1).map fun dictionaries => (p.2, dictionaries)

private def unpackedEncoding (p : Option (Word × (Word × Word))) : Word :=
  frameReply (p.map fieldEncoding)

private theorem unpackTime : polyTime separatePair unpackedEncoding unpack := by
  have hparse := polyTime_comp
    (RetainedPair.mapLeftEncoded TopicsUA.CSP.unpairWords_polyTime) RetainedPair.swapTime
  let promoteInput (p : Word × Option (Word × Word)) :=
    separatePair (p.1, frameReply (p.2.map separatePair))
  have hparsed : polyTime separatePair promoteInput
      (fun p : Word × Word => (p.2, unpairWords p.1)) := by
    refine RetainedPair.reencode id (fun _ => rfl) ?_ hparse
    intro p
    simp only [Function.comp_apply, id_eq]
    cases unpairWords p.1 <;> rfl
  have h := polyTime_comp hparsed (RetainedPair.promoteEncodedTime separatePair)
  refine RetainedPair.reencode id (fun _ => rfl) ?_ h
  intro p
  change unpackedEncoding (unpack p) =
    optionalPair ((unpairWords p.1).map fun q => (p.2, separatePair q))
  unfold unpack
  cases unpairWords p.1 <;> rfl

private def renderPacked (key raw : Reader) (p : Word × Word) : Word :=
  ((unpack p).map (renderFields key raw)).getD []

private theorem renderPackedTime (key raw : Reader)
    (hkey : polyTime separatePair id (scan key))
    (hraw : polyTime separatePair id (scan raw)) :
    polyTime separatePair id (renderPacked key raw) := by
  have h := RetainedPair.runOptional (renderFieldsTime key raw hkey hraw)
  have hrun : polyTime unpackedEncoding id
      (fun p => (p.map (renderFields key raw)).getD []) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun _ => rfl) h
  exact polyTime_comp unpackTime hrun

private def renderWord (key raw : Reader) (input : Word) : Word :=
  ((unpairWords input).map (renderPacked key raw)).getD []

private theorem renderWordTime (key raw : Reader)
    (hkey : polyTime separatePair id (scan key))
    (hraw : polyTime separatePair id (scan raw)) :
    polyTime id id (renderWord key raw) := by
  have h := RetainedPair.runOptional (renderPackedTime key raw hkey hraw)
  have hrun : polyTime optionalPair id (fun p => (p.map (renderPacked key raw)).getD []) :=
    RetainedPair.reencode id (fun p => by cases p <;> rfl) (fun _ => rfl) h
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime hrun

private theorem renderWord_arguments (key raw : Reader) (p : Word × Word × Word) :
    renderWord key raw (ClassPinRepinTableWordsSpec.arguments p) =
      renderFields key raw (p.2.2, p.1, p.2.1) := by
  rcases p with ⟨ambient, caps, tables⟩
  have houter : unpairWords (pairWords (pairWords ambient caps) tables) =
      some (pairWords ambient caps, tables) := (TopicsUA.CSP.unpairWords_exact _ _ _).mpr rfl
  have hinner : unpairWords (pairWords ambient caps) = some (ambient, caps) :=
    (TopicsUA.CSP.unpairWords_exact _ _ _).mpr rfl
  simp [renderWord, ClassPinRepinTableWordsSpec.arguments, renderPacked, unpack, houter, hinner]

/-- Render the key and raw occurrence streams of a repin. -/
def render (k budget : Nat) : Word → Word :=
  renderWord (readKey k) (readRaw k budget)

theorem renderTime (k budget : Nat) : polyTime id id (render k budget) := by
  obtain ⟨c, hc⟩ := readRaw_bound k budget
  exact renderWordTime (readKey k) (readRaw k budget)
    (scanTime (readKey k) (k + 2) (readKeyTime k) (readKey_bound k))
    (scanTime (readRaw k budget) c (readRawTime k budget) hc)

private theorem scan_exact (readOne : Reader) (store : Word) (transform : TableRecord → TableRecord)
    (tables : List TableRecord)
    (hread : ∀ T ∈ tables, ∀ tail, readOne store (writeTable T ++ tail) =
      some (writeTable (transform T), tail)) :
    scan readOne (store, writeList writeTable tables) = writeList writeTable (tables.map transform) := by
  rw [scan, collectReports_exact readOne store transform (· ∈ tables) hread tables (fun _ h => h)]
  exact finishReports_exact store (tables.map transform)

theorem render_exact (k budget : Nat) (retained : List Nat) (caps : List (List Nat))
    (tables : List TableRecord)
    (hcap : ∀ cap ∈ caps, (writeList unary cap).length ≤ budget)
    (htables : ∀ T ∈ tables, T.scope.Pairwise (· < ·) ∧ T.scope.length ≤ k ∧
      (∀ i ∈ T.scope, i < retained.length ∧ i < caps.length) ∧
      (writeList (writeList unary) T.rows).length ≤ budget) :
    render k budget (arguments (writeCounted (retained.map unary),
      writeCounted (caps.map (writeList unary)), writeList writeTable tables)) =
      separatePair (writeList writeTable (tables.map (keyTable retained)),
        writeList writeTable (tables.map (rawTable caps))) := by
  rw [render, renderWord_arguments, renderFields]
  have hkey := scan_exact (readKey k) (writeCounted (retained.map unary))
    (keyTable retained) tables (by
      intro T hT tail
      obtain ⟨horder, hk, hind, _⟩ := htables T hT
      exact readKey_exact k retained T tail horder hk (fun i hi => (hind i hi).1))
  have hraw := scan_exact (readRaw k budget) (writeCounted (caps.map (writeList unary)))
    (rawTable caps) tables (by
      intro T hT tail
      obtain ⟨horder, hk, hind, hrows⟩ := htables T hT
      exact readRaw_exact k budget caps T tail horder hk (fun i hi => (hind i hi).2) hcap hrows)
  exact congrArg₂ (fun a b => separatePair (a, b)) hkey hraw

theorem repinTableWords : RepinTableWords := by
  intro k budget
  refine ⟨render k budget, renderTime k budget, ?_⟩
  intro retained caps tables _ hcap htables
  exact render_exact k budget retained caps tables hcap htables

end TopicsUA.CSP.ClassPinPreparationWords.RepinTables
