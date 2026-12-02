import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ClassPinLabelSweepWords
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.ClassPinLabelSweepWords

open TimeModelSpec (Word unary polyTime separatePair pairWords unpairWords optionalPair)
open FrameEncoding
open FrameEncodingSpec (TableRecord writeList writeTable)
open FrameWordScans (polyTime_comp recordStream)
open FrameWordScansSpec (emit writeCounted)
open ClassPinLabelSweepWordsSpec

set_option backward.isDefEq.respectTransparency false

section Scan

open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameEncodingSpec (TableRecord writeList writeTable readTable)
open TimeModelSpec (Word unary readUnary readList polyTime separatePair optionalPair)

open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readTable_exact readValues_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private truePrefixTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

private def reportRead (split : Word → Option (Word × Word))
    (report : Word × Word → Word) (store unread : Word) : Option (Word × Word) :=
  (split unread).map fun (item, tail) => (report (store, item), tail)

private theorem reportReadTime {split : Word → Option (Word × Word)}
    {report : Word × Word → Word} (hsplit : polyTime id optionalPair split)
    (hreport : polyTime separatePair id report) :
    polyTime separatePair optionalPair (fun p : Word × Word => reportRead split report p.1 p.2) := by
  have hread := RetainedPair.mapRightEncoded false (id : Word → Word) some (fun _ => rfl) hsplit
  let input (p : Word × Word × Word) := separatePair (p.1, separatePair p.2)
  have hpromote : polyTime RetainedPair.spliceEncoding optionalPair
      (fun p : Word × Option (Word × Word) => p.2.map fun value => (p.1, separatePair value)) :=
    RetainedPair.promoteOptionalTime
  have hp : polyTime separatePair
      (fun p : Option (Word × Word × Word) => (p.map fun a => true :: input a).getD [])
      (fun p : Word × Word => (split p.2).map fun a => (p.1, a)) := by
    have htyped : polyTime separatePair RetainedPair.spliceEncoding
        (fun p : Word × Word => (p.1, split p.2)) :=
      RetainedPair.reencode (id : Word × Word → Word × Word) (eb := separatePair)
        (fun _ => rfl) (fun _ => rfl) hread
    refine RetainedPair.reencode (id : Word × Word → Word × Word) (eb := optionalPair)
      (fun _ => rfl) ?_ (polyTime_comp htyped hpromote)
    intro p
    cases hs : split p.2 <;> simp [hs, Function.comp_apply] <;> rfl
  have hstore : polyTime input id (Prod.fst : Word × Word × Word → Word) :=
    ScopeMask.pairFirst id separatePair
  have hrest : polyTime input separatePair (Prod.snd : Word × Word × Word → Word × Word) :=
    ScopeMask.pairSecond id separatePair
  have hitem : polyTime input id (fun p : Word × Word × Word => p.2.1) :=
    polyTime_comp hrest (ScopeMask.pairFirst id id)
  have htail : polyTime input id (fun p : Word × Word × Word => p.2.2) :=
    polyTime_comp hrest RetainedPair.secondTime
  have hfinish := RetainedPair.fanout
    (polyTime_comp (RetainedPair.fanout hstore hitem) hreport) htail
  have h := polyTime_comp hp (RetainedPair.mapOptionalTime hfinish)
  refine RetainedPair.reencode (id : Word × Word → Word × Word)
    (fun _ => rfl) ?_ h
  intro p
  cases hsplit' : split p.2 <;> simp [reportRead, hsplit'] <;> rfl

private def scan (split : Word → Option (Word × Word)) (report : Word × Word → Word)
    (p : Word × Word) : Word :=
  ((TableScan.collect (reportRead split report) (some p)).map Prod.snd).getD []

private theorem scanTime (split : Word → Option (Word × Word))
    (report : Word × Word → Word) (width : Nat)
    (hsplit : polyTime id optionalPair split)
    (hreport : polyTime separatePair id report)
    (hsuffix : ∀ input item tail, split input = some (item, tail) → tail.length ≤ input.length)
    (hwidth : ∀ p, (report p).length ≤ width) :
    polyTime separatePair id (scan split report) := by
  have hbound store input reportWord tail
      (h : reportRead split report store input = some (reportWord, tail)) :
      tail.length ≤ input.length ∧ reportWord.length ≤ width * (store.length + input.length + 1) := by
    obtain ⟨⟨item, rest⟩, hsplit', hinj⟩ := Option.map_eq_some_iff.mp h
    have hinj : (report (store, item), rest) = (reportWord, tail) := hinj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hinj
    exact ⟨hsuffix input item rest hsplit', (hwidth _).trans (by
      conv_lhs => rw [← Nat.mul_one width]
      exact Nat.mul_le_mul_left width (by omega))⟩
  have hinit : polyTime separatePair optionalPair (some : Word × Word → Option (Word × Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) truePrefixTime
  have hcollect := TableScan.collectTypedTime (reportRead split report) width hbound
    (TableScan.stepStateTime _ (reportReadTime hsplit hreport))
  have hout : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    RetainedPair.reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl) (RetainedPair.runOptional RetainedPair.secondTime)
  exact polyTime_comp (polyTime_comp hinit hcollect) hout

private theorem scan_exact {X : Type*} (split : Word → Option (Word × Word))
    (report : Word × Word → Word) (write : X → Word) {item : X → Word}
    (hsplit : ∀ x tail, split (write x ++ tail) = some (item x, tail))
    (store : Word) (xs : List X) :
    scan split report (store, writeList write xs) =
      recordStream (xs.map fun x => report (store, item x)) := by
  have hread (xs : List X) (tail : Word) :
      readList (reportRead split report store) xs.length (xs.flatMap write ++ tail) =
        some (xs.map (fun x => report (store, item x)), tail) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.map_cons, List.append_assoc, readList]
      rw [show reportRead split report store (write x ++ (xs.flatMap write ++ tail)) =
        some (report (store, item x), xs.flatMap write ++ tail) by
        simp [reportRead, hsplit]]
      simp [ih, Option.bind_eq_bind]
  have hn : readUnary (writeList write xs) = some (xs.length, xs.flatMap write) :=
    readUnary_exact.mpr rfl
  have hs := hread xs []
  simp only [List.append_nil] at hs
  simp [scan, TableScan.collect, hn, hs]

private theorem scan_shape (split : Word → Option (Word × Word))
    (report : Word × Word → Word) (width : Nat) (hwidth : ∀ p, (report p).length ≤ width)
    (p : Word × Word) :
    scan split report p = [] ∨
      ∃ records : List Word, scan split report p = recordStream records ∧
        records.length ≤ p.2.length ∧ ∀ r ∈ records, r.length ≤ width := by
  have hread (store input : Word) (n : Nat) (records : List Word) (tail : Word)
      (h : readList (reportRead split report store) n input = some (records, tail)) :
      records.length = n ∧ ∀ r ∈ records, r.length ≤ width := by
    induction n generalizing input records tail with
    | zero =>
      cases h
      simp
    | succ n ih =>
      change ((reportRead split report store input).bind fun a =>
        (readList (reportRead split report store) n a.2).bind fun b =>
        some (a.1 :: b.1, b.2)) = some (records, tail) at h
      obtain ⟨⟨r, rest⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨rs, ending⟩, hrs, he⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      obtain ⟨hn, hw⟩ := ih rest rs ending hrs
      obtain ⟨⟨item, _⟩, _, hr'⟩ := Option.map_eq_some_iff.mp hr
      have hrw : r.length ≤ width := (Prod.mk.inj hr').1 ▸ hwidth (store, item)
      exact ⟨by simp [hn], fun w hw' => (List.mem_cons.mp hw').elim
        (fun he' => he' ▸ hrw) (hw w)⟩
  obtain ⟨store, input⟩ := p
  cases hparse : readUnary input with
  | none => exact Or.inl (by simp [scan, TableScan.collect, hparse])
  | some parsed =>
    obtain ⟨n, rest⟩ := parsed
    cases hrecords : readList (reportRead split report store) n rest with
    | none => exact Or.inl (by simp [scan, TableScan.collect, hparse, hrecords])
    | some p =>
      obtain ⟨records, tail⟩ := p
      cases tail with
      | cons b tail => exact Or.inl (by simp [scan, TableScan.collect, hparse, hrecords])
      | nil =>
        right
        obtain ⟨hn, hw⟩ := hread store rest n records [] hrecords
        have hlen : n ≤ input.length := by
          rw [readUnary_exact.mp hparse]
          simp [unary]
        exact ⟨records, by simp [scan, TableScan.collect, hparse, hrecords], hn ▸ hlen, hw⟩

private def ordinalSplit (input : Word) : Option (Word × Word) :=
  reportRead (fun w => TablePrefix.splitScope (unary 1 ++ w))
    (DomainHeader.unaryPrefix ∘ Prod.fst) input input

private theorem ordinalSplitTime : polyTime id optionalPair ordinalSplit := by
  have hsplit := polyTime_comp (prependTime (unary 1)) TablePrefix.splitScopeTime
  have hreport := polyTime_comp (ScopeMask.pairFirst id id) DomainHeader.unaryPrefixTime
  exact polyTime_comp RetainedPair.duplicateTime (reportReadTime hsplit hreport)

private theorem ordinalSplit_exact (i : Nat) (tail : Word) :
    ordinalSplit (unary i ++ tail) = some (unary i, tail) := by
  have hread : FrameEncodingSpec.readCounted readUnary (unary 1 ++ (unary i ++ tail)) =
      some ([i], tail) := (readValues_exact [i] _ tail).mpr (by simp [writeList])
  have hhead : readUnary (unary i ++ tail) = some (i, tail) := readUnary_exact.mpr rfl
  simp [ordinalSplit, reportRead, TablePrefix.splitScope, hread, DomainHeader.unaryPrefix,
    Function.comp_def, hhead]

private theorem ordinalSplit_tail (input item tail : Word)
    (h : ordinalSplit input = some (item, tail)) : tail.length ≤ input.length := by
  obtain ⟨⟨front, rest⟩, hsplit, hinj⟩ := Option.map_eq_some_iff.mp h
  have htail : rest = tail := (Prod.mk.inj hinj).2
  unfold TablePrefix.splitScope at hsplit
  obtain ⟨⟨xs, finish⟩, hread, heq⟩ := Option.map_eq_some_iff.mp hsplit
  have hfinish : finish = rest := (Prod.mk.inj heq).2
  have hr : readUnary (unary 1 ++ input) = some (1, input) := readUnary_exact.mpr rfl
  have hparse : (readUnary input).map (fun p => ([p.1], p.2)) = some (xs, finish) := by
    simpa [FrameEncodingSpec.readCounted, readList, hr, Option.bind_eq_bind, Option.map_eq_bind]
      using hread
  obtain ⟨⟨i, ending⟩, hending, hmatch⟩ := Option.map_eq_some_iff.mp hparse
  have he : ending = finish := (Prod.mk.inj hmatch).2
  rw [← htail, ← hfinish, ← he, readUnary_exact.mp hending, List.length_append]
  exact Nat.le_add_left _ _

private theorem tableSplit_exact (T : TableRecord) (tail : Word) :
    TablePrefix.split (writeTable T ++ tail) = some (writeTable T, tail) := by
  have h : readTable (writeTable T ++ tail) = some (T, tail) := readTable_exact.mpr rfl
  simp [TablePrefix.split, h]

private theorem tableSplit_tail (input item tail : Word)
    (h : TablePrefix.split input = some (item, tail)) : tail.length ≤ input.length := by
  obtain ⟨⟨T, rest⟩, hparse, he⟩ := Option.map_eq_some_iff.mp h
  have ht : rest = tail := (Prod.mk.inj he).2
  rw [← ht, readTable_exact.mp hparse, List.length_append]
  exact Nat.le_add_left _ _

end Scan

/-- Reject missing or oversized labels before keeping them as scan reports. -/
def present (width : Nat) (w : Word) : Word :=
  if w.length ≤ width ∧ w.headD false = true then w else []

theorem presentTime (width : Nat) : polyTime id id (present width) := by
  apply ControlSummary.boundedLookup width _ []
  · intro input h
    simp [present, Nat.not_le.mpr h]
  · intro _
    exact Or.inr rfl

theorem present_length (width : Nat) (w : Word) : (present width w).length ≤ width := by
  unfold present
  split
  · rename_i h
    exact h.1
  · simp

theorem present_canonical {Label : Type} {width : Nat} {encode : Option Label → Word}
    (h : LabelEncoding width encode) (l : Option Label) :
    present width (encode l) = (l.map fun label => encode (some label)).getD [] := by
  cases l with
  | none => simp [present, h.2.1]
  | some label =>
    exact ite_eq_left ⟨(h.2.2 label).2, (h.2.2 label).1⟩

private def firstLookupInput (input : Word) : Word × Word :=
  (unary 0, QueryDispatch.strip (CountedRecords.dropEmpty input))

/-- Read ordinal zero after removing empty reports, preserving their original order. -/
def firstPresent (stream : Word) : Word :=
  QueryDispatch.strip (IndexedDomains.lookup (firstLookupInput stream))

theorem firstPresentTime : polyTime id id firstPresent := by
  have hconst : polyTime (id : Word → Word) id (fun _ : Word => unary 0) := by
    apply ControlSummary.boundedLookup 0 _ (unary 0)
    · intro _ _
      rfl
    · intro _
      exact Or.inl (by simp [TimeModelSpec.unary])
  have hstream := polyTime_comp CountedRecords.dropEmptyTime QueryDispatch.stripTime
  have hinput : polyTime id separatePair firstLookupInput :=
    RetainedPair.fanout (eb := (id : Word → Word)) (ec := id) hconst hstream
  have hlookup := polyTime_comp hinput IndexedDomains.lookupTime
  exact polyTime_comp hlookup QueryDispatch.stripTime

theorem firstPresent_recordStream (reports : List Word) :
    firstPresent (recordStream reports) =
      ((reports.filter fun report => !report.isEmpty).head?).getD [] := by
  rw [firstPresent, firstLookupInput, CountedRecords.dropEmpty_recordStream]
  change QueryDispatch.strip (IndexedDomains.lookup
    (unary 0, writeCounted (reports.filter fun report => !report.isEmpty))) = _
  rw [IndexedDomains.lookup_exact, ← List.head?_eq_getElem?]
  cases (reports.filter fun report => !report.isEmpty).head? <;> rfl

@[simp] theorem firstPresent_empty : firstPresent [] = [] := by
  simpa [recordStream] using firstPresent_recordStream []

theorem firstPresent_length {width : Nat} (reports : List Word)
    (h : ∀ w ∈ reports, w.length ≤ width) :
    (firstPresent (recordStream reports)).length ≤ width := by
  rw [firstPresent_recordStream]
  cases he : (reports.filter fun report => !report.isEmpty).head? with
  | none => simp
  | some w => exact h w (List.mem_of_mem_filter (List.mem_of_head? he))

theorem firstPresent_cons_empty (reports : List Word) :
    firstPresent (recordStream ([] :: reports)) = firstPresent (recordStream reports) := by
  simp [firstPresent_recordStream]

theorem firstPresent_cons_present {w : Word} (hw : w ≠ []) (reports : List Word) :
    firstPresent (recordStream (w :: reports)) = w := by
  simp [firstPresent_recordStream, hw]

theorem firstPresent_map {Index Label : Type} {width : Nat} {encode : Option Label → Word}
    (h : LabelEncoding width encode) (xs : List Index) (f : Index → Option Label) :
    firstPresent (recordStream (xs.map fun x => present width (encode (f x)))) =
      present width (encode (xs.findSome? f)) := by
  induction xs with
  | nil => simp [firstPresent_recordStream, present_canonical h]
  | cons x xs ih =>
    cases hx : f x with
    | none =>
      simp only [List.map_cons, List.findSome?_cons, hx]
      rw [show present width (encode none) = [] from present_canonical h none,
        firstPresent_cons_empty]
      exact ih
    | some label =>
      simp only [List.map_cons, List.findSome?_cons, hx]
      apply firstPresent_cons_present
      rw [present_canonical h]
      intro he
      have he' : encode (some label) = [] := he
      simpa [he'] using (h.2.2 label).1

/-- A destination report is a valid present label or the one-bit absence marker. -/
def finishLabel (width : Nat) (w : Word) : Word :=
  ControlSummary.replyOr (if width = 0 then [] else [false]) (present width w)

theorem finishLabelTime (width : Nat) : polyTime id id (finishLabel width) :=
  polyTime_comp (presentTime width) (ControlSummary.replyOr_polyTime _)

theorem finishLabel_length (width : Nat) (w : Word) : (finishLabel width w).length ≤ width := by
  unfold finishLabel ControlSummary.replyOr
  split
  · by_cases h : width = 0
    · simp [h]
    · simpa [h] using Nat.one_le_iff_ne_zero.mpr h
  · exact present_length width w

theorem finishLabel_canonical {Label : Type} {width : Nat} {encode : Option Label → Word}
    (h : LabelEncoding width encode) (l : Option Label) :
    finishLabel width (present width (encode l)) = encode l := by
  have hn : width ≠ 0 := Nat.ne_of_gt h.1
  cases l with
  | none => simp [finishLabel, ControlSummary.replyOr, present, hn, h.2.1]
  | some label =>
    have hp : present width (encode (some label)) = encode (some label) :=
      present_canonical h (some label)
    have hne : encode (some label) ≠ [] := by
      intro he
      simpa [he] using (h.2.2 label).1
    simp [finishLabel, hp, ControlSummary.replyOr, hne]

private theorem wordPairTime {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → β} {g : α → γ} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (fun p : β × γ => separatePair (eb p.1, ec p.2)) (fun a => (f a, g a)) :=
  RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl) (RetainedPair.fanout hf hg)

private theorem packTime {α : Type} {ea : α → Word} {f g : α → Word}
    (hf : polyTime ea id f) (hg : polyTime ea id g) :
    polyTime ea id (fun p => pairWords (f p) (g p)) :=
  polyTime_comp (wordPairTime hf hg) TopicsUA.CSP.pairWords_polyTime

private def unpack (w : Word) : Word × Word :=
  (unpairWords w).getD ([], [])

private theorem unpackTime : polyTime id separatePair unpack := by
  have h := polyTime_comp QueryDispatch.stripTime
    (ControlSummary.replyOr_polyTime (separatePair ([], [])))
  have h' : polyTime optionalPair separatePair
      (fun x : Option (Word × Word) => x.getD ([], [])) := by
    apply RetainedPair.reencode optionalPair (fun _ => rfl) ?_ h
    intro p
    cases p with
    | none => rfl
    | some p =>
      obtain ⟨a, b⟩ := p
      cases a <;> rfl
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime h'

@[simp] private theorem unpack_pair (a b : Word) : unpack (pairWords a b) = (a, b) := by
  simp [unpack, TopicsUA.CSP.unpairWords_pair]

private theorem wordFstTime : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
  ScopeMask.pairFirst id id

private theorem wordSndTime : polyTime separatePair id (Prod.snd : Word × Word → Word) :=
  ScopeMask.pairSecond id id

private def oldLabel (p : Word × Word) : Word :=
  ControlSummary.replyOr [false] (QueryDispatch.strip (IndexedDomains.lookup p))

private theorem oldLabelTime : polyTime separatePair id oldLabel := by
  have hlookup := polyTime_comp IndexedDomains.lookupTime QueryDispatch.stripTime
  have hdefault := polyTime_comp hlookup (ControlSummary.replyOr_polyTime [false])
  exact hdefault

private theorem oldLabel_exact {Label : Type} {width : Nat} {encode : Option Label → Word}
    (hen : LabelEncoding width encode) (old : List (Option Label)) (i : Nat) :
    oldLabel (unary i, writeCounted (old.map encode)) = encode (old[i]?).join := by
  rw [oldLabel, IndexedDomains.lookup_exact, List.getElem?_map]
  cases h : old[i]? with
  | none => simp [hen.2.1, QueryDispatch.strip, RetainedPair.nextArgument,
      FrameWordScansSpec.reply, ControlSummary.replyOr]
  | some x =>
    have ne : encode x ≠ [] := by
      cases x with
      | none => simp [hen.2.1]
      | some label =>
        intro hnil
        simpa [hnil] using (hen.2.2 label).1
    simp [QueryDispatch.strip, RetainedPair.nextArgument, FrameWordScansSpec.reply,
      ControlSummary.replyOr, List.isEmpty_iff, ne]

private def tableArgument (p : Word × Word) : EdgeArgument :=
  let a := unpack p.1
  let b := unpack a.2
  (a.1, b.1, b.2, p.2)

private theorem tableArgumentTime : polyTime separatePair edgeInput tableArgument := by
  have ha := polyTime_comp wordFstTime unpackTime
  have hb := polyTime_comp (polyTime_comp ha wordSndTime) unpackTime
  exact wordPairTime (polyTime_comp ha wordFstTime)
    (wordPairTime (polyTime_comp hb wordFstTime)
      (wordPairTime (polyTime_comp hb wordSndTime) wordSndTime))

private def tableReport (width : Nat) (edge : EdgeArgument → Word) (p : Word × Word) : Word :=
  present width (edge (tableArgument p))

private theorem tableReportTime (width : Nat) {edge : EdgeArgument → Word}
    (hedge : polyTime edgeInput id edge) :
    polyTime separatePair id (tableReport width edge) := by
  have hcall := polyTime_comp tableArgumentTime hedge
  have hreport := polyTime_comp hcall (presentTime width)
  exact hreport

/-- Scan the original occurrences for a fixed source and destination. -/
private def sourceScanInput (p : Word × Word) : Word × Word :=
  let a := unpack p.1
  let b := unpack a.2
  (pairWords p.2 (pairWords a.1 (oldLabel (p.2, b.2))), b.1)

private theorem sourceScanInputTime : polyTime separatePair separatePair sourceScanInput := by
  have ha := polyTime_comp wordFstTime unpackTime
  have hb := polyTime_comp (polyTime_comp ha wordSndTime) unpackTime
  have hl := polyTime_comp (wordPairTime wordSndTime (polyTime_comp hb wordSndTime)) oldLabelTime
  exact wordPairTime (packTime wordSndTime (packTime (polyTime_comp ha wordFstTime) hl))
    (polyTime_comp hb wordFstTime)

private def sourceReport (width : Nat) (edge : EdgeArgument → Word) (p : Word × Word) : Word :=
  firstPresent (scan TablePrefix.split (tableReport width edge) (sourceScanInput p))

private theorem sourceReportTime (width : Nat) {edge : EdgeArgument → Word}
    (hedge : polyTime edgeInput id edge) :
    polyTime separatePair id (sourceReport width edge) := by
  have hscan := scanTime TablePrefix.split (tableReport width edge) width
    TablePrefix.splitTime (tableReportTime width hedge) tableSplit_tail
    (fun p => present_length width (edge (tableArgument p)))
  have hinput := polyTime_comp sourceScanInputTime hscan
  have hfirst := polyTime_comp hinput firstPresentTime
  exact hfirst

private theorem sourceReport_length (width : Nat) (edge : EdgeArgument → Word) (p : Word × Word) :
    (sourceReport width edge p).length ≤ width := by
  unfold sourceReport
  rcases scan_shape TablePrefix.split (tableReport width edge) width
    (fun p => present_length width (edge (tableArgument p))) (sourceScanInput p) with
    he | ⟨records, he, _, hsize⟩
  · simp [he]
  · rw [he]
    exact firstPresent_length records hsize

private def destinationScanInput (p : Word × Word) : Word × Word :=
  let a := unpack p.1
  (pairWords p.2 a.2, a.1)

private theorem destinationScanInputTime : polyTime separatePair separatePair destinationScanInput := by
  have ha := polyTime_comp wordFstTime unpackTime
  exact wordPairTime (packTime wordSndTime (polyTime_comp ha wordSndTime))
    (polyTime_comp ha wordFstTime)

private def destinationReports (width : Nat) (edge : EdgeArgument → Word) (p : Word × Word) : Word :=
  let old := (unpack (unpack p.1).2).2
  pairWords (present width (oldLabel (p.2, old))) [] ++
    scan ordinalSplit (sourceReport width edge) (destinationScanInput p)

/-- Place the old destination record before all newly computed reports. -/
private theorem destinationReportsTime (width : Nat) {edge : EdgeArgument → Word}
    (hedge : polyTime edgeInput id edge) :
    polyTime separatePair id (destinationReports width edge) := by
  have ha := polyTime_comp wordFstTime unpackTime
  have hb := polyTime_comp (polyTime_comp ha wordSndTime) unpackTime
  have hl := polyTime_comp (wordPairTime wordSndTime (polyTime_comp hb wordSndTime)) oldLabelTime
  have hfirst := polyTime_comp (polyTime_comp hl (presentTime width)) RetainedPair.frameReportTime
  have hrest := polyTime_comp destinationScanInputTime
    (scanTime ordinalSplit (sourceReport width edge) width ordinalSplitTime
      (sourceReportTime width hedge) ordinalSplit_tail (sourceReport_length width edge))
  exact polyTime_comp (wordPairTime hfirst hrest) RetainedPair.concatTime

private def destinationReport (width : Nat) (edge : EdgeArgument → Word) : Word × Word → Word :=
  finishLabel width ∘ (firstPresent ∘ destinationReports width edge)

private theorem destinationReportTime (width : Nat) {edge : EdgeArgument → Word}
    (hedge : polyTime edgeInput id edge) :
    polyTime separatePair id (destinationReport width edge) := by
  have hfirst : polyTime separatePair id (firstPresent ∘ destinationReports width edge) :=
    polyTime_comp (destinationReportsTime (edge := edge) width hedge) firstPresentTime
  have hfinish := polyTime_comp hfirst (finishLabelTime width)
  exact hfinish

private theorem destinationReport_length (width : Nat) (edge : EdgeArgument → Word)
    (p : Word × Word) : (destinationReport width edge p).length ≤ width := by
  unfold destinationReport
  simp only [Function.comp_apply]
  exact finishLabel_length width _

private def sweepInput (p : Context) : Word × Word :=
  (pairWords p.1 (pairWords p.2.1 p.2.2), p.1)

private theorem sweepInputTime : polyTime contextInput separatePair sweepInput := by
  have h₁ := ScopeMask.pairFirst (id : Word → Word) separatePair
  have h₂ := ScopeMask.pairSecond (id : Word → Word) separatePair
  exact wordPairTime (packTime h₁ (polyTime_comp h₂ TopicsUA.CSP.pairWords_polyTime)) h₁

private def counted (input : Word) : Word := QueryDispatch.strip (emit input)

private theorem countedTime : polyTime id id counted :=
  polyTime_comp (RetainedPair.forget FrameWordScans.emitTime) QueryDispatch.stripTime

open private readStream from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans in
open private stream_roundTrip from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding in
open private recordStream_length_ge from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans in
private theorem counted_recordStream (xs : List Word) :
    counted (recordStream xs) = writeCounted xs := by
  have h := stream_roundTrip xs (recordStream xs).length (recordStream_length_ge xs)
  simp [counted, emit, h, FrameWordScansSpec.reply, QueryDispatch.strip, RetainedPair.nextArgument]

/-- Run one complete sweep, with the old label vector copied into the
immutable scan store. -/
def sweep (width : Nat) (edge : EdgeArgument → Word) (p : Context) : Word :=
  counted (scan ordinalSplit (destinationReport width edge) (sweepInput p))

theorem sweepTime (width : Nat) {edge : EdgeArgument → Word}
    (hedge : polyTime edgeInput id edge) : polyTime contextInput id (sweep width edge) := by
  have hscan := scanTime ordinalSplit (destinationReport width edge) width ordinalSplitTime
    (destinationReportTime width hedge) ordinalSplit_tail (destinationReport_length width edge)
  have hinput := polyTime_comp sweepInputTime hscan
  have hcounted := polyTime_comp hinput countedTime
  exact hcounted

private theorem writeCounted_length (width : Nat) (records : List Word)
    (h : ∀ r ∈ records, r.length ≤ width) :
    (writeCounted records).length ≤ (2 * width + 2) * records.length + 1 := by
  simp only [writeCounted, unary, List.length_append, List.length_replicate, List.length_singleton]
  have hstream : (recordStream records).length ≤ (2 * width + 1) * records.length := by
    induction records with
    | nil => simp [recordStream]
    | cons r rs ih =>
      have hr := h r (by simp)
      have hrs := ih (fun w hw => h w (List.mem_cons_of_mem r hw))
      simp only [recordStream, List.flatMap_cons, List.length_append, List.length_cons,
        TopicsUA.CSP.pairWords_length, List.length_nil, Nat.add_zero, Nat.mul_succ] at *
      omega
  change records.length + 1 + (recordStream records).length ≤ _
  rw [show 2 * width + 2 = (2 * width + 1) + 1 by omega, Nat.add_mul]
  omega

theorem sweep_length (width : Nat) (edge : EdgeArgument → Word) (p : Context) :
    (sweep width edge p).length ≤ (2 * width + 2) * p.1.length + 1 := by
  unfold sweep
  rcases scan_shape ordinalSplit (destinationReport width edge) width
    (destinationReport_length width edge) (sweepInput p) with he | ⟨records, he, hlen, hwidth⟩
  · rw [he, ← show recordStream [] = [] from rfl, counted_recordStream]
    simp [writeCounted, unary]
  · rw [he, counted_recordStream]
    exact (writeCounted_length width records hwidth).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hlen) 1)

section Exact

variable {Label : Type} {width : Nat} {edge : EdgeArgument → Word}
variable {encode : Option Label → Word} {transport : Transport Label}
variable {n : Nat} {tables : List TableRecord}

private theorem sourceReport_exact (hen : LabelEncoding width encode)
    (hedge : ∀ src < n, ∀ dst < n, ∀ T ∈ tables, ∀ l : Option Label,
      edge (unary src, unary dst, encode l, writeTable T) = encode (transport src dst l T))
    (old : List (Option Label)) {src dst : Nat} (hs : src < n) (hd : dst < n) :
    sourceReport width edge
      (pairWords (unary dst) (pairWords (writeList writeTable tables)
        (writeCounted (old.map encode))), unary src) =
      present width (encode (tables.findSome? (transport src dst (old[src]?).join))) := by
  unfold sourceReport sourceScanInput
  simp only [unpack_pair, oldLabel_exact hen]
  rw [scan_exact TablePrefix.split (tableReport width edge) writeTable tableSplit_exact]
  rw [List.map_congr_left
    (show ∀ T ∈ tables, tableReport width edge
        (pairWords (unary src) (pairWords (unary dst) (encode (old[src]?).join)), writeTable T) =
          present width (encode (transport src dst (old[src]?).join T)) by
      intro T hT
      simp [tableReport, tableArgument, hedge src hs dst hd T hT])]
  exact firstPresent_map hen tables _

private theorem destinationReport_exact (hen : LabelEncoding width encode)
    (hedge : ∀ src < n, ∀ dst < n, ∀ T ∈ tables, ∀ l : Option Label,
      edge (unary src, unary dst, encode l, writeTable T) = encode (transport src dst l T))
    (old : List (Option Label)) {dst : Nat} (hd : dst < n) :
    destinationReport width edge
      (pairWords (writeList unary (List.range n))
        (pairWords (writeList writeTable tables) (writeCounted (old.map encode))), unary dst) =
      encode ((old[dst]?).join.orElse fun _ =>
        (List.range n).findSome? fun src => tables.findSome? (transport src dst (old[src]?).join)) := by
  unfold destinationReport destinationReports destinationScanInput
  simp only [Function.comp_apply, unpack_pair, oldLabel_exact hen]
  rw [scan_exact ordinalSplit (sourceReport width edge) unary ordinalSplit_exact]
  let fromSource (src : Nat) := tables.findSome? (transport src dst (old[src]?).join)
  rw [List.map_congr_left
    (show ∀ src ∈ List.range n, sourceReport width edge
        (pairWords (unary dst) (pairWords (writeList writeTable tables)
          (writeCounted (old.map encode))), unary src) =
          present width (encode (fromSource src)) by
      intro src hs
      exact sourceReport_exact hen hedge old (List.mem_range.mp hs) hd)]
  let candidates := (old[dst]?).join :: (List.range n).map fromSource
  have hstream :
      pairWords (present width (encode (old[dst]?).join)) [] ++
          recordStream ((List.range n).map (fun src => present width (encode (fromSource src)))) =
        recordStream (candidates.map (fun l => present width (encode l))) := by
    simp [candidates, recordStream, List.map_map, Function.comp_def]
  rw [hstream, firstPresent_map hen, finishLabel_canonical hen]
  cases h : (old[dst]?).join <;> simp [candidates, h, List.findSome?_map, fromSource, Function.comp_def]

end Exact

theorem sweep_exact (width : Nat) (edge : EdgeArgument → Word)
    {Label : Type} (encode : Option Label → Word) (transport : Transport Label)
    (hen : LabelEncoding width encode) (n : Nat) (tables : List TableRecord)
    (hedge : ∀ src < n, ∀ dst < n, ∀ T ∈ tables, ∀ l : Option Label,
      edge (unary src, unary dst, encode l, writeTable T) = encode (transport src dst l T))
    (old : List (Option Label)) :
    sweep width edge (canonicalContext encode n tables old) =
      writeCounted ((round transport n tables old).map encode) := by
  unfold sweep canonicalContext sweepInput
  simp only [scan_exact ordinalSplit (destinationReport width edge) unary ordinalSplit_exact,
    counted_recordStream]
  unfold round
  rw [List.map_map]
  apply congrArg writeCounted
  apply List.map_congr_left
  intro dst hd
  exact destinationReport_exact hen hedge old (List.mem_range.mp hd)



private def advance (width : Nat) (edge : EdgeArgument → Word) (p : Context) : Context :=
  (p.1, p.2.1, sweep width edge p)

private theorem advanceTime (width : Nat) {edge : EdgeArgument → Word}
    (hedge : polyTime edgeInput id edge) :
    polyTime contextInput contextInput (advance width edge) := by
  have hord : polyTime contextInput id (fun p : Context => p.1) :=
    ScopeMask.pairFirst id separatePair
  have hrest : polyTime contextInput separatePair (fun p : Context => p.2) :=
    ScopeMask.pairSecond id separatePair
  have ht : polyTime contextInput id (fun p : Context => p.2.1) :=
    FrameWordScans.polyTime_comp hrest (ScopeMask.pairFirst id id)
  have h := RetainedPair.fanout hord (RetainedPair.fanout ht (sweepTime width hedge))
  exact RetainedPair.reencode (id : Context → Context) (eb := separatePair)
    (f := fun p => (p.1, separatePair (p.2.1, sweep width edge p)))
    (fun _ => rfl) (fun _ => rfl) h

private theorem contextInput_length (p : Context) :
    (contextInput p).length = 2 * p.1.length + 2 * p.2.1.length + p.2.2.length + 2 := by
  change (separatePair (p.1, separatePair (p.2.1, p.2.2))).length = _
  simp only [TopicsUA.CSP.separatePair_length]
  omega

private theorem advance_preserves (width : Nat) (edge : EdgeArgument → Word)
    (p : Context) (i : Nat) :
    ((advance width edge)^[i] p).1 = p.1 ∧
      ((advance width edge)^[i] p).2.1 = p.2.1 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    simpa only [Function.iterate_succ_apply', advance] using ih

private theorem iterate_size (width : Nat) (edge : EdgeArgument → Word)
    (fuel : Nat) (p : Context) (i : Nat) (_hi : i ≤ fuel) :
    (contextInput ((advance width edge)^[i] p)).length ≤
      (Polynomial.X + Polynomial.C (2 * width + 2) * Polynomial.X + 1 : Polynomial Nat).eval
        (CountedWordLoop.encodeWith contextInput (fuel, p)).length := by
  let s := (CountedWordLoop.encodeWith contextInput (fuel, p)).length
  have hs : (contextInput p).length ≤ s := by
    simp [s, CountedWordLoop.encodeWith]
  have hs' := hs
  rw [contextInput_length] at hs'
  change (contextInput ((advance width edge)^[i] p)).length ≤ _root_.Polynomial.eval s _
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_one]
  cases i with
  | zero =>
    change (contextInput p).length ≤ s + (2 * width + 2) * s + 1
    omega
  | succ j =>
    rw [contextInput_length, Function.iterate_succ_apply']
    let old := (advance width edge)^[j] p
    change 2 * old.1.length + 2 * old.2.1.length + (sweep width edge old).length + 2 ≤
      s + (2 * width + 2) * s + 1
    obtain ⟨hord, htable⟩ := advance_preserves width edge p j
    have hword := sweep_length width edge old
    change old.1 = p.1 at hord
    change old.2.1 = p.2.1 at htable
    rw [hord] at hword
    have hmul := Nat.mul_le_mul_left (2 * width + 2) (show p.1.length ≤ s by omega)
    rw [hord, htable]
    omega

/-- Repeat sweeps using the immutable ordinal and occurrence fields as context. -/
def iterate (width : Nat) (edge : EdgeArgument → Word) (p : Nat × Context) : Word :=
  ((advance width edge)^[p.1] p.2).2.2

theorem iterateTime (width : Nat) {edge : EdgeArgument → Word}
    (hedge : polyTime edgeInput id edge) :
    polyTime iterationInput id (iterate width edge) := by
  have h := CountedWordLoop.iterateEncodedTime (advanceTime width hedge)
    (Polynomial.X + Polynomial.C (2 * width + 2) * Polynomial.X + 1)
    (iterate_size width edge)
  have hrest : polyTime contextInput separatePair (fun p : Context => p.2) :=
    ScopeMask.pairSecond id separatePair
  have hlabel : polyTime contextInput id (fun p : Context => p.2.2) := by
    have ht := FrameWordScans.polyTime_comp hrest RetainedPair.secondTime
    simpa only [Function.comp_def] using ht
  have compiled := FrameWordScans.polyTime_comp h hlabel
  exact RetainedPair.reencode (id : Nat × Context → Nat × Context)
    (fun _ => rfl) (fun _ => rfl) compiled

private theorem advance_stages {Label : Type} (width : Nat) (edge : EdgeArgument → Word)
    (encode : Option Label → Word) (transport : Transport Label)
    (hen : LabelEncoding width encode) (n : Nat) (tables : List TableRecord)
    (hEdge : ∀ src < n, ∀ dst < n, ∀ T ∈ tables, ∀ l : Option Label,
      edge (unary src, unary dst, encode l, writeTable T) = encode (transport src dst l T))
    (old : List (Option Label)) (fuel : Nat) :
    (advance width edge)^[fuel] (canonicalContext encode n tables old) =
      canonicalContext encode n tables (stages transport n tables old fuel) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    rw [Function.iterate_succ_apply', ih]
    let prev := stages transport n tables old fuel
    change ((canonicalContext encode n tables prev).1,
      (canonicalContext encode n tables prev).2.1,
      sweep width edge (canonicalContext encode n tables prev)) =
        canonicalContext encode n tables (round transport n tables prev)
    rw [sweep_exact width edge encode transport hen n tables hEdge]
    rfl

theorem iterate_exact {Label : Type} (width : Nat) (edge : EdgeArgument → Word)
    (encode : Option Label → Word) (transport : Transport Label)
    (hen : LabelEncoding width encode) (n : Nat) (tables : List TableRecord)
    (hEdge : ∀ src < n, ∀ dst < n, ∀ T ∈ tables, ∀ l : Option Label,
      edge (unary src, unary dst, encode l, writeTable T) = encode (transport src dst l T))
    (old : List (Option Label)) (fuel : Nat) :
    iterate width edge (fuel, canonicalContext encode n tables old) =
      writeCounted ((stages transport n tables old fuel).map encode) := by
  unfold iterate
  rw [advance_stages width edge encode transport hen n tables hEdge]
  rfl

theorem compile : Compiler := by
  intro width edge hedge
  refine ⟨⟨sweep width edge, iterate width edge⟩, sweepTime width hedge,
    iterateTime width hedge, sweep_length width edge, ?_⟩
  intro Label encode transport hen n tables hEdge old
  exact ⟨sweep_exact width edge encode transport hen n tables hEdge old,
    iterate_exact width edge encode transport hen n tables hEdge old⟩

end TopicsUA.CSP.ClassPinLabelSweepWords
