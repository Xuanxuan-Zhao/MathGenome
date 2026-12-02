import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRefinementTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineQuotientScans
namespace TopicsUA.CSP.Runtime.AffineRefinementTime

open TimeModelSpec (Word unary unpairWords pairWords separatePair optionalPair polyTime)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader readSpaceHeader blockWidth)
open AffineArrayScansSpec (alignDenseProfile writeDenseProfile readDenseBlocks readDenseBlocksWord
  writeDenseBlocks readEquationWord readLearnedReplies parseAdapterTriple adapterTripleEncoding
  eliminationChartHeader readEliminationSuccess)
open AffineQuotientScansSpec
  (QuotientHeaderReplyTime ReadQuotientPartsTime ReadQuotientWordExact ReadQuotientWordSound
    ReadQuotientWordTime readQuotientWord)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode selectPayload selectPayloadTime runOptional mapOptionalTime)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open private productWire optionWire productTime keepTime bindTime mapTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private completePairTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding


section Alignment

open TimeModelSpec (readUnary readList)
open AffineHeaderScansSpec (writeHeaderEntry readHeaderEntry readUnaryField)
open AffineHeaderScans (readUnaryField_time)
open FrameEncoding
open FrameEncoding.RetainedPair (concatTime secondTime)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

namespace Alignment

open private plainReports plainReports_time plainReports_recordStream
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem lookup_length (input : Word) :
    (AffineHeaderScans.WidthLookup.run input).length ≤ input.length + 1 := by
  unfold AffineHeaderScans.WidthLookup.run
  cases hk : readUnary input with
  | none => simp
  | some keyed =>
    obtain ⟨key, header⟩ := keyed
    change (match FrameEncodingSpec.readCounted readHeaderEntry header with
      | some (rows, []) => unary (((rows.find? fun pn : Nat × Nat => pn.1 == key).map Prod.snd).getD 0)
      | _ => []).length ≤ input.length + 1
    cases hh : FrameEncodingSpec.readCounted readHeaderEntry header with
    | none => simp
    | some parsed =>
      obtain ⟨rows, _ | ⟨bit, tail⟩⟩ := parsed
      · have he := AffineHeaderScans.readHeaderSyntax_exact.mp hh
        have hu := readUnary_exact.mp hk
        rw [List.append_nil] at he
        change (unary (((rows.find? fun pn : Nat × Nat => pn.1 == key).map Prod.snd).getD 0)).length
          ≤ input.length + 1
        cases hf : rows.find? (fun pn : Nat × Nat => pn.1 == key) with
        | none => simp [unary]
        | some pn =>
          have hmem := List.mem_of_find?_eq_some hf
          have hentry : (writeHeaderEntry pn).length ≤ (rows.flatMap writeHeaderEntry).length := by
            simpa using ((List.singleton_sublist.mpr hmem).flatMap writeHeaderEntry).length_le
          rw [hu, he]
          simp only [Option.map_some, Option.getD_some, List.length_append, writeSpaceHeader]
          simp only [writeHeaderEntry, List.length_append] at hentry
          omega
      · simp

/-- Consume the label and output height, then look up the input width by
prime value in the retained parameter header. The same scan emits either the
full profile or just the width fields. -/
private def readEntry (full : Bool) (store input : Word) : Option (Word × Word) := do
  let (key, rest) ← readUnaryField input
  let (height, tail) ← readUnaryField rest
  let width := AffineHeaderScans.WidthLookup.run (key ++ store)
  pure ((if full then key ++ height ++ width else width), tail)

set_option backward.isDefEq.respectTransparency false in
private theorem readEntry_time (full : Bool) :
    polyTime separatePair optionalPair (fun p : Word × Word => readEntry full p.1 p.2) := by
  let both := productWire (id : Word → Word) (id : Word → Word)
  have hunary : polyTime id (optionWire both) readUnaryField :=
    reencode id (fun _ => rfl) (fun w => by
      change optionWire both (readUnaryField w) = optionalPair (readUnaryField w)
      cases readUnaryField w <;> rfl) readUnaryField_time
  let withKey (p : Word × Word) := (readUnaryField p.2).map fun r => (p.1, r)
  have hreadKey := polyTime_comp (pairSecond (id : Word → Word) (id : Word → Word)) hunary
  have hk : polyTime separatePair (optionWire (productWire id both)) withKey :=
    keepTime (pairFirst id id) hreadKey
  let keyData := productWire (id : Word → Word) both
  have hstore := pairFirst (id : Word → Word) both
  have hfields := pairSecond (id : Word → Word) both
  have hlabel := polyTime_comp hfields (pairFirst (id : Word → Word) id)
  have hunread := polyTime_comp hfields (pairSecond (id : Word → Word) id)
  have harg := polyTime_comp (productTime hlabel hstore) concatTime
  have hwidth := polyTime_comp harg AffineHeaderScans.WidthLookup.run_time
  let withHeight (p : Word × (Word × Word)) :=
    (readUnaryField p.2.2).map fun r =>
      ((p.2.1, AffineHeaderScans.WidthLookup.run (p.2.1 ++ p.1)), r)
  have hreadHeight := polyTime_comp hunread hunary
  have hh : polyTime keyData (optionWire (productWire both both)) withHeight :=
    keepTime (productTime hlabel hwidth) hreadHeight
  let formatted (p : (Word × Word) × (Word × Word)) :=
    ((if full then p.1.1 ++ p.2.1 ++ p.1.2 else p.1.2), p.2.2)
  have hfirst := pairFirst both both
  have hsecond := pairSecond both both
  have hp := polyTime_comp hfirst (pairFirst (id : Word → Word) id)
  have hw := polyTime_comp hfirst (pairSecond (id : Word → Word) id)
  have hd := polyTime_comp hsecond (pairFirst (id : Word → Word) id)
  have ht := polyTime_comp hsecond (pairSecond (id : Word → Word) id)
  have hformat : polyTime (productWire both both) both formatted := by
    cases full
    · exact productTime hw ht
    · exact productTime (polyTime_comp (productTime
        (polyTime_comp (productTime hp hd) concatTime) hw) concatTime) ht
  have h := polyTime_comp (bindTime hk hh) (mapOptionalTime hformat)
  refine reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨store, input⟩
  cases hkey : readUnaryField input with
  | none => simp [readEntry, withKey, hkey, TimeModelSpec.optionalPair]
  | some keyed =>
    obtain ⟨key, rest⟩ := keyed
    cases hheight : readUnaryField rest with
    | none => simp [readEntry, withKey, withHeight, hkey, hheight, TimeModelSpec.optionalPair]
    | some measured =>
      obtain ⟨height, tail⟩ := measured
      simp [readEntry, withKey, withHeight, formatted, both, productWire,
        TimeModelSpec.optionalPair, hkey, hheight]

private theorem unaryField_splits {input field tail : Word}
    (h : readUnaryField input = some (field, tail)) : input = field ++ tail := by
  unfold readUnaryField at h
  cases hr : readUnary input with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact readUnary_exact.mp hr

private theorem readEntry_bound (full : Bool) (store input record tail : Word)
    (h : readEntry full store input = some (record, tail)) :
    tail.length ≤ input.length ∧ record.length ≤ 2 * (store.length + input.length + 1) := by
  simp only [readEntry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨key, rest⟩, hk, ⟨height, suffix⟩, hh, hout⟩ := h
  change some ((if full then key ++ height ++ AffineHeaderScans.WidthLookup.run (key ++ store)
    else AffineHeaderScans.WidthLookup.run (key ++ store)), suffix) = some (record, tail) at hout
  cases Option.some.inj hout
  have hu := unaryField_splits hk
  have hv : rest = height ++ tail := unaryField_splits hh
  have hl := lookup_length (key ++ store)
  rw [hu, hv]
  simp only [List.length_append] at hl ⊢
  cases full <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.length_append] <;> omega

private def report (full : Bool) (parameter : SpaceHeader) (pn : Nat × Nat) : Word :=
  if full then writeHeaderEntry pn ++ unary (blockWidth parameter pn.1)
  else unary (blockWidth parameter pn.1)

private theorem readEntries_encoded (full : Bool) (parameter ambient : SpaceHeader) (tail : Word) :
    readList (readEntry full (writeSpaceHeader parameter)) ambient.length
      (ambient.flatMap writeHeaderEntry ++ tail) =
    some (ambient.map (report full parameter), tail) := by
  induction ambient with
  | nil => rfl
  | cons pn rest ih =>
    simp only [List.length_cons, List.flatMap_cons, List.map_cons, readList]
    have hhead :
        readEntry full (writeSpaceHeader parameter)
          (writeHeaderEntry pn ++ (rest.flatMap writeHeaderEntry ++ tail)) =
        some (report full parameter pn, rest.flatMap writeHeaderEntry ++ tail) := by
      simp [readEntry, report, writeHeaderEntry, readUnaryField, List.append_assoc,
        readUnary_encode, AffineHeaderScans.WidthLookup.run_encoded]
    rw [List.append_assoc]
    simp [hhead, ih]

private def alignedReports (full : Bool) (p : SpaceHeader × SpaceHeader) : Word :=
  ((TableScan.collect (readEntry full)
    (some (writeSpaceHeader p.1, writeSpaceHeader p.2))).map fun result =>
      plainReports result.2).getD []

private theorem alignedReports_time (full : Bool) :
    polyTime (productWire writeSpaceHeader writeSpaceHeader) id (alignedReports full) := by
  have hprefix : polyTime (productWire writeSpaceHeader writeSpaceHeader) optionalPair
      (fun p : SpaceHeader × SpaceHeader => some (writeSpaceHeader p.1, writeSpaceHeader p.2)) :=
    reencode (productWire writeSpaceHeader writeSpaceHeader) (fun _ => rfl)
      (fun _ => rfl) (prependTime [true])
  have hcollect := TableScan.collectTypedTime (readEntry full) 2 (readEntry_bound full)
    (TableScan.stepStateTime (readEntry full) (readEntry_time full))
  have hfinish : polyTime optionalPair id
      (fun p => (p.map fun q => plainReports q.2).getD []) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun _ => rfl)
      (runOptional (polyTime_comp secondTime plainReports_time))
  exact polyTime_comp (polyTime_comp hprefix hcollect) hfinish

private theorem alignedReports_encoded (full : Bool) (parameter ambient : SpaceHeader) :
    alignedReports full (parameter, ambient) =
      unary ambient.length ++ (ambient.map (report full parameter)).flatten := by
  unfold alignedReports TableScan.collect
  have rows := readEntries_encoded full parameter ambient []
  simp only [List.append_nil] at rows
  have count : readUnary (writeSpaceHeader ambient) =
      some (ambient.length, ambient.flatMap writeHeaderEntry) := by
    simpa only [writeSpaceHeader] using
      (readUnary_encode ambient.length (ambient.flatMap writeHeaderEntry))
  simp [count, rows, plainReports_recordStream, AffineArrayScansSpec.encodeEquationList]

end Alignment

/-- The dense validator's aligned profile uses prime values as lookup keys. -/
private theorem alignedProfile_time :
    polyTime (productWire writeSpaceHeader writeSpaceHeader) writeDenseProfile
      (fun p : SpaceHeader × SpaceHeader => alignDenseProfile p.1 p.2) := by
  refine reencode id (fun _ => rfl) ?_ (Alignment.alignedReports_time true)
  rintro ⟨parameter, ambient⟩
  rw [Alignment.alignedReports_encoded]
  simp only [alignDenseProfile, writeDenseProfile, List.length_map, List.flatMap_def, List.map_map]
  congr 3

open private tailUnaryTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

/-- The width fields are emitted in ambient prime order, including a zero
field for each omitted parameter prime. -/
private theorem alignedWidths_time :
    polyTime (productWire writeSpaceHeader writeSpaceHeader) id
      (fun p : SpaceHeader × SpaceHeader =>
        p.2.flatMap fun pn => unary (blockWidth p.1 pn.1)) := by
  refine reencode id (fun _ => rfl) ?_
    (polyTime_comp (Alignment.alignedReports_time false) tailUnaryTime)
  rintro ⟨parameter, ambient⟩
  simp [Alignment.alignedReports_encoded, readUnary_encode, List.flatMap_def]
  rfl

end Alignment

/-- Keep the first field of a successful pair when its second field is empty. -/
private def completeFirst {α : Type} (p : Option (α × Word)) : Option α := do
  let (a, []) ← p | none
  pure a

private theorem completeFirst_time {α : Type} (encode : α → Word) :
    polyTime (optionWire (productWire encode id)) (optionWire encode)
      (completeFirst (α := α)) := by
  let view (p : Option (α × Word)) := p.map fun q => (encode q.1, q.2)
  have chk : polyTime (optionWire (productWire encode id)) id
      (fun p : Option (α × Word) =>
        match p with | some (_, []) => [true] | _ => []) := by
    refine reencode view ?_ ?_ completePairTag_time
    · rintro (_ | ⟨a,t⟩) <;> rfl
    · rintro (_ | ⟨a,t⟩)
      · rfl
      cases t <;> rfl
  have h := polyTime_comp
    (FrameEncoding.RetainedPair.fanout (mapTime (pairFirst encode id)) chk) selectPayloadTime
  refine reencode id (fun _ => rfl) ?_ h
  rintro (_ | ⟨a,t⟩)
  · rfl
  cases t <;> rfl

private def readCompleteHeader (m : Nat) (input : Word) : Option SpaceHeader :=
  completeFirst (readSpaceHeader m input)

private theorem readCompleteHeader_time (m : Nat) :
    polyTime id (optionWire writeSpaceHeader) (readCompleteHeader m) := by
  have prefixTime : polyTime id (optionWire (productWire id id))
      (AffineHeaderScansSpec.readSpaceHeaderPrefix m) :=
    reencode id (fun _ => rfl) (by
      intro w
      simp only [id_eq]
      change _ = optionalPair (AffineHeaderScansSpec.readSpaceHeaderPrefix m w)
      cases AffineHeaderScansSpec.readSpaceHeaderPrefix m w <;> rfl)
      (AffineHeaderScans.readSpaceHeaderPrefix_time m)
  have h := polyTime_comp prefixTime (completeFirst_time (id : Word → Word))
  refine reencode id (fun _ => rfl) ?_ h
  intro w
  change _ = optionWire id
    (completeFirst (AffineHeaderScansSpec.readSpaceHeaderPrefix m w))
  unfold readCompleteHeader AffineHeaderScansSpec.readSpaceHeaderPrefix
  rcases readSpaceHeader m w with _ | ⟨header,tail⟩
  · rfl
  cases tail <;> rfl

private theorem readQuotientHeader_time (h : QuotientHeaderReplyTime) (m : Nat) :
    polyTime id (optionWire writeSpaceHeader)
      (fun w => (readQuotientWord m w).map AffineQuotientScansSpec.QuotientRecord.space) := by
  refine reencode id (fun _ => rfl) ?_ (h m)
  intro w
  simp only [id_eq, AffineQuotientScansSpec.quotientHeaderReply]
  cases readQuotientWord m w <;> rfl

private def completeDense (p : SpaceHeader × SpaceHeader × Word) :
    Option (List (List (List Nat))) :=
  completeFirst (readDenseBlocks p.1 p.2.1 p.2.2)

section AlignedReaders

variable (alignedProfile_time :
    polyTime (productWire writeSpaceHeader writeSpaceHeader) writeDenseProfile
      (fun p : SpaceHeader × SpaceHeader => alignDenseProfile p.1 p.2))
include alignedProfile_time

private theorem completeDense_time :
    polyTime (productWire writeSpaceHeader (productWire writeSpaceHeader id))
      (optionWire writeDenseBlocks) completeDense := by
  let ep := productWire writeSpaceHeader (productWire writeSpaceHeader id)
  have p := pairFirst writeSpaceHeader (productWire writeSpaceHeader id)
  have r := pairSecond writeSpaceHeader (productWire writeSpaceHeader id)
  have a := polyTime_comp r (pairFirst writeSpaceHeader id)
  have w := polyTime_comp r (pairSecond writeSpaceHeader id)
  have ha := polyTime_comp (productTime p a) alignedProfile_time
  have input := productTime ha w
  have reader := polyTime_comp input
    (show polyTime (productWire writeDenseProfile id)
      (optionWire (productWire id id)) readDenseBlocksWord from
        reencode id (fun _ => rfl) (fun p => by simp only [id_eq]; cases readDenseBlocksWord p <;> rfl)
          AffineArrayScans.readDenseBlocksWord_time)
  have h := polyTime_comp reader (completeFirst_time (id : Word → Word))
  refine reencode (id : SpaceHeader × SpaceHeader × Word → _)
    (ec := ep) (fun _ => rfl) ?_ h
  intro q
  change _ = optionWire id (completeFirst
    (readDenseBlocksWord (alignDenseProfile q.1 q.2.1, q.2.2)))
  unfold completeDense readDenseBlocks readDenseBlocksWord
  rcases AffineArrayScansSpec.readDenseBlocksAligned
      (alignDenseProfile q.1 q.2.1) q.2.2 with _ | ⟨blocks,suffix⟩
  · rfl
  cases suffix <;> rfl

private theorem readChartReply_time (m : Nat) :
    polyTime (productWire writeSpaceHeader id) (optionWire (productWire writeSpaceHeader id))
      (fun p : SpaceHeader × Word =>
        (AffineRefinementTimeSpec.readChartWord m p.1 p.2).map
          fun q => (q.1, writeDenseBlocks q.2)) := by
  let e := productWire writeSpaceHeader id
  let e₁ := productWire writeSpaceHeader (productWire id id)
  let e₂ := productWire writeSpaceHeader e
  have unpair : polyTime id (optionWire (productWire id id)) unpairWords :=
    reencode id (fun _ => rfl) (fun w => by simp only [id_eq]; cases unpairWords w <;> rfl)
      TopicsUA.CSP.unpairWords_polyTime
  have split := keepTime (pairFirst writeSpaceHeader id)
    (polyTime_comp (pairSecond writeSpaceHeader id) unpair)
  have parseHeader : polyTime e₁ (optionWire e₂) (fun p : SpaceHeader × Word × Word =>
      (readCompleteHeader m p.2.1).map fun header => (header, p.1, p.2.2)) := by
    have p := pairFirst writeSpaceHeader (productWire id id)
    have r := pairSecond writeSpaceHeader (productWire id id)
    have h := polyTime_comp r (pairFirst id id)
    have d := polyTime_comp r (pairSecond id id)
    have hp := keepTime (productTime p d) (polyTime_comp h (readCompleteHeader_time m))
    have swap : polyTime (productWire e writeSpaceHeader) e₂
        (fun p : (SpaceHeader × Word) × SpaceHeader => (p.2, p.1)) :=
      reencode (fun p : (SpaceHeader × Word) × SpaceHeader => (e p.1, writeSpaceHeader p.2))
        (fun _ => rfl) (fun _ => rfl) FrameEncoding.RetainedPair.swapTime
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp hp (mapTime swap))
    intro p
    simp only [id_eq, Function.comp_def, Option.map_map]
  have chart : polyTime e₂ (optionWire (productWire writeSpaceHeader writeDenseBlocks))
      (fun p : SpaceHeader × SpaceHeader × Word => (completeDense p).map fun d => (p.1, d)) :=
    keepTime (pairFirst writeSpaceHeader e) (completeDense_time alignedProfile_time)
  have h := bindTime (bindTime split parseHeader) chart
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨ambient,w⟩
  simp only [id_eq, Function.comp_apply,
    AffineRefinementTimeSpec.readChartWord, Option.bind_eq_bind]
  change _ = optionWire (productWire writeSpaceHeader writeDenseBlocks)
    (((TimeModelSpec.unpairWords w).map (fun q => (ambient, q))).bind
      (fun p => (readCompleteHeader m p.2.1).map fun h => (h, p.1, p.2.2)) |>.bind
      (fun p => (completeDense p).map fun d => (p.1, d)))
  cases he : TimeModelSpec.unpairWords w with
  | none => rfl
  | some parts =>
    obtain ⟨header, dense⟩ := parts
    simp only [Option.map_some, Option.bind_some]
    unfold readCompleteHeader
    cases hh : readSpaceHeader m header with
    | none => simp [completeFirst]; rfl
    | some h =>
      obtain ⟨param, _ | ⟨b, tail⟩⟩ := h
      · cases hd : readDenseBlocks param ambient dense with
        | none => simp [hd, completeFirst, completeDense]; rfl
        | some result =>
          obtain ⟨blocks, _ | ⟨b, tail⟩⟩ := result <;>
            simp [hd, completeFirst, completeDense] <;> rfl
      · simp [completeFirst]; rfl

private theorem readEliminationChart_time :
    polyTime (productWire writeSpaceHeader id) (optionWire (productWire writeSpaceHeader id))
      (fun p : SpaceHeader × Word => AffineRefinementTimeSpec.readEliminationChart p.1 p.2) := by
  let e := productWire writeSpaceHeader id
  let e' := productWire writeSpaceHeader e
  have mask : polyTime e (optionWire e)
      (fun p : SpaceHeader × Word => eliminationChartHeader p.1 p.2) :=
    reencode id (fun _ => rfl) (by
      intro p
      change _ = AffineArrayScans.FreeMaskScan.outputWord (eliminationChartHeader p.1 p.2)
      cases eliminationChartHeader p.1 p.2 <;> rfl)
      AffineArrayScans.FreeMaskScan.eliminationChartHeader_time
  have split := keepTime (pairFirst writeSpaceHeader id) mask
  have reshape : polyTime e' (productWire writeSpaceHeader e)
      (fun p : SpaceHeader × SpaceHeader × Word => (p.2.1, p.1, p.2.2)) := by
    have s := pairSecond writeSpaceHeader e
    exact productTime (polyTime_comp s (pairFirst writeSpaceHeader id))
      (productTime (pairFirst writeSpaceHeader e)
        (polyTime_comp s (pairSecond writeSpaceHeader id)))
  have pack : polyTime e' e (fun p : SpaceHeader × SpaceHeader × Word => p.2) :=
    pairSecond writeSpaceHeader e
  have verify := keepTime pack (polyTime_comp reshape (completeDense_time alignedProfile_time))
  have h := bindTime split (polyTime_comp verify
    (mapTime (pairFirst e writeDenseBlocks)))
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨header, bits⟩
  unfold AffineRefinementTimeSpec.readEliminationChart
  change _ = optionWire e (((eliminationChartHeader header bits).map
    (fun p => (header, p))).bind fun p => ((completeDense (p.2.1, p.1, p.2.2)).map
      (fun blocks => (p.2, blocks))).map Prod.fst)
  cases hh : eliminationChartHeader header bits with
  | none => rfl
  | some p =>
    obtain ⟨param, dense⟩ := p
    cases hd : readDenseBlocks param header dense with
    | none => simp [hd, completeFirst, completeDense]; rfl
    | some result =>
      obtain ⟨blocks, _ | ⟨b, tail⟩⟩ := result <;>
        simp [hd, completeFirst, completeDense] <;> rfl

end AlignedReaders

private def eliminationPayload : Word → Option Word
  | true :: true :: bits => some bits
  | _ => none

private theorem eliminationPayload_time : polyTime id (optionWire id) eliminationPayload :=
  reencode id (fun _ => rfl)
    (by rintro (_ | ⟨_ | _, _ | ⟨_ | _, _⟩⟩) <;> rfl)
    AffineArrayScans.readEliminationSuccess_time


section PullRequest

open FrameEncoding.RetainedPair (concatTime)

private theorem pullEquation_time :
    polyTime (productWire writeSpaceHeader id) (optionWire id)
      (fun p : SpaceHeader × Word => completeFirst (readEquationWord p.1 p.2)) := by
  have h : polyTime (productWire writeSpaceHeader id) (optionWire (productWire id id))
      (fun p : SpaceHeader × Word => readEquationWord p.1 p.2) :=
    reencode id (fun _ => rfl) (fun p => by
      change optionWire (productWire id id) (readEquationWord p.1 p.2) =
        optionalPair (readEquationWord p.1 p.2)
      cases readEquationWord p.1 p.2 <;> rfl) AffineArrayScans.readEquationWord_time
  exact polyTime_comp h (completeFirst_time (id : Word → Word))

/-- Time the complete pull adapter, including quotient and chart validation
and rejection of an unread equation suffix. -/
theorem pullRequestWord_time_conditional
    (headerTime : QuotientHeaderReplyTime)
    (_partsTime : ReadQuotientPartsTime)
    (_exact : ReadQuotientWordExact)
    (_sound : ReadQuotientWordSound)
    (_wordTime : ReadQuotientWordTime) :
    AffineRefinementTimeSpec.PullRequestWordTime := by
  intro m _
  let words := productWire (id : Word → Word) (id : Word → Word)
  let field := productWire writeSpaceHeader (id : Word → Word)
  let state := productWire words writeSpaceHeader
  let chartState := productWire field field
  let rowState := productWire (productWire writeSpaceHeader field) (id : Word → Word)
  let header (p : Word × Word × Word) :=
    ((readQuotientWord m p.1).map AffineQuotientScansSpec.QuotientRecord.space).map
      fun ambient => (p.2, ambient)
  have hheader : polyTime adapterTripleEncoding (optionWire state) header :=
    keepTime (pairSecond (id : Word → Word) words)
      (polyTime_comp (pairFirst (id : Word → Word) words) (readQuotientHeader_time headerTime m))
  let chart (p : (Word × Word) × SpaceHeader) :=
    ((AffineRefinementTimeSpec.readChartWord m p.2 p.1.1).map
      fun chart => (chart.1, writeDenseBlocks chart.2)).map
        fun c => ((p.2, p.1.2), c)
  have hchart : polyTime state (optionWire chartState) chart := by
    have q := pairSecond words writeSpaceHeader
    have left := pairFirst words writeSpaceHeader
    have c := polyTime_comp left (pairFirst id id)
    have r := polyTime_comp left (pairSecond id id)
    exact keepTime (productTime q r)
      (polyTime_comp (productTime q c) (readChartReply_time alignedProfile_time m))
  let equation (p : (SpaceHeader × Word) × (SpaceHeader × Word)) :=
    (completeFirst (readEquationWord p.1.1 p.1.2)).map
      fun row => ((p.1.1, p.2), row)
  have hrow : polyTime chartState (optionWire rowState) equation := by
    have q := polyTime_comp (pairFirst field field) (pairFirst writeSpaceHeader id)
    exact keepTime (productTime q (pairSecond field field))
      (polyTime_comp (pairFirst field field) pullEquation_time)
  let emit (p : (SpaceHeader × (SpaceHeader × Word)) × Word) : Word :=
    unary 5 ++ writeSpaceHeader p.1.1 ++
      (p.1.1.flatMap fun pn => unary (blockWidth p.1.2.1 pn.1)) ++ p.1.2.2 ++ p.2
  have hemit : polyTime rowState id emit := by
    have left := pairFirst (productWire writeSpaceHeader field) (id : Word → Word)
    have ambient := polyTime_comp left (pairFirst writeSpaceHeader field)
    have chart := polyTime_comp left (pairSecond writeSpaceHeader field)
    have param := polyTime_comp chart (pairFirst writeSpaceHeader id)
    have dense := polyTime_comp chart (pairSecond writeSpaceHeader id)
    have row := pairSecond (productWire writeSpaceHeader field) (id : Word → Word)
    have widths := polyTime_comp (productTime param ambient) alignedWidths_time
    have pre := polyTime_comp ambient
      (reencode writeSpaceHeader (fun _ => rfl) (fun _ => rfl)
        (prependTime (unary 5)))
    have finished := polyTime_comp (productTime
      (polyTime_comp (productTime (polyTime_comp (productTime pre widths) concatTime) dense)
        concatTime) row) concatTime
    exact finished
  have run := polyTime_comp (bindTime (bindTime hheader hchart) hrow) (runOptional hemit)
  have h := AffineArrayScans.withAdapterTriple_time run
  refine reencode id (fun _ => rfl) ?_ h
  intro input
  unfold AffineRefinementTimeSpec.pullRequestWord AffineArrayScans.parseAdapterTriple
  cases hinput : unpairWords input with
  | none => simp [hinput]
  | some fields =>
    obtain ⟨quotient, saved⟩ := fields
    cases hsaved : unpairWords saved with
    | none => simp [hinput, hsaved]
    | some payload =>
      obtain ⟨chartWord, eqWord⟩ := payload
      cases hq : readQuotientWord m quotient with
      | none => simp [hinput, hsaved, header, hq, Function.comp_def]
      | some q =>
        cases hc : AffineRefinementTimeSpec.readChartWord m q.space chartWord with
        | none => simp [hinput, hsaved, header, hq, chart, hc, Function.comp_def]
        | some c =>
          obtain ⟨parameter, dense⟩ := c
          cases hr : readEquationWord q.space eqWord with
          | none => simp [hinput, hsaved, header, hq, chart, hc, equation, completeFirst, hr,
              Function.comp_def]
          | some record =>
            obtain ⟨row, _ | ⟨bit, suffix⟩⟩ := record <;>
              simp [hinput, hsaved, header, hq, chart, hc, equation, completeFirst, hr, emit,
                Function.comp_def]

end PullRequest

section EliminationRequest

open TimeModelSpec (Word unary unpairWords polyTime separatePair optionalPair)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader writeSpaceHeader completeSpaceHeaderTag)
open AffineQuotientScansSpec
  (QuotientHeaderReplyTime ReadQuotientPartsTime ReadQuotientWordExact
    ReadQuotientWordSound ReadQuotientWordTime)
open AffineRefinementTimeSpec (refinementEliminateWord RefinementEliminateWordTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair
  (reencode runOptional fanout swapTime secondTime mapRight concatTime selectPayload selectPayloadTime)
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def eliminationInput (p : SpaceHeader × Word) : Word :=
  separatePair (writeSpaceHeader p.1, p.2)

private def eliminationFields (m : Nat) (p : Word × Word) : Option (SpaceHeader × Word) := do
  let (space, []) ← readSpaceHeader m p.1 | none
  pure (space, p.2)

private theorem eliminationFields_time (m : Nat) :
    polyTime separatePair (fun p => (p.map fun x => true :: eliminationInput x).getD [])
      (eliminationFields m) := by
  have hfirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      polyTime_comp swapTime secondTime
  have hcheck := polyTime_comp hfirst (AffineHeaderScans.completeSpaceHeaderTag_time m)
  have hsave : polyTime separatePair id (fun p : Word × Word => true :: separatePair p) :=
    reencode separatePair (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime [true])
  have h := polyTime_comp (fanout hsave hcheck) selectPayloadTime
  refine reencode id (eb := id) (fun _ => rfl) ?_ h
  intro p
  cases hr : readSpaceHeader m p.1 with
  | none =>
    simp [eliminationFields, hr, AffineHeaderScans.completeSpaceHeaderTag,
      completeSpaceHeaderTag, selectPayload]
  | some r =>
    obtain ⟨space, tail⟩ := r
    cases tail with
    | nil =>
      have he := ((AffineHeaderScans.readSpaceHeader_exact m p.1 space []).mp hr).2
      simp only [List.append_nil] at he
      simp [eliminationFields, hr, AffineHeaderScans.completeSpaceHeaderTag,
        completeSpaceHeaderTag, selectPayload, eliminationInput]
      change p.1 = writeSpaceHeader space at he
      rw [← he]
    | cons bit tail =>
      simp [eliminationFields, hr, AffineHeaderScans.completeSpaceHeaderTag,
        completeSpaceHeaderTag, selectPayload]

private def emitEliminationRequest (p : SpaceHeader × Word) : Word :=
  ((AffineArrayScansSpec.readLearnedReplies p.1 p.2).map
    (fun rows => (unary 4 ++ writeSpaceHeader p.1) ++ rows)).getD []

private theorem emitEliminationRequest_time :
    polyTime eliminationInput id emitEliminationRequest := by
  have hfirst : polyTime separatePair id (Prod.fst : Word × Word → Word) :=
    show polyTime separatePair id (Prod.snd ∘ (fun p : Word × Word => (p.2, p.1))) from
      polyTime_comp swapTime secondTime
  have hheader : polyTime eliminationInput id (fun p => unary 4 ++ writeSpaceHeader p.1) :=
    reencode (fun p => (writeSpaceHeader p.1, p.2)) (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp hfirst (FrameEncoding.TableReplyParts.prependTime (unary 4)))
  have hrows : polyTime eliminationInput FrameWordScansSpec.reply
      (fun p => AffineArrayScansSpec.readLearnedReplies p.1 p.2) :=
    AffineArrayScans.readLearnedReplies_time
  have hcopy : polyTime id id (id : Word → Word) :=
    polyTime_comp FrameEncoding.RetainedPair.duplicateTime secondTime
  have hconcat := polyTime_comp (mapRight true hcopy) concatTime
  have hfinish := polyTime_comp (fanout hconcat secondTime) selectPayloadTime
  have h := polyTime_comp (fanout hheader hrows) hfinish
  refine reencode id (eb := id) (fun _ => rfl) ?_ h
  intro p
  cases hr : AffineArrayScansSpec.readLearnedReplies p.1 p.2 with
  | none =>
    simp [emitEliminationRequest, hr, FrameWordScansSpec.reply, selectPayload, Function.comp_def]
  | some rows =>
    simp [emitEliminationRequest, hr, FrameWordScansSpec.reply, selectPayload,
      FrameEncoding.RetainedPair.nextArgument, Function.comp_def]

private theorem refinementEliminateWordTime (m : Nat) :
    polyTime id id (refinementEliminateWord m) := by
  have hpair := polyTime_comp (eliminationFields_time m) (runOptional emitEliminationRequest_time)
  have hoptional : polyTime optionalPair id
      (fun p : Option (Word × Word) =>
        (p.map (fun q => ((eliminationFields m q).map emitEliminationRequest).getD [])).getD []) := by
    refine reencode id (eb := id) (fun p => by cases p <;> rfl) ?_ (runOptional hpair)
    intro p
    cases p <;> rfl
  have h := polyTime_comp TopicsUA.CSP.unpairWords_polyTime hoptional
  refine reencode id (eb := id) (fun _ => rfl) ?_ h
  intro input
  cases hp : unpairWords input with
  | none =>
    simp [refinementEliminateWord, hp]
  | some p =>
    cases hr : readSpaceHeader m p.1 with
    | none =>
      simp [refinementEliminateWord, eliminationFields, hp, hr]
    | some r =>
      obtain ⟨space, tail⟩ := r
      cases tail with
      | nil =>
        cases hw : AffineArrayScansSpec.readLearnedReplies space p.2 <;>
          simp [refinementEliminateWord, eliminationFields, emitEliminationRequest, hp, hr, hw]
      | cons bit tail =>
        simp [refinementEliminateWord, eliminationFields, hp, hr]

/-- Each framed successful pull contributes one checked row in wire order. -/
theorem refinementEliminateWord_time_conditional
    (_ : QuotientHeaderReplyTime)
    (_ : ReadQuotientPartsTime)
    (_ : ReadQuotientWordExact)
    (_ : ReadQuotientWordSound)
    (_ : ReadQuotientWordTime) : RefinementEliminateWordTime := by
  intro m _
  exact refinementEliminateWordTime m

end EliminationRequest

section StoreComposition

open TimeModelSpec (Word polyTime pairWords optionalPair)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)
open AffineQuotientScansSpec (QuotientHeaderReplyTime ReadQuotientPartsTime
  ReadQuotientWordExact ReadQuotientWordSound ReadQuotientWordTime readQuotientWord)
open AffineArrayScansSpec (writeDenseBlocks readDenseBlocks)
open AffineRefinementTimeSpec (readChartWord readEliminationChart storeCompositionWord
  StoreCompositionWordTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameEncoding.RetainedPair (mapOptionalTime runOptional reencode)

private def storeCompositionPayload : Word → Option Word
  | true :: bits => some bits
  | _ => none

private theorem storeCompositionPayload_time :
    polyTime id (optionWire id) storeCompositionPayload := by
  let accept : Word → Option Word
    | [true] => some []
    | _ => none
  have ht := FrameEncoding.BoundedPrefix.time 1 0 accept (by
    intro bits answer _ h
    have he : answer = [] := by
      unfold accept at h
      split at h
      · exact (Option.some.inj h).symm
      · contradiction
    simp [he])
  refine reencode id (fun _ => rfl) ?_ ht
  rintro (_ | ⟨_ | _, _⟩) <;> rfl

private def storeTriple (m : Nat) (p : Word × Word × Word) : Word :=
  (do
    let (elimination, composition) ← TimeModelSpec.unpairWords p.2.2
    let q ← readQuotientWord m p.1
    let (parameter, _) ← readChartWord m q.space p.2.1
    let bits ← eliminationPayload elimination
    let (newParameter, _) ← readEliminationChart parameter bits
    let newDense ← storeCompositionPayload composition
    let (_, []) ← readDenseBlocks newParameter q.space newDense | none
    pure (pairWords (writeSpaceHeader newParameter) newDense)).getD []

private theorem storeTriple_time (m : Nat)
    (hquotient : QuotientHeaderReplyTime)
    (hChart : polyTime (productWire writeSpaceHeader id)
      (optionWire (productWire writeSpaceHeader id))
      (fun p : SpaceHeader × Word =>
        (readChartWord m p.1 p.2).map fun q => (q.1, writeDenseBlocks q.2)))
    (hElim : polyTime (productWire writeSpaceHeader id)
      (optionWire (productWire writeSpaceHeader id))
      (fun p : SpaceHeader × Word => readEliminationChart p.1 p.2))
    (hDense : polyTime (productWire writeSpaceHeader (productWire writeSpaceHeader id))
      (optionWire writeDenseBlocks) completeDense) :
    polyTime AffineArrayScans.adapterTripleEncoding id (storeTriple m) := by
  let words := productWire (id : Word → Word) id
  let inWire := productWire (id : Word → Word) words
  let e₁ := productWire words words
  let e₂ := productWire (productWire (id : Word → Word) words) writeSpaceHeader
  let e₃ := productWire (productWire writeSpaceHeader words) writeSpaceHeader
  let e₄ := productWire (productWire writeSpaceHeader (id : Word → Word)) writeSpaceHeader
  let e₅ := productWire writeSpaceHeader (productWire writeSpaceHeader (id : Word → Word))
  let f₁ (p : Word × Word × Word) : Option ((Word × Word) × (Word × Word)) :=
    (TimeModelSpec.unpairWords p.2.2).map fun replies => ((p.1, p.2.1), replies)
  let f₂ (p : (Word × Word) × (Word × Word)) :=
    (readQuotientWord m p.1.1).map fun q => ((p.1.2, p.2), q.space)
  let f₃ (p : (Word × Word × Word) × SpaceHeader) :=
    (readChartWord m p.2 p.1.1).map fun r => ((p.2, p.1.2), r.1)
  let f₄ (p : (SpaceHeader × Word × Word) × SpaceHeader) := do
    let bits ← eliminationPayload p.1.2.1
    let new ← readEliminationChart p.2 bits
    pure ((p.1.1, p.1.2.2), new.1)
  let f₅ (p : (SpaceHeader × Word) × SpaceHeader) :=
    (storeCompositionPayload p.1.2).map fun dense => (p.2, p.1.1, dense)
  let finish (p : SpaceHeader × SpaceHeader × Word) : Word :=
    (do
      let (_, []) ← readDenseBlocks p.1 p.2.1 p.2.2 | none
      pure (pairWords (writeSpaceHeader p.1) p.2.2)).getD []
  have hp := pairSecond (id : Word → Word) words
  have hUnpair : polyTime id (optionWire words) TimeModelSpec.unpairWords :=
    reencode id (fun _ => rfl) (fun p => by
      change optionWire words (TimeModelSpec.unpairWords p) = optionalPair (TimeModelSpec.unpairWords p)
      cases TimeModelSpec.unpairWords p <;> rfl) TopicsUA.CSP.unpairWords_polyTime
  have hf₁ : polyTime inWire (optionWire e₁) f₁ := by
    apply keepTime (productTime (pairFirst (id : Word → Word) words)
      (polyTime_comp hp (pairFirst (id : Word → Word) id)))
    exact polyTime_comp (polyTime_comp hp (pairSecond (id : Word → Word) id)) hUnpair
  have hQuot := readQuotientHeader_time hquotient m
  have hf₂ : polyTime e₁ (optionWire e₂) f₂ := by
    have hfirst := pairFirst words words
    have hright := pairSecond words words
    have hchart := polyTime_comp hfirst (pairSecond (id : Word → Word) id)
    have hq := polyTime_comp hfirst (pairFirst (id : Word → Word) id)
    refine reencode id (fun _ => rfl) ?_
      (keepTime (productTime hchart hright) (polyTime_comp hq hQuot))
    intro p
    simp [f₂, e₂, Function.comp_def]
  have hf₃ : polyTime e₂ (optionWire e₃) f₃ := by
    have hp₂ := pairSecond inWire writeSpaceHeader
    have hleft := pairFirst inWire writeSpaceHeader
    have hc := polyTime_comp hleft (pairFirst (id : Word → Word) words)
    have hr := polyTime_comp hleft (pairSecond (id : Word → Word) words)
    have hcall := polyTime_comp (productTime hp₂ hc) hChart
    have hproj := mapOptionalTime (pairFirst writeSpaceHeader (id : Word → Word))
    refine reencode id (fun _ => rfl) ?_
      (keepTime (productTime hp₂ hr) (polyTime_comp hcall hproj))
    rintro ⟨⟨chart, replies⟩, q⟩
    simp [f₃, Function.comp_def, e₃]
  have hf₄ : polyTime e₃ (optionWire e₄) f₄ := by
    let qWire := productWire writeSpaceHeader words
    have hl := pairFirst qWire writeSpaceHeader
    have hp₃ := pairSecond qWire writeSpaceHeader
    have hq := polyTime_comp hl (pairFirst writeSpaceHeader words)
    have hr := polyTime_comp hl (pairSecond writeSpaceHeader words)
    have he := polyTime_comp hr (pairFirst (id : Word → Word) id)
    have hc := polyTime_comp hr (pairSecond (id : Word → Word) id)
    have hbits := polyTime_comp he eliminationPayload_time
    have hcall := bindTime (keepTime hp₃ hbits)
      (polyTime_comp hElim (mapOptionalTime (pairFirst writeSpaceHeader (id : Word → Word))))
    refine reencode id (fun _ => rfl) ?_ (keepTime (productTime hq hc) hcall)
    rintro ⟨⟨q, elimination, composition⟩, parameter⟩
    simp [f₄, e₄, Function.comp_def, Option.bind_eq_bind, Option.map_eq_bind, Option.bind_assoc]
  have hf₅ : polyTime e₄ (optionWire e₅) f₅ := by
    let qcWire := productWire writeSpaceHeader (id : Word → Word)
    have hl := pairFirst qcWire writeSpaceHeader
    have hp := pairSecond qcWire writeSpaceHeader
    have hq := polyTime_comp hl (pairFirst writeSpaceHeader (id : Word → Word))
    have hc := polyTime_comp hl (pairSecond writeSpaceHeader (id : Word → Word))
    have ht := keepTime (productTime hp hq) (polyTime_comp hc storeCompositionPayload_time)
    let reshape : (SpaceHeader × SpaceHeader) × Word → SpaceHeader × SpaceHeader × Word :=
      fun p => (p.1.1, p.1.2, p.2)
    have hl' := pairFirst (productWire writeSpaceHeader writeSpaceHeader) (id : Word → Word)
    have hd' := pairSecond (productWire writeSpaceHeader writeSpaceHeader) (id : Word → Word)
    have hp' := polyTime_comp hl' (pairFirst writeSpaceHeader writeSpaceHeader)
    have hq' := polyTime_comp hl' (pairSecond writeSpaceHeader writeSpaceHeader)
    have hs : polyTime (productWire (productWire writeSpaceHeader writeSpaceHeader) id) e₅
        reshape :=
      productTime hp' (productTime hq' hd')
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp ht (mapOptionalTime hs))
    rintro ⟨⟨q, composition⟩, parameter⟩
    simp [f₅, Function.comp_def, reshape, optionWire]
  have hFinish : polyTime e₅ id finish := by
    have hp := pairFirst writeSpaceHeader (productWire writeSpaceHeader (id : Word → Word))
    have hr := pairSecond writeSpaceHeader (productWire writeSpaceHeader (id : Word → Word))
    have hd := polyTime_comp hr (pairSecond writeSpaceHeader (id : Word → Word))
    have hkeep := keepTime (productTime hp hd) hDense
    have hOut := polyTime_comp (pairFirst (productWire writeSpaceHeader (id : Word → Word))
      writeDenseBlocks)
      (reencode (fun p : SpaceHeader × Word => (writeSpaceHeader p.1, p.2))
        (fun _ => rfl) (fun _ => rfl) TopicsUA.CSP.pairWords_polyTime)
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp hkeep (runOptional hOut))
    rintro ⟨parameter, ambient, dense⟩
    unfold finish
    simp only [Function.comp_apply, id_eq, completeDense, completeFirst, Option.bind_eq_bind]
    cases h : readDenseBlocks parameter ambient dense with
    | none => rfl
    | some p =>
      obtain ⟨_, _ | ⟨_, _⟩⟩ := p <;> rfl
  have ht := polyTime_comp (bindTime (bindTime (bindTime (bindTime hf₁ hf₂) hf₃) hf₄) hf₅)
    (runOptional hFinish)
  refine reencode id (fun _ => rfl) ?_ ht
  rintro ⟨quotient, chart, replies⟩
  simp only [Function.comp_def, id_eq, storeTriple, f₁, f₂, f₃, f₄, f₅,
    Option.bind_eq_bind, finish, Option.bind_map, Option.map_bind, Option.bind_assoc]
  cases TimeModelSpec.unpairWords replies with
  | none => simp
  | some p₁ =>
    obtain ⟨elimination, composition⟩ := p₁
    simp only [Option.bind_some]
    cases readQuotientWord m quotient with
    | none => simp
    | some q =>
      simp only [Option.bind_some]
      cases readChartWord m q.space chart with
      | none => simp
      | some p₃ =>
        obtain ⟨parameter, blocks⟩ := p₃
        simp only [Option.bind_some]
        cases eliminationPayload elimination with
        | none => simp
        | some bits =>
          simp only [Option.bind_some]
          cases readEliminationChart parameter bits with
          | none => simp
          | some p₅ =>
            obtain ⟨newParameter, _⟩ := p₅
            simp only [Option.bind_some]
            cases h₆ : storeCompositionPayload composition <;> simp [h₆]

theorem storeCompositionWord_time_conditional :
    QuotientHeaderReplyTime → ReadQuotientPartsTime → ReadQuotientWordExact →
      ReadQuotientWordSound → ReadQuotientWordTime → StoreCompositionWordTime := by
  intro hq _ _ _ _ m _
  have ht := AffineArrayScans.withAdapterTriple_time
    (storeTriple_time m hq (readChartReply_time alignedProfile_time m)
      (readEliminationChart_time alignedProfile_time) (completeDense_time alignedProfile_time))
  refine reencode id (fun _ => rfl) ?_ ht
  intro input
  change storeCompositionWord m input =
    ((AffineArrayScans.parseAdapterTriple input).map (storeTriple m)).getD []
  simp only [storeCompositionWord, AffineArrayScans.parseAdapterTriple,
    TopicsUA.CSP.unpairWords, Option.bind_eq_bind]
  cases h₁ : TimeModelSpec.unpairWords input with
  | none => rfl
  | some p₁ =>
    obtain ⟨quotient, saved⟩ := p₁
    simp only [Option.bind_some]
    cases h₂ : TimeModelSpec.unpairWords saved with
    | none => rfl
    | some p₂ =>
      obtain ⟨chart, replies⟩ := p₂
      simp only [Option.bind_some, pure, Option.map_some, Option.getD_some, storeTriple,
        Option.bind_eq_bind]
      cases h₃ : TimeModelSpec.unpairWords replies with
      | none => rfl
      | some p₃ =>
        obtain ⟨elimination, composition⟩ := p₃
        simp only [Option.bind_some]
        cases h₄ : readQuotientWord m quotient with
        | none => rfl
        | some q =>
          simp only [Option.bind_some]
          cases h₅ : readChartWord m q.space chart with
          | none => rfl
          | some p₅ =>
            obtain ⟨parameter, blocks⟩ := p₅
            simp only [Option.bind_some]
            rcases elimination with _ | ⟨_ | _, _ | ⟨_ | _, bits⟩⟩ <;>
              simp only [eliminationPayload, Option.bind_none, Option.bind_some]
            congr 1
            apply Option.bind_congr
            rintro ⟨newParameter, other⟩ _
            rcases composition with _ | ⟨_ | _, dense⟩ <;> rfl

end StoreComposition

section BlockOrder

open AffineHeaderScansSpec (SpaceHeader)
open AffineArrayScansSpec (writeDenseBlocks writeVectorBlocks)
open AffineRefinementTimeSpec (refinementBlocks)

/-- For strictly ordered keys on both sides, enumerating successful lookups in
key order gives the same list as filtering the ordered records. -/
private theorem orderedLookup {α β : Type} (queryKey : α → Nat) (recordKey : β → Nat)
    (queries : List α) (records : List β)
    (hq : queries.Pairwise (fun a b => queryKey a < queryKey b))
    (hr : records.Pairwise (fun a b => recordKey a < recordKey b)) :
    queries.filterMap (fun q => records.find? (fun r => recordKey r == queryKey q)) =
      records.filter (fun r => queries.any (fun q => queryKey q == recordKey r)) := by
  induction queries generalizing records with
  | nil => simp
  | cons q qs ihq =>
    induction records with
    | nil => simp
    | cons r rs ihr =>
      have hqr := List.pairwise_cons.mp hq
      have hrr := List.pairwise_cons.mp hr
      have omitQuery (h : ∀ r' ∈ rs, queryKey q < recordKey r') :
          rs.filter (fun r' => (q :: qs).any (fun q' => queryKey q' == recordKey r')) =
            rs.filter (fun r' => qs.any (fun q' => queryKey q' == recordKey r')) := by
        apply List.filter_congr
        intro r' hm
        simp [ne_of_lt (h r' hm)]
      have omitRecord (h : ∀ q' ∈ qs, recordKey r < queryKey q') :
          qs.filterMap (fun q' => (r :: rs).find? (fun r' => recordKey r' == queryKey q')) =
            qs.filterMap (fun q' => rs.find? (fun r' => recordKey r' == queryKey q')) := by
        apply List.filterMap_congr
        intro q' hm
        simp [ne_of_lt (h q' hm)]
      rcases lt_trichotomy (queryKey q) (recordKey r) with hlt | heq | hgt
      · have hsmall : ∀ r' ∈ r :: rs, queryKey q < recordKey r' := by
          intro r' hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hlt
          · exact hlt.trans (hrr.1 _ hm)
        have hn : (r :: rs).find? (fun r' => recordKey r' == queryKey q) = none := by
          apply List.find?_eq_none.mpr
          intro r' hm
          simp [ne_of_gt (hsmall r' hm)]
        have hfilter :
            (r :: rs).filter (fun r' => (q :: qs).any (fun q' => queryKey q' == recordKey r')) =
              (r :: rs).filter (fun r' => qs.any (fun q' => queryKey q' == recordKey r')) := by
          apply List.filter_congr
          intro r' hm
          simp [ne_of_lt (hsmall r' hm)]
        rw [List.filterMap_cons, hn, hfilter]
        simpa using ihq (r :: rs) hqr.2 hr
      · have hnextQ : ∀ r' ∈ rs, queryKey q < recordKey r' := by
          intro r' hm
          rw [heq]
          exact hrr.1 r' hm
        have hnextR : ∀ q' ∈ qs, recordKey r < queryKey q' := by
          intro q' hm
          rw [← heq]
          exact hqr.1 q' hm
        have hfirst : (r :: rs).find? (fun r' => recordKey r' == queryKey q) = some r := by
          simp [heq]
        have hkeep : (q :: qs).any (fun q' => queryKey q' == recordKey r) = true := by
          simp [heq]
        rw [List.filterMap_cons, hfirst, List.filter_cons_of_pos
          (p := fun r' => (q :: qs).any (fun q' => queryKey q' == recordKey r')) hkeep]
        change r :: qs.filterMap (fun q' => (r :: rs).find? (fun r' => recordKey r' == queryKey q')) =
          r :: rs.filter (fun r' => (q :: qs).any (fun q' => queryKey q' == recordKey r'))
        rw [omitQuery hnextQ, omitRecord hnextR, ihq rs hqr.2 hrr.2]
      · have hsmall : ∀ q' ∈ q :: qs, recordKey r < queryKey q' := by
          intro q' hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hgt
          · exact hgt.trans (hqr.1 _ hm)
        have hn : ¬(q :: qs).any (fun q' => queryKey q' == recordKey r) := by
          have hb : (q :: qs).any (fun q' => queryKey q' == recordKey r) = false := by
            apply List.any_eq_false.mpr
            intro q' hm
            simp [ne_of_gt (hsmall q' hm)]
          simp [hb]
        rw [List.filter_cons_of_neg
          (p := fun r' => (q :: qs).any (fun q' => queryKey q' == recordKey r')) hn]
        have hmap :
            (q :: qs).filterMap (fun q' => (r :: rs).find? (fun r' => recordKey r' == queryKey q')) =
              (q :: qs).filterMap (fun q' => rs.find? (fun r' => recordKey r' == queryKey q')) := by
          apply List.filterMap_congr
          intro q' hm
          simp [ne_of_lt (hsmall q' hm)]
        rw [hmap]
        exact ihr hrr.2

private theorem writeLookupBlocks (q : SpaceHeader) (blocks : List ((Nat × Nat) × List (List Nat))) :
    (q.map fun b => ((blocks.find? fun r => r.1.1 == b.1).map Prod.snd).getD []).flatMap
        writeVectorBlocks =
      (q.filterMap fun b => blocks.find? fun r => r.1.1 == b.1).flatMap
        (fun r => writeVectorBlocks r.2) := by
  induction q with
  | nil => rfl
  | cons b q ih =>
    cases h : blocks.find? (fun r => r.1.1 == b.1) <;>
      simp [List.flatMap_cons, h, ih, writeVectorBlocks]

private theorem refinementBlocks_ordered (q parameter : SpaceHeader) (dense : List (List (List Nat)))
    (hq : (q.map Prod.fst).Pairwise (· < ·))
    (hp : (parameter.map Prod.fst).Pairwise (· < ·))
    (hl : dense.length = parameter.length) :
    writeDenseBlocks (refinementBlocks q parameter dense) =
      ((parameter.zip dense).filter (fun a => q.any (fun b => b.1 == a.1.1))).flatMap
        (fun a => writeVectorBlocks a.2) := by
  have hzip : ((parameter.zip dense).map fun r => r.1.1).Pairwise (· < ·) := by
    change ((parameter.zip dense).map (Prod.fst ∘ Prod.fst)).Pairwise (· < ·)
    rw [← List.map_map, List.map_fst_zip (Nat.le_of_eq hl.symm)]
    exact hp
  change (q.map fun b => (((parameter.zip dense).find?
    fun r => r.1.1 == b.1).map Prod.snd).getD []).flatMap writeVectorBlocks = _
  have horder := orderedLookup (fun b : Nat × Nat => b.1)
    (fun r : (Nat × Nat) × List (List Nat) => r.1.1) q (parameter.zip dense)
    (List.pairwise_map.mp hq) (List.pairwise_map.mp hzip)
  rw [writeLookupBlocks, horder]


private theorem readDenseBlocks_length (parameter ambient : SpaceHeader) (input : TimeModelSpec.Word)
    (blocks : List (List (List Nat))) (rest : TimeModelSpec.Word)
    (h : AffineArrayScansSpec.readDenseBlocks parameter ambient input = some (blocks, rest)) :
    blocks.length = ambient.length := by
  suffices hlength : ∀ (profile : AffineArrayScansSpec.DenseProfile) (input rest : TimeModelSpec.Word)
      (blocks : List (List (List Nat))),
      AffineArrayScansSpec.readDenseBlocksAligned profile input = some (blocks, rest) →
      blocks.length = profile.length by
    simpa [AffineArrayScansSpec.alignDenseProfile] using
      hlength (AffineArrayScansSpec.alignDenseProfile parameter ambient) input rest blocks h
  intro profile
  induction profile with
  | nil =>
    intro input rest blocks h
    cases h
    rfl
  | cons triple profile ih =>
    intro input rest blocks h
    obtain ⟨p, n, width⟩ := triple
    simp only [AffineArrayScansSpec.readDenseBlocksAligned, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨⟨block, tail⟩, _, ⟨more, finish⟩, hread, heq⟩ := h
    cases heq
    simp [ih tail finish more hread]

end BlockOrder

section ChartOrder

open TimeModelSpec (Word)
open AffineHeaderScansSpec (SpaceHeader readSpaceHeader)
open AffineRefinementTimeSpec (readChartWord)

private theorem readChartWord_ordered
    {m : Nat} {ambient parameter : SpaceHeader} {input : Word} {dense : List (List (List Nat))}
    (h : readChartWord m ambient input = some (parameter, dense)) :
    (parameter.map Prod.fst).Pairwise (· < ·) := by
  unfold readChartWord at h
  obtain ⟨⟨header, matrix⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨params, suffix⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  cases suffix with
  | cons => contradiction
  | nil =>
    obtain ⟨⟨blocks, tail⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases tail with
    | cons => contradiction
    | nil =>
      have he : (params, blocks) = (parameter, dense) := Option.some.inj h
      cases he
      exact ((AffineHeaderScans.readSpaceHeader_exact m header parameter []).mp hp).1.1

end ChartOrder

section CompositionBlocks

open TimeModelSpec (readUnary readList)
open AffineArrayScansSpec (readResidues readResiduesWord writeVectorBlocks)
open private dimensionTime widthReply matchWidth from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private readHeaderEntry_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open FrameEncoding.RetainedPair (fanout concatTime)

private theorem splitFrame_time : polyTime id (optionWire (productWire id id)) unpairWords :=
  reencode id (fun _ => rfl) (fun w => by simp only [id_eq]; cases unpairWords w <;> rfl)
    TopicsUA.CSP.unpairWords_polyTime

private theorem parseUnary_time :
    polyTime id (optionWire (productWire unary id)) readUnary :=
  reencode id (fun _ => rfl) (by
    intro w
    simp only [id_eq, AffineHeaderScans.readUnaryField, AffineHeaderScansSpec.readUnaryField]
    rcases readUnary w with _ | ⟨n,t⟩ <;> rfl) AffineHeaderScans.readUnaryField_time

private theorem append_time {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : A → C} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea id (fun p => eb (f p) ++ ec (g p)) :=
  polyTime_comp (fanout hf hg) concatTime

private def readBlockHead (input : Word) : Option ((Nat × Nat) × (Word × Word)) := do
  let (fields, dense) ← unpairWords input
  let ((p, n), suffix) ← AffineHeaderScansSpec.readHeaderEntry fields
  pure ((p, n), (suffix, dense))

private def blockHeadWire : ((Nat × Nat) × (Word × Word)) → Word :=
  productWire (fun p => unary p.1 ++ unary p.2) (productWire id id)

private theorem readBlockHead_time : polyTime id (optionWire blockHeadWire) readBlockHead := by
  let e := productWire id id
  let e₁ := productWire id (productWire unary id)
  have splitKey := keepTime (pairSecond id id) (polyTime_comp (pairFirst id id) parseUnary_time)
  have splitSize : polyTime e₁ (optionWire blockHeadWire)
      (fun q : Word × Nat × Word =>
        (readUnary q.2.2).map fun (n, tail) => ((q.2.1, n), (tail, q.1))) := by
    have q := pairSecond id (productWire unary id)
    have key := polyTime_comp q (pairFirst unary id)
    have d := pairFirst id (productWire unary id)
    have size := polyTime_comp (polyTime_comp q (pairSecond unary id)) parseUnary_time
    have h := keepTime (productTime key d) size
    have pack : polyTime (productWire (productWire unary id) (productWire unary id))
        blockHeadWire (fun p : (Nat × Word) × (Nat × Word) =>
          ((p.1.1, p.2.1), (p.2.2, p.1.2))) := by
      have l := pairFirst (productWire unary id) (productWire unary id)
      have r := pairSecond (productWire unary id) (productWire unary id)
      have x := polyTime_comp l (pairFirst unary id)
      have y := polyTime_comp r (pairFirst unary id)
      have suffix := polyTime_comp r (pairSecond unary id)
      have dense := polyTime_comp l (pairSecond unary id)
      have sizes : polyTime _ (fun q : Nat × Nat => unary q.1 ++ unary q.2)
          (fun p : (Nat × Word) × (Nat × Word) => (p.1.1, p.2.1)) :=
        reencode id (fun _ => rfl) (fun _ => rfl) (append_time x y)
      exact productTime sizes (productTime suffix dense)
    refine reencode id (fun _ => rfl) ?_ (polyTime_comp h (mapTime pack))
    intro p
    simp only [id_eq, Function.comp_def]
    cases readUnary p.2.2 <;> rfl
  refine reencode id (fun _ => rfl) ?_ (bindTime (bindTime splitFrame_time splitKey) splitSize)
  intro w
  simp only [id_eq, Function.comp_def, readBlockHead, AffineHeaderScansSpec.readHeaderEntry, Option.bind_eq_bind]
  rcases unpairWords w with _ | ⟨fields,dense⟩
  · rfl
  simp only [Option.bind_some]
  rcases readUnary fields with _ | ⟨key,more⟩
  · rfl
  simp only [Option.bind_some, Option.map_some]
  rcases readUnary more with _ | ⟨size,tail⟩ <;> rfl

/-- Consume precisely one dense block, retaining its bytes when its prime is
present in the quotient. A zero dimension still carries a prime key. -/
private def keepBlock (quotient : SpaceHeader) (input : Word) : Option (Word × Word) := do
  let ((key, n), fields, dense) ← readBlockHead input
  let (block, tail) ← readResiduesWord ((key,n), dense)
  pure (((matchWidth quotient key).map fun _ => block).getD [], pairWords fields tail)

private theorem keepBlock_time : polyTime (productWire writeSpaceHeader id) optionalPair
    (fun p : SpaceHeader × Word => keepBlock p.1 p.2) := by
  let sz := fun p : Nat × Nat => unary p.1 ++ unary p.2
  let enc := productWire writeSpaceHeader blockHeadWire
  let leftEnc := productWire (productWire writeSpaceHeader unary) id
  let e := productWire leftEnc (productWire id id)
  have split := keepTime (pairFirst writeSpaceHeader id)
    (polyTime_comp (pairSecond writeSpaceHeader id) readBlockHead_time)
  have scan : polyTime enc (optionWire e)
      (fun p : SpaceHeader × ((Nat × Nat) × (Word × Word)) =>
        (readResiduesWord (p.2.1, p.2.2.2)).map fun r => (((p.1, p.2.1.1), p.2.2.1), r)) := by
    have q := pairFirst writeSpaceHeader blockHeadWire
    have b := pairSecond writeSpaceHeader blockHeadWire
    have kn := polyTime_comp b (pairFirst sz (productWire id id))
    have fields := polyTime_comp b (pairSecond sz (productWire id id))
    have key : polyTime sz unary (Prod.fst : Nat × Nat → Nat) := by
      refine reencode sz (fun _ => rfl) ?_ FrameEncoding.DomainHeader.unaryPrefixTime
      intro p
      change unary p.1 = FrameEncoding.DomainHeader.unaryPrefix (sz p)
      simp [FrameEncoding.DomainHeader.unaryPrefix, sz,
        readUnary_exact.mpr (rfl : unary p.1 ++ unary p.2 = unary p.1 ++ unary p.2)]
    have read := polyTime_comp
      (productTime kn (polyTime_comp fields (pairSecond id id)))
      (show polyTime (productWire sz id) (optionWire (productWire id id)) readResiduesWord from
        reencode id (fun _ => rfl) (fun p => by simp only [id_eq]; cases readResiduesWord p <;> rfl)
          AffineArrayScans.readResidues_time)
    exact keepTime (productTime (productTime q (polyTime_comp kn key))
      (polyTime_comp fields (pairFirst id id))) read
  have pack : polyTime e (productWire id id)
      (fun p : ((SpaceHeader × Nat) × Word) × (Word × Word) =>
        (((matchWidth p.1.1.1 p.1.1.2).map fun _ => p.2.1).getD [],
          pairWords p.1.2 p.2.2)) := by
    have l := pairFirst leftEnc (productWire id id)
    have r := pairSecond leftEnc (productWire id id)
    have qk := polyTime_comp l (pairFirst (productWire writeSpaceHeader unary) id)
    have q := polyTime_comp qk (pairFirst writeSpaceHeader unary)
    have k := polyTime_comp qk (pairSecond writeSpaceHeader unary)
    have keyed : polyTime e (fun p : Nat × SpaceHeader => unary p.1 ++ writeSpaceHeader p.2)
        (fun p : ((SpaceHeader × Nat) × Word) × (Word × Word) => (p.1.1.2, p.1.1.1)) :=
      reencode id (fun _ => rfl) (fun _ => rfl) (append_time k q)
    have query := polyTime_comp keyed dimensionTime
    have first := polyTime_comp (fanout (polyTime_comp r (pairFirst id id)) query)
      selectPayloadTime
    have second := polyTime_comp (productTime
      (polyTime_comp l (pairSecond (productWire writeSpaceHeader unary) id))
      (polyTime_comp r (pairSecond id id))) TopicsUA.CSP.pairWords_polyTime
    refine reencode id (fun _ => rfl) ?_ (productTime first second)
    intro p
    simp only [id_eq, Function.comp_def]
    cases matchWidth p.1.1.1 p.1.1.2 <;> rfl
  have h := bindTime split (polyTime_comp scan (mapTime pack))
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨q,w⟩
  simp only [id_eq, Function.comp_def, keepBlock, Option.bind_eq_bind]
  rcases readBlockHead w with _ | ⟨⟨key,n⟩,fields,dense⟩
  · rfl
  simp only [Option.bind_some, Option.map_some]
  rcases readResiduesWord ((key,n),dense) with _ | ⟨block,tail⟩ <;> rfl

private theorem residueBlock_splits {p n : Nat} {input block tail : Word}
    (h : readResiduesWord ((p,n),input) = some (block,tail)) :
    input = block ++ tail := by
  have hs : AffineArrayScansSpec.readVectorBlocksWord ([(p,n)],input) = some (block,tail) := by
    unfold readResiduesWord at h
    obtain ⟨⟨values,rest⟩,hv,hout⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hout
    unfold AffineArrayScansSpec.readVectorBlocksWord
    simp [AffineArrayScansSpec.readVectorBlocks, hv, writeVectorBlocks]
  unfold AffineArrayScansSpec.readVectorBlocksWord at hs
  obtain ⟨⟨rows,rest⟩, hr, hh⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  exact AffineArrayScans.readVectorBlocks_splits hr

private theorem keepBlock_bounds : ∀ q input report tail,
    keepBlock q input = some (report,tail) →
    report.length ≤ input.length ∧ tail.length ≤ input.length := by
  intro q input report tail h
  have hex : ∃ head : (Nat × Nat) × Word × Word, readBlockHead input = some head ∧
      ∃ r : Word × Word, readResiduesWord (head.1,head.2.2) = some r ∧
        (((matchWidth q head.1.1).map fun _ => r.1).getD [],
          pairWords head.2.1 r.2) = (report,tail) := by
    simpa only [keepBlock, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Prod.fst, Prod.snd, Option.pure_def, Option.some.injEq] using h
  obtain ⟨⟨⟨p,n⟩,fs,d⟩, hhead, ⟨row,rest⟩, hrow, heq⟩ := hex
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
  have hbase : ∃ raw, unpairWords input = some (raw,d) ∧
      AffineHeaderScansSpec.readHeaderEntry raw = some ((p,n), fs) := by
    unfold readBlockHead at hhead
    obtain ⟨⟨raw,bits⟩, hparts, h⟩ := Option.bind_eq_some_iff.mp hhead
    obtain ⟨⟨⟨key,size⟩,remaining⟩, hentry, hout⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj hout
    exact ⟨raw, hparts, hentry⟩
  obtain ⟨raw,hp,he⟩ := hbase
  have hraw := (TopicsUA.CSP.unpairWords_exact _ _ _).mp hp
  have hentry := readHeaderEntry_exact.mp he
  have hscalar : d = row ++ rest := residueBlock_splits hrow
  have hrowlen : row.length ≤ d.length := by simp [hscalar]
  have hrestlen : rest.length ≤ d.length := by simp [hscalar]
  have hfs : fs.length ≤ raw.length := by simp [hentry]
  have hn : input.length = 2 * raw.length + 1 + d.length := by
    rw [← hraw, TopicsUA.CSP.pairWords_length]
  constructor
  · cases matchWidth q p <;> simp only [Option.map_none, Option.getD_none, List.length_nil,
      Option.map_some, Option.getD_some] <;> omega
  · change (pairWords fs rest).length ≤ input.length
    rw [TopicsUA.CSP.pairWords_length]
    omega

end CompositionBlocks

section CompositionFilter

open TimeModelSpec (readUnary readList)
open AffineArrayScansSpec (readResidues readResiduesWord writeVectorBlocks
  readVectorBlocks DenseProfile readDenseBlocksAligned)
open FrameEncoding.RetainedPair (fanout concatTime)
open FrameWordScans (recordStream)
open private readHeaderEntry_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private flattened flattenedInput_time
  readDense_flatten flatten_rows
  matchWidth
  tailUnaryTime
  scanProfile scanProfile_time profileIterate
  initProfile finishProfile finishProfile_time
  plainReports plainReports_recordStream
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

private def profileFields (flat : SpaceHeader) : Word :=
  flat.flatMap AffineHeaderScansSpec.writeHeaderEntry

private def blockScanInput (p : SpaceHeader × Word) : Word :=
  unary p.1.length ++ pairWords (profileFields p.1) p.2

private theorem blockScanInput_time :
    polyTime (productWire writeSpaceHeader id) id blockScanInput := by
  have parse := keepTime (pairSecond writeSpaceHeader id)
    (polyTime_comp (pairFirst writeSpaceHeader id)
      (reencode writeSpaceHeader (fun _ => rfl) (fun _ => rfl) parseUnary_time))
  have out : polyTime (productWire id (productWire unary id)) id
      (fun p : Word × Nat × Word => unary p.2.1 ++ pairWords p.2.2 p.1) := by
    have first := pairFirst id (productWire unary id)
    have rest := pairSecond id (productWire unary id)
    have count := polyTime_comp rest (pairFirst unary id)
    have frame := polyTime_comp (productTime (polyTime_comp rest (pairSecond unary id)) first)
      TopicsUA.CSP.pairWords_polyTime
    exact append_time count frame
  have h := polyTime_comp parse (runOptional out)
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨profile, bits⟩
  have hread : readUnary (writeSpaceHeader profile) = some (profile.length, profileFields profile) :=
    readUnary_exact.mpr rfl
  change _ = (((readUnary (writeSpaceHeader profile)).map fun a => (bits, a)).map
    fun p => unary p.2.1 ++ pairWords p.2.2 p.1).getD []
  rw [hread]
  rfl

private def chooseBlock (q : SpaceHeader) (key : Nat) (block : List Nat) : Word :=
  ((matchWidth q key).map fun _ => block.flatMap unary).getD []

private theorem scanBlockList (q flat : SpaceHeader) (bits : Word) :
    readList (keepBlock q) flat.length (pairWords (profileFields flat) bits) =
      (readVectorBlocks flat bits).map fun (blocks, rest) =>
        ((flat.zip blocks).map fun p => chooseBlock q p.1.1 p.2, pairWords [] rest) := by
  induction flat generalizing bits with
  | nil => rfl
  | cons entry entries ih =>
    obtain ⟨key,n⟩ := entry
    have hp := (TopicsUA.CSP.unpairWords_exact _ _ _).mpr
      (rfl : pairWords (profileFields ((key,n) :: entries)) bits =
        pairWords (profileFields ((key,n) :: entries)) bits)
    have he : AffineHeaderScansSpec.readHeaderEntry (profileFields ((key,n) :: entries)) =
        some ((key,n), profileFields entries) :=
      readHeaderEntry_exact.mpr rfl
    have block : keepBlock q (pairWords (profileFields ((key,n) :: entries)) bits) =
        (readResidues key n bits).map fun p =>
          (chooseBlock q key p.1, pairWords (profileFields entries) p.2) := by
      unfold keepBlock readBlockHead
      simp only [hp, he, readResiduesWord, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def]
      cases readResidues key n bits <;> rfl
    rw [List.length_cons, readList, block, AffineArrayScansSpec.readVectorBlocks]
    cases hv : readResidues key n bits with
    | none => rfl
    | some p =>
      obtain ⟨vals,tail⟩ := p
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
      rw [ih]
      cases readVectorBlocks entries tail with
      | none => rfl
      | some r => cases r; rfl

private def filteredDense (p : SpaceHeader × DenseProfile × Word) : Option Word := do
  let (blocks, _) ← readVectorBlocks (flattened p.2.1) p.2.2
  pure (((flattened p.2.1).zip blocks).flatMap fun r => chooseBlock p.1 r.1.1 r.2)

/-- The counted scan retains the quotient header and advances through both the
flattened block profile and the dense bytes. Each step bounds the new report and
unread suffix by the input length. -/
private theorem filteredDense_time :
    polyTime (productWire writeSpaceHeader (productWire writeDenseProfile id))
      (optionWire id) filteredDense := by
  let input := productWire writeSpaceHeader (productWire writeDenseProfile id)
  let flat := productWire writeSpaceHeader id
  have flatten : polyTime (productWire writeDenseProfile id) flat
      (fun p : DenseProfile × Word => (flattened p.1, p.2)) := flattenedInput_time
  have prepare := productTime (pairFirst writeSpaceHeader (productWire writeDenseProfile id))
    (polyTime_comp (pairSecond writeSpaceHeader (productWire writeDenseProfile id))
      (polyTime_comp flatten blockScanInput_time))
  have check := polyTime_comp prepare (scanProfile_time keepBlock keepBlock_bounds keepBlock_time)
  have first : polyTime optionalPair (optionWire id)
      (Option.map (Prod.fst : Word × Word → Word)) :=
    reencode id (fun p => by cases p <;> rfl) (fun _ => rfl) (mapTime (pairFirst id id))
  have h := polyTime_comp check (polyTime_comp finishProfile_time
    (polyTime_comp first (mapTime tailUnaryTime)))
  refine reencode id (ec := input) (fun _ => rfl) ?_ h
  rintro ⟨q, profile, bits⟩
  simp only [id_eq, Function.comp_def, Option.map_map]
  change optionWire id (filteredDense (q, profile, bits)) =
    optionWire id ((finishProfile (scanProfile keepBlock
      (q, blockScanInput (flattened profile, bits)))).map (
        fun p => ((readUnary p.1).map Prod.snd).getD []))
  unfold scanProfile initProfile blockScanInput
  rw [show readUnary (unary (flattened profile).length ++
    pairWords (profileFields (flattened profile)) bits) =
    some ((flattened profile).length, pairWords (profileFields (flattened profile)) bits) from
    readUnary_exact.mpr rfl]
  rw [profileIterate]
  simp only [Option.bind_some, scanBlockList]
  unfold filteredDense
  cases hv : readVectorBlocks (flattened profile) bits with
  | none => rfl
  | some result =>
    obtain ⟨blocks, rest⟩ := result
    let rows := ((flattened profile).zip blocks).map fun r => chooseBlock q r.1.1 r.2
    change optionWire id (some (rows.flatten)) =
      optionWire id (some (((readUnary (plainReports ([] ++ recordStream rows))).map
        Prod.snd).getD []))
    rw [List.nil_append, plainReports_recordStream]
    unfold AffineArrayScansSpec.encodeEquationList
    rw [show readUnary (unary rows.length ++ rows.flatten) =
      some (rows.length, rows.flatten) from readUnary_exact.mpr rfl]
    rfl

private theorem chooseBlock_eq (q : SpaceHeader) (key : Nat) (block : List Nat) :
    chooseBlock q key block =
      if q.any (fun p => p.1 == key) then block.flatMap unary else [] := by
  unfold chooseBlock matchWidth
  cases h : q.find? (fun p => p.1 == key) with
  | none =>
    have hn := List.find?_eq_none.mp h
    have hf : q.any (fun p => p.1 == key) = false := List.any_eq_false.mpr hn
    simp [hf]
  | some entry =>
    have hf : q.any (fun p => p.1 == key) = true :=
      List.any_eq_true.mpr ⟨entry, List.mem_of_find?_eq_some h, List.find?_some (p := fun p : Nat × Nat => p.1 == key) h⟩
    simp [hf]

private theorem filteredDense_agrees (q parameter newParameter : SpaceHeader) (bits : Word)
    (blocks : List (List (List Nat))) (tail : Word)
    (h : readDenseBlocks newParameter parameter bits = some (blocks,tail)) :
    filteredDense (q, alignDenseProfile newParameter parameter, bits) =
      some (((parameter.zip blocks).filter (fun r => q.any (fun p => p.1 == r.1.1))).flatMap
        (fun r => writeVectorBlocks r.2)) := by
  unfold filteredDense
  rw [readDense_flatten, show readDenseBlocksAligned (alignDenseProfile newParameter parameter) bits =
    some (blocks,tail) from h]
  simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.some.injEq]
  clear h bits tail
  induction parameter generalizing blocks with
  | nil => simp [alignDenseProfile, flattened]
  | cons entry entries ih =>
    obtain ⟨key,n⟩ := entry
    cases blocks with
    | nil => simp [alignDenseProfile, flattened]
    | cons block blocks =>
      change chooseBlock q key block.flatten ++
        (((flattened (alignDenseProfile newParameter entries)).zip
          (blocks.map List.flatten)).flatMap fun r => chooseBlock q r.1.1 r.2) = _
      rw [ih, chooseBlock_eq, flatten_rows]
      cases hkey : q.any (fun p => p.1 == key) <;>
        simp [hkey, writeVectorBlocks]

end CompositionFilter

section ComposeRequest

open AffineRefinementTimeSpec
  (composeRequestWord readChartWord readEliminationChart refinementBlocks ComposeRequestWordTime)
open AffineArrayScansSpec (DenseProfile)
open FrameEncoding.RetainedPair (concatTime)

private def composeTriple (m : Nat) (p : Word × Word × Word) : Word :=
  (do
    let q ← readQuotientWord m p.1
    let (parameter, oldDense) ← readChartWord m q.space p.2.1
    let bits ← eliminationPayload p.2.2
    let (newParameter, denseBits) ← readEliminationChart parameter bits
    let row ← filteredDense (q.space, alignDenseProfile newParameter parameter, denseBits)
    pure (unary 3 ++ writeSpaceHeader q.space ++
      (q.space.flatMap fun p : Nat × Nat => unary (blockWidth newParameter p.1)) ++
      (q.space.flatMap fun p : Nat × Nat => unary (blockWidth parameter p.1)) ++
      writeDenseBlocks oldDense ++ row)).getD []

private theorem composeTriple_time (m : Nat) (hq : QuotientHeaderReplyTime) :
    polyTime AffineArrayScans.adapterTripleEncoding id (composeTriple m) := by
  let words := productWire (id : Word → Word) id
  let headerWord := productWire writeSpaceHeader (id : Word → Word)
  let e₁ := productWire words writeSpaceHeader
  let e₂ := productWire headerWord headerWord
  let e₃ := productWire (productWire writeSpaceHeader headerWord) headerWord
  let hQuot := readQuotientHeader_time hq m
  have start := keepTime (pairSecond id words) (polyTime_comp (pairFirst id words) hQuot)
  have chart : polyTime e₁ (optionWire e₂) (fun p : (Word × Word) × SpaceHeader =>
      (readChartWord m p.2 p.1.1).map fun r => ((p.2,p.1.2), r.1,writeDenseBlocks r.2)) := by
    have q := pairSecond words writeSpaceHeader
    have w := pairFirst words writeSpaceHeader
    have h := keepTime (productTime q (polyTime_comp w (pairSecond id id)))
      (polyTime_comp (productTime q (polyTime_comp w (pairFirst id id)))
        (readChartReply_time alignedProfile_time m))
    refine reencode id (fun _ => rfl) ?_ h
    intro p
    simp [Function.comp_def, Option.map_map, e₂, headerWord]
  have newChart : polyTime e₂ (optionWire e₃)
      (fun p : (SpaceHeader × Word) × (SpaceHeader × Word) => do
        let bits ← eliminationPayload p.1.2
        let new ← readEliminationChart p.2.1 bits
        pure ((p.1.1,p.2),new)) := by
    have l := pairFirst headerWord headerWord
    have r := pairSecond headerWord headerWord
    have packed := productTime (polyTime_comp l (pairFirst writeSpaceHeader id)) r
    have ambient := polyTime_comp r (pairFirst writeSpaceHeader id)
    have bits := polyTime_comp (polyTime_comp l (pairSecond writeSpaceHeader id))
      eliminationPayload_time
    have h := keepTime packed (bindTime (keepTime ambient bits)
      (readEliminationChart_time alignedProfile_time))
    refine reencode id (fun _ => rfl) ?_ h
    intro p
    simp only [id_eq, Function.comp_apply, Option.bind_eq_bind]
    cases eliminationPayload p.1.2 with
    | none => rfl
    | some bits =>
      cases hn : readEliminationChart p.2.1 bits <;> simp [hn, e₃, headerWord]
  let finish (p : (SpaceHeader × SpaceHeader × Word) × (SpaceHeader × Word)) : Word :=
    ((filteredDense (p.1.1, alignDenseProfile p.2.1 p.1.2.1, p.2.2)).map fun row =>
      unary 3 ++ writeSpaceHeader p.1.1 ++
        (p.1.1.flatMap fun q => unary (blockWidth p.2.1 q.1)) ++
        (p.1.1.flatMap fun q => unary (blockWidth p.1.2.1 q.1)) ++
        p.1.2.2 ++ row).getD []
  have done : polyTime e₃ id finish := by
    let eLeft := productWire writeSpaceHeader headerWord
    have l := pairFirst eLeft headerWord
    have r := pairSecond eLeft headerWord
    have q := polyTime_comp l (pairFirst writeSpaceHeader headerWord)
    have p := polyTime_comp l (polyTime_comp (pairSecond writeSpaceHeader headerWord)
      (pairFirst writeSpaceHeader id))
    have old := polyTime_comp l (polyTime_comp (pairSecond writeSpaceHeader headerWord)
      (pairSecond writeSpaceHeader id))
    have np := polyTime_comp r (pairFirst writeSpaceHeader id)
    have data := polyTime_comp r (pairSecond writeSpaceHeader id)
    have profile := polyTime_comp (productTime np p) alignedProfile_time
    have row := polyTime_comp (productTime q (productTime profile data)) filteredDense_time
    have widths₁ := polyTime_comp (productTime np q) alignedWidths_time
    have widths₂ := polyTime_comp (productTime p q) alignedWidths_time
    have requestHeader := polyTime_comp (append_time q (append_time widths₁ (append_time widths₂ old)))
      (prependTime (unary 3))
    have h := polyTime_comp (keepTime requestHeader row) (runOptional concatTime)
    refine reencode id (fun _ => rfl) ?_ h
    intro a
    unfold finish
    simp only [id_eq, Function.comp_def]
    cases filteredDense (a.1.1, alignDenseProfile a.2.1 a.1.2.1, a.2.2) <;>
      simp [List.append_assoc]
  have h := polyTime_comp (bindTime (bindTime start chart) newChart) (runOptional done)
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨quotient, chartWord, result⟩
  simp only [id_eq, Function.comp_def, composeTriple, finish, Option.bind_eq_bind]
  cases hQ : readQuotientWord m quotient with
  | none => rfl
  | some q =>
    simp only [Option.map_some, Option.bind_some]
    cases hc : readChartWord m q.space chartWord with
    | none => rfl
    | some p =>
      obtain ⟨parameter, dense⟩ := p
      simp only [Option.map_some, Option.bind_some]
      cases hr : eliminationPayload result with
      | none => rfl
      | some bits =>
        simp only [Option.bind_some]
        cases hn : readEliminationChart parameter bits with
        | none => rfl
        | some d =>
          obtain ⟨newParameter, denseBits⟩ := d
          simp only [Option.bind_some]
          cases hrow : filteredDense
              (q.space, alignDenseProfile newParameter parameter, denseBits) <;>
            simp [hrow]

private theorem eliminationChart_dense {ambient params : SpaceHeader} {bits dense : Word}
    (h : readEliminationChart ambient bits = some (params,dense)) :
    ∃ rows, readDenseBlocks params ambient dense = some (rows, []) := by
  unfold readEliminationChart at h
  obtain ⟨⟨p,d⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rows, tail⟩, hr, h⟩ := Option.bind_eq_some_iff.mp h
  cases tail with
  | cons => contradiction
  | nil =>
    cases Option.some.inj h
    exact ⟨rows, hr⟩

theorem composeRequestWord_time_conditional :
    QuotientHeaderReplyTime → ReadQuotientPartsTime → ReadQuotientWordExact →
      ReadQuotientWordSound → ReadQuotientWordTime → ComposeRequestWordTime := by
  intro ht _ hex _ _ m _
  have h := AffineArrayScans.withAdapterTriple_time (composeTriple_time m ht)
  refine reencode id (fun _ => rfl) ?_ h
  intro w
  change composeRequestWord m w =
    ((AffineArrayScansSpec.parseAdapterTriple w).map (composeTriple m)).getD []
  simp only [composeRequestWord, AffineArrayScansSpec.parseAdapterTriple,
    Option.bind_eq_bind, Option.pure_def]
  cases h₁ : TimeModelSpec.unpairWords w with
  | none => rfl
  | some first =>
    obtain ⟨quotient, saved⟩ := first
    simp only [Option.bind_some]
    cases h₂ : TimeModelSpec.unpairWords saved with
    | none => rfl
    | some pair =>
      obtain ⟨chart, result⟩ := pair
      simp only [Option.bind_some, Option.map_some, Option.getD_some, composeTriple,
        Option.bind_eq_bind, Option.pure_def]
      cases hq : readQuotientWord m quotient with
      | none => rfl
      | some q =>
        simp only [Option.bind_some]
        cases hc : readChartWord m q.space chart with
        | none => rfl
        | some old =>
          obtain ⟨parameter, oldDense⟩ := old
          simp only [Option.bind_some]
          rcases result with _ | ⟨_ | _, _ | ⟨_ | _, bits⟩⟩ <;> try rfl
          simp only [eliminationPayload, Option.bind_some]
          cases he : readEliminationChart parameter bits with
          | none => rfl
          | some data =>
            obtain ⟨newParameter, dense⟩ := data
            obtain ⟨rows, hd⟩ := eliminationChart_dense he
            have hor := ((hex m quotient q).mp hq).1.1.1
            have hor' := readChartWord_ordered hc
            have hl := readDenseBlocks_length newParameter parameter dense rows [] hd
            simp only [Option.bind_some]
            rw [hd, filteredDense_agrees q.space parameter newParameter dense rows [] hd,
              ← refinementBlocks_ordered q.space parameter rows hor hor' hl]
            rfl

end ComposeRequest

end TopicsUA.CSP.Runtime.AffineRefinementTime

theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«composeRequestWord_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTimeSpec».«ComposeRequestWordTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«composeRequestWord_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«pullRequestWord_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTimeSpec».«PullRequestWordTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«pullRequestWord_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«refinementEliminateWord_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTimeSpec».«RefinementEliminateWordTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«refinementEliminateWord_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«storeCompositionWord_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTimeSpec».«StoreCompositionWordTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineRefinementTime».«storeCompositionWord_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
