import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineLiftingRequestTime
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineQuotientScans
namespace TopicsUA.CSP.Runtime.AffineLiftingRequestTime

open TimeModelSpec (Word unary optionalPair separatePair polyTime)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader)
open AffineArrayScansSpec (adapterTripleEncoding parseAdapterTriple readVectorBlocksWord)
open AffineQuotientScansSpec
open AffineLiftingRequestTimeSpec
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)


private def fieldPair {A B : Type} (ea : A → Word) (eb : B → Word) (p : A × B) : Word :=
  separatePair (ea p.1, eb p.2)

private def tagged {A : Type} (ea : A → Word) (o : Option A) : Word :=
  (o.map (fun a => true :: ea a)).getD []

private theorem fieldId {A : Type} (ea : A → Word) : polyTime ea ea id :=
  reencode ea (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp FrameEncoding.RetainedPair.duplicateTime FrameEncoding.RetainedPair.secondTime)

private theorem firstField {A B : Type} {ea : A → Word} {eb : B → Word} :
    polyTime (fieldPair ea eb) ea Prod.fst :=
  reencode (fun p : A × B => (ea p.1, eb p.2)) (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp FrameEncoding.RetainedPair.swapTime FrameEncoding.RetainedPair.secondTime)

private theorem secondField {A B : Type} {ea : A → Word} {eb : B → Word} :
    polyTime (fieldPair ea eb) eb Prod.snd :=
  reencode (fun p : A × B => (ea p.1, eb p.2)) (fun _ => rfl) (fun _ => rfl)
    FrameEncoding.RetainedPair.secondTime

private theorem pairFields {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : A → C} (hf : polyTime ea eb f) (hg : polyTime ea ec g) :
    polyTime ea (fieldPair eb ec) (fun a => (f a, g a)) :=
  reencode id (fun _ => rfl) (fun _ => rfl) (FrameEncoding.RetainedPair.fanout hf hg)

private theorem retainSome {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : A → Option C} (hf : polyTime ea eb f) (hg : polyTime ea (tagged ec) g) :
    polyTime ea (tagged (fieldPair eb ec)) (fun a => (g a).map fun c => (f a, c)) := by
  have hpromote : polyTime (fieldPair eb (tagged ec)) (tagged (fieldPair eb ec))
      (fun p : B × Option C => p.2.map fun c => (p.1, c)) := by
    apply reencode (fun p : B × Option C => (eb p.1, p.2)) ?_ ?_
      (FrameEncoding.RetainedPair.promoteEncodedTime ec)
    · rintro ⟨b, o⟩
      cases o <;> rfl
    · rintro ⟨b, o⟩
      cases o <;> rfl
  exact polyTime_comp (pairFields hf hg) hpromote

private theorem bindTagged {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → Option B} {g : B → Option C}
    (hf : polyTime ea (tagged eb) f) (hg : polyTime eb (tagged ec) g) :
    polyTime ea (tagged ec) (fun a => (f a).bind g) := by
  have h := polyTime_comp hf (FrameEncoding.RetainedPair.runOptional hg)
  apply reencode id (fun _ => rfl) ?_ h
  intro a
  cases ha : f a <;> simp [Function.comp_def, ha, tagged]

private theorem finishTagged {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (hf : polyTime ea eb f) :
    polyTime (tagged ea) id (fun o : Option A => (o.map (eb ∘ f)).getD []) :=
  FrameEncoding.RetainedPair.runOptional hf

private theorem withQuotientHeader_time (hHeader : QuotientHeaderReplyTime) (m : Nat)
    {f : (Word × SpaceHeader) × (Word × Word) → Word}
    (hf : polyTime (fieldPair (fieldPair id writeSpaceHeader) (fieldPair id id)) id f) :
    polyTime AffineArrayScansSpec.adapterTripleEncoding id (fun p : Word × Word × Word =>
      ((readQuotientWord m p.1).map fun q => f ((p.1, q.space), p.2)).getD []) := by
  let e : Word × Word × Word → Word := fieldPair id (fieldPair id id)
  let header (p : Word × Word × Word) := (readQuotientWord m p.1).map
    AffineQuotientScansSpec.QuotientRecord.space
  have hhead : polyTime id (tagged writeSpaceHeader)
      (fun w => (readQuotientWord m w).map AffineQuotientScansSpec.QuotientRecord.space) := by
    apply reencode id (fun _ => rfl) ?_ (hHeader m)
    intro w
    cases hw : readQuotientWord m w <;> simp [tagged, quotientHeaderReply, FrameWordScansSpec.reply, hw]
  have hh : polyTime e (tagged writeSpaceHeader) header :=
    polyTime_comp (firstField (ea := id) (eb := fieldPair id id)) hhead
  have hcollect := retainSome (fieldId e) hh
  have hfst : polyTime (fieldPair e writeSpaceHeader) id
      (fun p : (Word × Word × Word) × SpaceHeader => p.1.1) :=
    polyTime_comp firstField (firstField (ea := id) (eb := fieldPair id id))
  have hsnd : polyTime (fieldPair e writeSpaceHeader) (fieldPair id id)
      (fun p : (Word × Word × Word) × SpaceHeader => p.1.2) :=
    polyTime_comp firstField (secondField (ea := id) (eb := fieldPair id id))
  have harrange := pairFields (pairFields hfst (secondField (ea := e) (eb := writeSpaceHeader))) hsnd
  have h := polyTime_comp hcollect (finishTagged (polyTime_comp harrange hf))
  apply reencode id (fun _ => rfl) ?_ h
  intro p
  cases hp : readQuotientWord m p.1 <;> simp [Function.comp_def, header, hp]

section SelectionScans

open FrameEncoding.RetainedPair
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp)
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private completePairTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private splitPrefix_eq successfulPayload takeSuccessfulPayload_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans

private def completeField : Option (Word × Word) → Option Word
  | some (field, []) => some field
  | _ => none

private theorem completeField_time :
    polyTime optionalPair FrameWordScansSpec.reply completeField := by
  have hc := polyTime_comp (pairFirst (id : Word → Word) (id : Word → Word))
    (prependTime [true])
  have hfield : polyTime optionalPair id (fun p : Option (Word × Word) =>
      (p.map fun q => true :: q.1).getD []) :=
    reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (runOptional hc)
  refine reencode id (fun _ => rfl) ?_
    (polyTime_comp (fanout hfield completePairTag_time) selectPayloadTime)
  rintro (_ | ⟨field, _ | ⟨bit, tail⟩⟩) <;> rfl

private theorem eliminationChartHeader_selected (header : SpaceHeader) (bits : Word) :
    AffineArrayScansSpec.eliminationChartHeader header bits =
      if maskLength header ≤ bits.length then
        some (selectedHeader header bits, bits.drop (maskLength header))
      else none := by
  induction header generalizing bits with
  | nil => simp [AffineArrayScansSpec.eliminationChartHeader, maskLength, selectedHeader]
  | cons entry header ih =>
    obtain ⟨prime, width⟩ := entry
    have hsum : maskLength ((prime, width) :: header) = width + maskLength header :=
      rfl
    change (do
      let (selected, rest) ← TimeModelSpec.splitPrefix width bits
      let (shape, tail) ← AffineArrayScansSpec.eliminationChartHeader header rest
      pure ((prime, (selected.filter id).length) :: shape, tail)) = _
    rw [splitPrefix_eq, hsum]
    by_cases hwidth : width ≤ bits.length
    · simp only [hwidth, ite_true, selectedHeader, ih]
      by_cases htail : maskLength header ≤ bits.length - width
      · have htotal : width + maskLength header ≤ bits.length := by omega
        simp [htotal, htail]
      · have htotal : ¬ width + maskLength header ≤ bits.length := by omega
        simp [htotal, htail]
    · have htotal : ¬ width + maskLength header ≤ bits.length := by omega
      simp [hwidth, htotal]

private theorem selectHeader_time :
    polyTime (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      (fun r : Option SpaceHeader => FrameWordScansSpec.reply (r.map writeSpaceHeader))
      (fun p => if p.2.length = maskLength p.1 then some (selectedHeader p.1 p.2) else none) := by
  let completeHeader : Option (SpaceHeader × Word) → Option SpaceHeader
    | some (header, []) => some header
    | _ => none
  have hcomplete :
      polyTime AffineArrayScans.FreeMaskScan.outputWord
        (fun r : Option SpaceHeader => FrameWordScansSpec.reply (r.map writeSpaceHeader))
        completeHeader := by
    refine reencode
      (fun r : Option (SpaceHeader × Word) => r.map fun p => (writeSpaceHeader p.1, p.2))
      (fun _ => rfl) ?_ completeField_time
    rintro (_ | ⟨header, _ | ⟨bit, tail⟩⟩) <;> rfl
  refine reencode (id : SpaceHeader × Word → SpaceHeader × Word) (fun _ => rfl) ?_
    (polyTime_comp AffineArrayScans.FreeMaskScan.eliminationChartHeader_time hcomplete)
  rintro ⟨header, bits⟩
  simp only [Function.comp_apply, id_eq, eliminationChartHeader_selected]
  by_cases hfit : maskLength header ≤ bits.length
  · by_cases hlen : bits.length = maskLength header
    · have hdrop : bits.drop (maskLength header) = [] :=
        List.drop_eq_nil_of_le (by omega)
      simp [hlen, hdrop, completeHeader]
    · have hdrop : bits.drop (maskLength header) ≠ [] := by
        intro h
        have h' := congrArg List.length h
        simp at h'
        omega
      cases he : bits.drop (maskLength header) with
      | nil => exact (hdrop he).elim
      | cons bit tail => simp [hlen, hfit, completeHeader]
  · have hlen : bits.length ≠ maskLength header := by omega
    simp [hfit, hlen, completeHeader]

private theorem readVectorResult_time :
    polyTime (fun p : SpaceHeader × Word => separatePair (writeSpaceHeader p.1, p.2))
      FrameWordScansSpec.reply (fun p => readVectorResult p.1 p.2) := by
  have htag : polyTime id (tagged id) successfulPayload := by
    refine reencode id (fun _ => rfl) ?_ takeSuccessfulPayload_time
    rintro (_ | ⟨bit, tail⟩)
    · rfl
    cases bit <;> rfl
  have hresult := retainSome (pairFirst writeSpaceHeader (id : Word → Word))
    (polyTime_comp (pairSecond writeSpaceHeader (id : Word → Word)) htag)
  have hfinish : polyTime (fieldPair writeSpaceHeader (id : Word → Word))
      (tagged id) (completeField ∘ readVectorBlocksWord) := by
    refine reencode id (fun _ => rfl) ?_
      (polyTime_comp AffineArrayScans.readVectorBlocks_time completeField_time)
    intro p
    cases hp : completeField (readVectorBlocksWord p) <;>
      simp [hp, tagged, FrameWordScansSpec.reply]
  refine reencode (id : SpaceHeader × Word → SpaceHeader × Word) (fun _ => rfl) ?_
    (bindTagged hresult hfinish)
  rintro ⟨header, _ | ⟨bit, payload⟩⟩
  · rfl
  cases bit
  · rfl
  change FrameWordScansSpec.reply (readVectorResult header (true :: payload)) =
    tagged id (completeField (readVectorBlocksWord (header, payload)))
  cases h : AffineArrayScansSpec.readVectorBlocks header payload with
  | none => simp [readVectorResult, readProperVector, readVectorBlocksWord, h, completeField,
      tagged, FrameWordScansSpec.reply]
  | some p =>
    obtain ⟨blocks, tail⟩ := p
    cases tail with
    | nil =>
      have he : payload = AffineArrayScansSpec.writeVectorBlocks blocks := by
        simpa using AffineArrayScans.readVectorBlocks_splits h
      simpa [readVectorResult, readProperVector, readVectorBlocksWord, h, completeField,
        tagged, FrameWordScansSpec.reply] using he
    | cons bit tail =>
      simp [readVectorResult, readProperVector, readVectorBlocksWord, h, completeField,
        tagged, FrameWordScansSpec.reply]

end SelectionScans

section PrepareSelection

open FrameEncoding.RetainedPair (reencode selectPayload selectPayloadTime concatTime)
open FrameWordScans (polyTime_comp)
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem prepareSelectionOnHeader_time :
    polyTime (fieldPair (fieldPair id writeSpaceHeader) (fieldPair id id)) id
      (fun p : (Word × SpaceHeader) × (Word × Word) =>
        if p.2.1.length ≠ maskLength p.1.2 then []
        else ((readVectorResult p.1.2 p.2.2).map fun y =>
          unary 7 ++ writeSpaceHeader p.1.2 ++ p.2.1 ++ y).getD []) := by
  let enc := fieldPair (fieldPair id writeSpaceHeader) (fieldPair id id)
  have hh : polyTime enc writeSpaceHeader
      (fun p : (Word × SpaceHeader) × (Word × Word) => p.1.2) :=
    polyTime_comp firstField secondField
  have hs : polyTime enc id
      (fun p : (Word × SpaceHeader) × (Word × Word) => p.2.1) :=
    polyTime_comp secondField firstField
  have hr : polyTime enc id
      (fun p : (Word × SpaceHeader) × (Word × Word) => p.2.2) :=
    polyTime_comp secondField secondField
  have hvalid := polyTime_comp (pairFields hh hs) selectHeader_time
  have hp := polyTime_comp (pairFields hh hr) readVectorResult_time
  have hpoint : polyTime enc (tagged id)
      (fun p : (Word × SpaceHeader) × (Word × Word) => readVectorResult p.1.2 p.2.2) := by
    refine reencode id (fun _ => rfl) ?_ hp
    intro p
    cases hread : readVectorResult p.1.2 p.2.2 <;>
      simp [hread, tagged, FrameWordScansSpec.reply]
  have happend : polyTime (fieldPair writeSpaceHeader (id : Word → Word)) id
      (fun p : SpaceHeader × Word => writeSpaceHeader p.1 ++ p.2) :=
    reencode (fun p : SpaceHeader × Word => (writeSpaceHeader p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) concatTime
  have hpref := polyTime_comp (polyTime_comp (pairFields hh hs) happend)
    (prependTime (unary 7))
  have hrequest := polyTime_comp (retainSome hpref hpoint) (finishTagged concatTime)
  have h := polyTime_comp (FrameEncoding.RetainedPair.fanout hrequest hvalid) selectPayloadTime
  refine reencode id (fun _ => rfl) ?_ h
  rintro ⟨⟨quotient, head⟩, bits, result⟩
  by_cases hlen : bits.length = maskLength head
  · cases hread : readVectorResult head result <;>
      simp [Function.comp_def, selectPayload, hlen, hread, FrameWordScansSpec.reply,
        List.append_assoc]
  · simp [Function.comp_def, selectPayload, hlen, FrameWordScansSpec.reply]

theorem prepareSelection_time_conditional :
    QuotientHeaderReplyTime → ReadQuotientPartsTime → ReadQuotientWordExact →
      ReadQuotientWordSound → ReadQuotientWordTime → PrepareSelectionTime := by
  intro hHeader _ _ _ _ m _
  have h := AffineArrayScans.withAdapterTriple_time
    (withQuotientHeader_time hHeader m prepareSelectionOnHeader_time)
  refine reencode id (fun _ => rfl) ?_ h
  intro input
  change prepareSelection m input =
    ((parseAdapterTriple input).map fun p =>
      ((readQuotientWord m p.1).map fun q =>
        if p.2.1.length ≠ maskLength q.space then []
        else ((readVectorResult q.space p.2.2).map fun y =>
          unary 7 ++ writeSpaceHeader q.space ++ p.2.1 ++ y).getD []).getD []).getD []
  cases htriple : parseAdapterTriple input with
  | none => simp [prepareSelection, htriple]
  | some p =>
    obtain ⟨quotient, bits, result⟩ := p
    cases hq : readQuotientWord m quotient with
    | none => simp [prepareSelection, htriple, hq]
    | some q =>
      by_cases hlen : bits.length = maskLength q.space
      · cases hy : readVectorResult q.space result <;>
          simp [prepareSelection, htriple, hq, hlen, hy]
      · simp [prepareSelection, htriple, hq, hlen]

end PrepareSelection

private theorem appendFields {A : Type} {ea : A → Word} {f g : A → Word}
    (hf : polyTime ea id f) (hg : polyTime ea id g) :
    polyTime ea id (fun p => f p ++ g p) :=
  polyTime_comp (pairFields hf hg) FrameEncoding.RetainedPair.concatTime

section Masks

open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

open AffineLiftingRequestTimeSpec (readVectorResult maskLength selectedHeader)
open AffineQuotientScansSpec
  (ReadQuotientPartsTime ReadQuotientWordExact ReadQuotientWordSound ReadQuotientWordTime)

private theorem prepareMasksCore_time :
    polyTime (fieldPair (fieldPair id writeSpaceHeader) (fieldPair id id)) id
      (fun p : (Word × SpaceHeader) × (Word × Word) =>
        (do
          if p.2.1.length ≠ maskLength p.1.2 then none else
            let x ← readVectorResult (selectedHeader p.1.2 p.2.1) p.2.2
            pure (unary 8 ++ p.1.1 ++ p.2.1 ++ x)).getD []) := by
  let e := fieldPair (fieldPair (id : Word → Word) writeSpaceHeader)
    (fieldPair (id : Word → Word) (id : Word → Word))
  let e' := fieldPair e writeSpaceHeader
  have hmask : polyTime e id (fun p => p.2.1) :=
    polyTime_comp secondField firstField
  have hq : polyTime e id (fun p => p.1.1) :=
    polyTime_comp firstField firstField
  have hresult : polyTime e id (fun p => p.2.2) :=
    polyTime_comp secondField secondField
  have hspace : polyTime e writeSpaceHeader (fun p => p.1.2) :=
    polyTime_comp firstField secondField
  have hselect : polyTime e (tagged writeSpaceHeader)
      (fun p => if p.2.1.length = maskLength p.1.2 then some (selectedHeader p.1.2 p.2.1) else none) := by
    have h : polyTime (fieldPair writeSpaceHeader id) (tagged writeSpaceHeader)
        (fun p : SpaceHeader × Word =>
          if p.2.length = maskLength p.1 then some (selectedHeader p.1 p.2) else none) := by
      apply reencode id (fun _ => rfl) ?_ selectHeader_time
      intro p
      by_cases hp : p.2.length = maskLength p.1 <;>
        simp [hp, tagged, FrameWordScansSpec.reply]
    exact polyTime_comp (pairFields hspace hmask) h
  have hprojected : polyTime e' (tagged id) (fun p => readVectorResult p.2 p.1.2.2) := by
    have h : polyTime (fieldPair writeSpaceHeader id) (tagged id)
        (fun p : SpaceHeader × Word => readVectorResult p.1 p.2) := by
      apply reencode id (fun _ => rfl) ?_ readVectorResult_time
      intro p
      cases hp : readVectorResult p.1 p.2 <;> simp [hp, tagged, FrameWordScansSpec.reply]
    exact polyTime_comp (pairFields secondField (polyTime_comp firstField hresult)) h
  have hbody : polyTime e' (tagged id)
      (fun p => (readVectorResult p.2 p.1.2.2).map fun x => unary 8 ++ p.1.1.1 ++ p.1.2.1 ++ x) := by
    let e'' := fieldPair e' (id : Word → Word)
    have hprefix : polyTime e'' id (fun p => p.1.1.1.1 ++ p.1.1.2.1) :=
      polyTime_comp (polyTime_comp firstField firstField) (appendFields hq hmask)
    have hpackage : polyTime e'' id
        (fun p => unary 8 ++ p.1.1.1.1 ++ p.1.1.2.1 ++ p.2) := by
      have h := polyTime_comp (appendFields hprefix secondField) (FrameEncoding.TableReplyParts.prependTime (unary 8))
      exact reencode id (fun _ => rfl) (fun p => by simp [List.append_assoc]) h
    have h := polyTime_comp (retainSome (fieldId e') hprojected)
      (FrameEncoding.RetainedPair.mapOptionalTime hpackage)
    apply reencode id (fun _ => rfl) ?_ h
    intro p
    cases hp : readVectorResult p.2 p.1.2.2 <;> simp [hp, tagged]
  have h := bindTagged (retainSome (fieldId e) hselect) hbody
  apply reencode id (fun _ => rfl) ?_
    (polyTime_comp h (finishTagged (fieldId (id : Word → Word))))
  intro p
  by_cases hp : p.2.1.length = maskLength p.1.2
  · cases hv : readVectorResult (selectedHeader p.1.2 p.2.1) p.2.2 <;> simp [hp, hv]
  · simp [hp]

/-- The mask request is timed, conditional on the shared quotient-reader results. -/
theorem prepareMasks_time_conditional :
    QuotientHeaderReplyTime → ReadQuotientPartsTime → ReadQuotientWordExact →
    ReadQuotientWordSound → ReadQuotientWordTime → AffineLiftingRequestTimeSpec.PrepareMasksTime := by
  intro hHeader _ _ _ _ m _
  have h := AffineArrayScans.withAdapterTriple_time (withQuotientHeader_time hHeader m prepareMasksCore_time)
  apply reencode id (fun _ => rfl) ?_ h
  intro input
  unfold AffineLiftingRequestTimeSpec.prepareMasks
  change _ = ((AffineArrayScansSpec.parseAdapterTriple input).map _).getD []
  cases htriple : AffineArrayScansSpec.parseAdapterTriple input with
  | none => rfl
  | some p =>
    rcases p with ⟨quotient, selected, result⟩
    cases hq : readQuotientWord m quotient <;> simp [hq]

end Masks

section MaskResult

open TimeModelSpec (Word unary readUnary unpairWords readList separatePair optionalPair polyTime)
open AffineHeaderScansSpec (SpaceHeader writeSpaceHeader readUnaryField)
open AffineQuotientScansSpec (QuotientRecord QuotientHeaderReplyTime ReadQuotientPartsTime
  ReadQuotientWordExact ReadQuotientWordSound ReadQuotientWordTime readQuotientWord)
open FrameEncoding.RetainedPair (reencode runOptional selectPayloadTime selectPayload)
open FrameEncoding.ScopeMask (pairFirst pairSecond)
open FrameWordScans (polyTime_comp recordStream)
open private readUnary_exact readUnary_encode splitPrefix_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private rowsInput
  scanProfile_time finishProfile_time
  scanProfile initProfile profileIterate
  finishProfile plainReports_recordStream
  successfulPayload takeSuccessfulPayload_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineArrayScans
open private equalWordsTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans
open private prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Retain only the count field of one verified counted record. -/
private def readCountField (readOne : SpaceHeader → Word → Option (Word × Word))
    (header : SpaceHeader) (input : Word) : Option (Word × Word) :=
  (readOne header input).map fun fields => (((readUnaryField input).map Prod.fst).getD [], fields.2)

private theorem readCountField_time
    (readOne : SpaceHeader → Word → Option (Word × Word))
    (ht : polyTime rowsInput optionalPair (fun p : SpaceHeader × Word => readOne p.1 p.2)) :
    polyTime rowsInput optionalPair
      (fun p : SpaceHeader × Word => readCountField readOne p.1 p.2) := by
  have hs : polyTime optionalPair id (fun x : Option (Word × Word) => (x.map Prod.fst).getD []) := by
    exact reencode id (fun r => by cases r <;> rfl) (fun r => by cases r <;> rfl)
      (runOptional (pairFirst (id : Word → Word) id))
  have hc := polyTime_comp (pairSecond writeSpaceHeader (id : Word → Word))
    (polyTime_comp AffineHeaderScans.readUnaryField_time hs)
  have ht' : polyTime rowsInput (tagged separatePair)
      (fun p : SpaceHeader × Word => readOne p.1 p.2) :=
    reencode id (fun _ => rfl) (fun p => by
      change tagged separatePair (readOne p.1 p.2) = optionalPair (readOne p.1 p.2)
      cases readOne p.1 p.2 <;> rfl) ht
  have hk := retainSome hc ht'
  have hp := FrameEncoding.RetainedPair.mapOptionalTime (pairFields
    (pairFirst (id : Word → Word) separatePair)
    (polyTime_comp (pairSecond (id : Word → Word) separatePair)
      (pairSecond (id : Word → Word) (id : Word → Word))))
  apply reencode id (fun _ => rfl) ?_ (polyTime_comp hk hp)
  rintro ⟨header, input⟩
  cases hr : readOne header input <;> simp [readCountField, hr, fieldPair, Function.comp_def] <;> rfl

private theorem readCountField_bounds
    (readOne : SpaceHeader → Word → Option (Word × Word))
    (bound : ∀ header input row tail, readOne header input = some (row, tail) →
      tail.length ≤ input.length) :
    ∀ header input row tail, readCountField readOne header input = some (row, tail) →
      row.length ≤ input.length ∧ tail.length ≤ input.length := by
  intro header input row tail h
  obtain ⟨⟨raw, unread⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
  change (((readUnaryField input).map Prod.fst).getD [], unread) = (row, tail) at he
  cases he
  refine ⟨?_, bound _ _ _ _ hr⟩
  cases hu : readUnary input with
  | none => simp [readUnaryField, hu]
  | some fields =>
    obtain ⟨n, rest⟩ := fields
    have hx := readUnary_exact.mp hu
    simpa [readUnaryField, hu] using (show (unary n).length ≤ input.length by
      rw [hx, List.length_append]
      omega)

private def readCounts (readOne : SpaceHeader → Word → Option (Word × Word))
    (p : SpaceHeader × Word) : Option Word := do
  let (n, rest) ← readUnary p.2
  let (rows, []) ← readList (readCountField readOne p.1) n rest | none
  pure (unary n ++ rows.flatten)

private theorem completeCountedFields_time :
    polyTime optionalPair (tagged id) completeField := by
  apply reencode id (fun _ => rfl) ?_ completeField_time
  intro r
  cases h : completeField r <;> simp [h, tagged, FrameWordScansSpec.reply]

private theorem readCounts_time
    (readOne : SpaceHeader → Word → Option (Word × Word))
    (ht : polyTime rowsInput optionalPair (fun p : SpaceHeader × Word => readOne p.1 p.2))
    (bound : ∀ header input row tail, readOne header input = some (row, tail) →
      tail.length ≤ input.length) :
    polyTime rowsInput (tagged id) (readCounts readOne) := by
  have h := polyTime_comp
    (scanProfile_time (readCountField readOne) (readCountField_bounds readOne bound)
      (readCountField_time readOne ht)) finishProfile_time
  apply reencode id (fun _ => rfl) ?_ (polyTime_comp h completeCountedFields_time)
  rintro ⟨header, input⟩
  change tagged id (readCounts readOne (header, input)) = tagged id
    (completeField (finishProfile (scanProfile (readCountField readOne) (header, input))))
  unfold readCounts scanProfile initProfile
  dsimp only
  cases hn : readUnary input with
  | none => rfl
  | some p =>
    obtain ⟨n, rest⟩ := p
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [profileIterate]
    cases hr : readList (readCountField readOne header) n rest with
    | none => simp [hr, finishProfile, completeField]
    | some p =>
      obtain ⟨rows, tail⟩ := p
      have hnrows : rows.length = n := readList_length _ hr
      cases tail <;> simp [hr, finishProfile, plainReports_recordStream,
        AffineArrayScansSpec.encodeEquationList, completeField, hnrows]

private def oneValueList (header : SpaceHeader) (input : Word) : Option (Word × Word) :=
  AffineArrayScansSpec.readCountedVectorsWord (header, input)

private theorem valueCounts_time : polyTime rowsInput (tagged id) (readCounts oneValueList) := by
  apply readCounts_time oneValueList AffineArrayScans.readCountedVectors_time
  intro header input row tail h
  obtain ⟨⟨vectors, rest⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
  change (unary vectors.length ++ vectors.flatMap AffineArrayScansSpec.writeVectorBlocks, rest) =
    (row, tail) at he
  cases he
  change AffineArrayScansSpec.readCountedVectors header input = some (vectors, tail) at hp
  rw [AffineArrayScans.readCountedVectors_splits hp, List.length_append]
  omega

private def oneMask (_ : SpaceHeader) (input : Word) : Option (Word × Word) :=
  unpairWords input

private theorem resultCounts_time : polyTime rowsInput (tagged id) (readCounts oneMask) := by
  apply readCounts_time oneMask (polyTime_comp (pairSecond writeSpaceHeader (id : Word → Word))
    TopicsUA.CSP.unpairWords_polyTime)
  intro header input row tail h
  change unpairWords input = some (row, tail) at h
  have hp := congrArg List.length ((TopicsUA.CSP.unpairWords_exact input row tail).mp h)
  rw [TopicsUA.CSP.pairWords_length] at hp
  omega

private theorem readList_encoded {α : Type}
    (readOne : Word → Option (α × Word)) (emit : α → Word)
    (xs : List α) (tail : Word)
    (valid : ∀ x ∈ xs, ∀ endBits, readOne (emit x ++ endBits) = some (x, endBits)) :
    readList readOne xs.length (xs.flatMap emit ++ tail) = some (xs, tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList]
    simp [valid x (by simp), ih (fun y hy => valid y (by simp [hy]))]

private theorem readVector_encoded (header : SpaceHeader) (blocks : List (List Nat))
    (hv : AffineQuotientScansSpec.ValidVector header blocks) (tail : Word) :
    AffineArrayScansSpec.readVectorBlocks header
      (AffineArrayScansSpec.writeVectorBlocks blocks ++ tail) = some (blocks, tail) := by
  induction header generalizing blocks tail with
  | nil =>
    cases blocks <;> first | rfl | cases hv
  | cons pn header ih =>
    obtain ⟨p, n⟩ := pn
    cases blocks with
    | nil => cases hv
    | cons xs blocks =>
      obtain ⟨hn, hs, hv⟩ := hv
      rw [show AffineArrayScansSpec.writeVectorBlocks (xs :: blocks) ++ tail =
          xs.flatMap unary ++ (AffineArrayScansSpec.writeVectorBlocks blocks ++ tail) by
        simp [AffineArrayScansSpec.writeVectorBlocks, List.append_assoc]]
      have he := readList_encoded (AffineArrayScansSpec.readResidue p) unary xs
        (AffineArrayScansSpec.writeVectorBlocks blocks ++ tail) (fun x hx _ =>
          AffineArrayScans.readResidue_exact.mpr ⟨hs x hx, rfl⟩)
      simp only [AffineArrayScansSpec.readVectorBlocks, AffineArrayScansSpec.readResidues,
        ← hn, he, ih blocks hv tail, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

private theorem valueList_readCountField (header : SpaceHeader)
    (vs : List (List (List Nat))) (tail : Word)
    (hv : ∀ v ∈ vs, AffineQuotientScansSpec.ValidVector header v) :
    readCountField oneValueList header (AffineQuotientScansSpec.writeCountedVectors vs ++ tail) =
      some (unary vs.length, tail) := by
  have hr := readList_encoded (AffineArrayScansSpec.readVectorBlocks header)
    AffineArrayScansSpec.writeVectorBlocks vs tail (fun v h endBits =>
      readVector_encoded header v (hv v h) endBits)
  simp [readCountField, oneValueList, AffineQuotientScansSpec.writeCountedVectors,
    AffineArrayScansSpec.readCountedVectorsWord, AffineArrayScansSpec.readCountedVectors,
    FrameEncodingSpec.readCounted, List.append_assoc, readUnary_encode, hr, readUnaryField]

private theorem readCounts_values (q : QuotientRecord) (m : Nat) (valid : q.Valid m) :
    readCounts oneValueList (q.space, unary q.values.length ++ q.valuesWord) =
      some (unary q.values.length ++ (q.values.map List.length).flatMap unary) := by
  have hrows :
    ∀ (xs : List (List (List (List Nat)))) (tail : Word),
      (∀ vs ∈ xs, ∀ v ∈ vs, AffineQuotientScansSpec.ValidVector q.space v) →
      readList (readCountField oneValueList q.space) xs.length
        (xs.flatMap AffineQuotientScansSpec.writeCountedVectors ++ tail) =
          some (xs.map (fun vs => unary vs.length), tail) := by
    intro xs
    induction xs with
    | nil => intros; rfl
    | cons vs xs ih =>
      intro tail hv
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, readList]
      simp [valueList_readCountField q.space vs _ (hv vs (by simp)),
        ih _ (fun ys hy => hv ys (by simp [hy]))]
  have h := hrows q.values [] valid.2.2.2
  simp [readCounts, readUnary_encode, AffineQuotientScansSpec.QuotientRecord.valuesWord,
    List.flatMap_def] at h ⊢
  rw [h]
  simp [Function.comp_def]

private theorem oneMask_at (header : SpaceHeader) (mask tail : Word) :
    readCountField oneMask header (TimeModelSpec.pairWords mask tail) =
      some (unary mask.length, tail) := by
  unfold readCountField oneMask
  rw [TopicsUA.CSP.unpairWords_pair]
  have hpre : readUnary (TimeModelSpec.pairWords mask tail) =
      some (mask.length, mask ++ tail) :=
    readUnary_exact.mpr (by simp [TimeModelSpec.pairWords, unary, List.append_assoc])
  rw [readUnaryField, hpre]
  rfl

private theorem readMaskCounts_iff (header : SpaceHeader) (counts : List Nat)
    (input tail : Word) :
    (∃ rows, readList (readCountField oneMask header) counts.length input = some (rows, tail) ∧
      rows.flatten = counts.flatMap unary) ↔
    ∃ masks, AffineLiftingRequestTimeSpec.readOwnerMasks counts input = some (masks, tail) := by
  induction counts generalizing input with
  | nil =>
    simp [readList, AffineLiftingRequestTimeSpec.readOwnerMasks]
  | cons n counts ih =>
    cases hu : unpairWords input with
    | none =>
      have hm : AffineLiftingRequestTimeSpec.readOwnerMasks (n :: counts) input = none := by
        unfold AffineLiftingRequestTimeSpec.readOwnerMasks
        change TimeModelSpec.unpairWords input = none at hu
        unfold TimeModelSpec.unpairWords at hu
        cases h : readUnary input with
        | none => simp
        | some pair =>
          obtain ⟨k, rest⟩ := pair
          by_cases hn : k = n
          · subst k
            have hsplit : TimeModelSpec.splitPrefix n rest = none := by
              simpa [h] using hu
            simp [hsplit]
          · simp [hn]
      simp [readList, hm, readCountField, oneMask, hu]
    | some pair =>
      obtain ⟨mask, rest⟩ := pair
      have hp := (TopicsUA.CSP.unpairWords_exact input mask rest).mp hu
      subst input
      have hpre : readUnary (TimeModelSpec.pairWords mask rest) =
          some (mask.length, mask ++ rest) :=
        readUnary_exact.mpr (by simp [TimeModelSpec.pairWords, unary, List.append_assoc])
      have hsplit : TimeModelSpec.splitPrefix mask.length (mask ++ rest) = some (mask, rest) :=
        splitPrefix_exact.mpr ⟨rfl, rfl⟩
      simp only [List.length_cons, readList, oneMask_at, Option.bind_eq_bind, Option.bind_some,
        AffineLiftingRequestTimeSpec.readOwnerMasks, hpre]
      by_cases hn : mask.length = n
      · subst n
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hsplit, Option.bind_some]
        constructor
        · rintro ⟨rows, hparse, hflat⟩
          obtain ⟨⟨xs, ending⟩, hs, he⟩ := Option.bind_eq_some_iff.mp hparse
          change some (unary mask.length :: xs, ending) = some (rows, tail) at he
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
          have hflat' : xs.flatten = counts.flatMap unary := by simpa using hflat
          obtain ⟨masks, hm⟩ := (ih rest).mp ⟨xs, hs, hflat'⟩
          exact ⟨mask :: masks, by simp [hm]⟩
        · rintro ⟨masks, hparse⟩
          obtain ⟨⟨ms, ending⟩, hm, he⟩ := Option.bind_eq_some_iff.mp hparse
          change some (mask :: ms, ending) = some (masks, tail) at he
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
          obtain ⟨rows, hr, hflat⟩ := (ih rest).mpr ⟨ms, hm⟩
          exact ⟨unary mask.length :: rows, by simp [hr], by simp [hflat]⟩
      · simp only [ne_eq, hn, not_false_eq_true, ↓reduceIte, reduceCtorEq, exists_const, iff_false]
        rintro ⟨rows, hparse, hflat⟩
        obtain ⟨⟨xs, ending⟩, _, he⟩ := Option.bind_eq_some_iff.mp hparse
        change some (unary mask.length :: xs, ending) = some (rows, tail) at he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
        simp only [List.flatten_cons, List.flatMap_cons] at hflat
        have hm := congrArg readUnary hflat
        simp only [readUnary_encode, Option.some.injEq, Prod.mk.injEq] at hm
        exact hn hm.1

private theorem readCounts_masks_iff (header : SpaceHeader) (counts : List Nat) (payload : Word) :
    readCounts oneMask (header, unary counts.length ++ payload) =
      some (unary counts.length ++ counts.flatMap unary) ↔
    ∃ masks, AffineLiftingRequestTimeSpec.readOwnerMasks counts payload = some (masks, []) := by
  rw [← readMaskCounts_iff header counts payload []]
  simp only [readCounts, readUnary_encode, Option.bind_eq_bind,
    Option.bind_some]
  cases hr : readList (readCountField oneMask header) counts.length payload with
  | none => simp
  | some pair =>
    obtain ⟨rows, tail⟩ := pair
    cases tail <;> simp

private theorem readOwnerMasks_payload {counts : List Nat} {input tail : Word} {masks : List Word}
    (h : AffineLiftingRequestTimeSpec.readOwnerMasks counts input = some (masks, tail)) :
    input = masks.flatMap (fun bits => unary bits.length ++ bits) ++ tail ∧
      masks.length = counts.length := by
  induction counts generalizing input masks with
  | nil =>
    simp [AffineLiftingRequestTimeSpec.readOwnerMasks] at h
    rcases h with ⟨rfl, rfl⟩
    simp
  | cons n counts ih =>
    simp only [AffineLiftingRequestTimeSpec.readOwnerMasks, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨⟨k, rest⟩, hk, hr⟩ := h
    by_cases hn : k = n
    · subst k
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨mask, unread⟩, hm, ⟨remaining, ending⟩, hs, he⟩ := hr
      change some (mask :: remaining, ending) = some (masks, tail) at he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      obtain ⟨hlen, happ⟩ := splitPrefix_exact.mp hm
      obtain ⟨hind, hl⟩ := ih hs
      change unread = _ at hind
      constructor
      · rw [readUnary_exact.mp hk, happ, ← hlen, hind]
        simp [List.append_assoc]
      · simp [hl]
    · simp [hn] at hr



private def quotientWire (q : QuotientRecord) : Word :=
  fieldPair writeSpaceHeader (fieldPair QuotientRecord.ownerWord QuotientRecord.valuesWord)
    (q.space, q, q)

private theorem ownerCount_time :
    polyTime QuotientRecord.ownerWord unary (fun q : QuotientRecord => q.values.length) := by
  have hfirst : polyTime optionalPair id
      (fun x : Option (Word × Word) => (x.map Prod.fst).getD []) :=
    reencode id (fun x => by cases x <;> rfl) (fun x => by cases x <;> rfl)
      (runOptional (pairFirst (id : Word → Word) id))
  have h := polyTime_comp AffineHeaderScans.readUnaryField_time hfirst
  apply reencode QuotientRecord.ownerWord (fun _ => rfl) ?_ h
  intro q
  simp [QuotientRecord.ownerWord, readUnaryField, readUnary_encode]

private theorem maskReply_time :
    polyTime (fieldPair quotientWire id) id
      (fun p : QuotientRecord × Word =>
        let (q, payload) := p
        let wanted := readCounts oneValueList (q.space, unary q.values.length ++ q.valuesWord)
        let actual := readCounts oneMask (q.space, unary q.values.length ++ payload)
        if tagged id wanted = tagged id actual then
          true :: (unary q.values.length ++ payload)
        else []) := by
  let wire := fieldPair quotientWire (id : Word → Word)
  have hq := pairFirst quotientWire (id : Word → Word)
  have hPayload := pairSecond quotientWire (id : Word → Word)
  have hparts : polyTime quotientWire
      (fieldPair writeSpaceHeader (fieldPair QuotientRecord.ownerWord QuotientRecord.valuesWord))
      (fun q => (q.space, q, q)) := by
    exact reencode quotientWire (fun _ => rfl) (fun _ => rfl)
      (polyTime_comp FrameEncoding.RetainedPair.duplicateTime FrameEncoding.RetainedPair.secondTime)
  have hheader := polyTime_comp hq (polyTime_comp hparts
    (pairFirst writeSpaceHeader (fieldPair QuotientRecord.ownerWord QuotientRecord.valuesWord)))
  have hbody := polyTime_comp hq (polyTime_comp hparts
    (pairSecond writeSpaceHeader (fieldPair QuotientRecord.ownerWord QuotientRecord.valuesWord)))
  have hcount := polyTime_comp hbody (polyTime_comp
    (pairFirst QuotientRecord.ownerWord QuotientRecord.valuesWord) ownerCount_time)
  have hvalues := polyTime_comp hbody
    (pairSecond QuotientRecord.ownerWord QuotientRecord.valuesWord)
  have happend : polyTime (fieldPair unary id) id (fun p : Nat × Word => unary p.1 ++ p.2) :=
    reencode (fun p : Nat × Word => (unary p.1, p.2)) (fun _ => rfl) (fun _ => rfl)
      FrameEncoding.RetainedPair.concatTime
  have hvalueAppend : polyTime (fieldPair unary QuotientRecord.valuesWord) id
      (fun p : Nat × QuotientRecord => unary p.1 ++ p.2.valuesWord) :=
    reencode (fun p : Nat × QuotientRecord => (p.1, p.2.valuesWord))
      (fun _ => rfl) (fun _ => rfl) happend
  have hvalueWords := polyTime_comp (pairFields hcount hvalues) hvalueAppend
  have hmaskWords := polyTime_comp (pairFields hcount hPayload) happend
  have hWant := polyTime_comp (pairFields hheader hvalueWords) valueCounts_time
  have hActual := polyTime_comp (pairFields hheader hmaskWords) resultCounts_time
  have hEqual : polyTime (fieldPair (tagged id) (tagged id)) id
      (fun p : Option Word × Option Word => if tagged id p.1 = tagged id p.2 then [true] else []) :=
    reencode (fun p : Option Word × Option Word => (tagged id p.1, tagged id p.2))
      (fun _ => rfl) (fun _ => rfl) equalWordsTag_time
  have htest := polyTime_comp (pairFields hWant hActual) hEqual
  have hout := polyTime_comp hmaskWords (prependTime [true])
  apply reencode id (fun _ => rfl) ?_
    (polyTime_comp (pairFields hout htest) selectPayloadTime)
  rintro ⟨q, payload⟩
  simp only [Function.comp_apply, id_eq, selectPayload, List.singleton_append]
  split <;> simp_all

private def verifiedMaskReply (q : QuotientRecord) (payload : Word) : Word :=
  let wanted := readCounts oneValueList (q.space, unary q.values.length ++ q.valuesWord)
  let actual := readCounts oneMask (q.space, unary q.values.length ++ payload)
  if tagged id wanted = tagged id actual then
    true :: (unary q.values.length ++ payload)
  else []

private theorem verifiedMaskReply_agrees (q : QuotientRecord) (m : Nat)
    (valid : q.Valid m) (payload : Word) :
    verifiedMaskReply q payload =
      ((AffineLiftingRequestTimeSpec.readOwnerMasks (q.values.map List.length) payload).bind
        fun (masks, ending) =>
          if ending = [] then some (true :: (unary masks.length ++
            masks.flatMap fun bits => unary bits.length ++ bits))
          else none).getD [] := by
  have hlen : (q.values.map List.length).length = q.values.length := by simp
  have hmask := readCounts_masks_iff q.space (q.values.map List.length) payload
  rw [hlen] at hmask
  unfold verifiedMaskReply
  rw [readCounts_values q m valid]
  have htest :
      tagged id (some (unary q.values.length ++ (q.values.map List.length).flatMap unary)) =
        tagged id (readCounts oneMask (q.space, unary q.values.length ++ payload)) ↔
      ∃ masks, AffineLiftingRequestTimeSpec.readOwnerMasks (q.values.map List.length) payload =
        some (masks, []) := by
    rw [← hmask]
    cases readCounts oneMask (q.space, unary q.values.length ++ payload) with
    | none => simp [tagged]
    | some word => simp [tagged, eq_comm (a := word)]
  dsimp only
  split
  · rename_i he
    obtain ⟨masks, hm⟩ := htest.mp he
    obtain ⟨hp, hl⟩ := readOwnerMasks_payload hm
    rw [hlen] at hl
    rw [hm]
    simp [hp, hl]
  · rename_i he
    have hn := fun hm => he (htest.mpr hm)
    cases hp : AffineLiftingRequestTimeSpec.readOwnerMasks (q.values.map List.length) payload with
    | none => rfl
    | some p =>
      obtain ⟨masks, ending⟩ := p
      cases ending with
      | nil => exact (hn ⟨masks, hp⟩).elim
      | cons => rfl

private theorem maskSuccessTag_time : polyTime id (tagged id) successfulPayload := by
  apply reencode id (fun _ => rfl) ?_ takeSuccessfulPayload_time
  rintro (_ | ⟨bit, tail⟩)
  · rfl
  cases bit <;> rfl

/-- Validate one returned mask per quotient owner, with precisely one bit per stored value. -/
theorem readMasks_time_conditional :
    QuotientHeaderReplyTime → ReadQuotientPartsTime → ReadQuotientWordExact →
    ReadQuotientWordSound → ReadQuotientWordTime →
    AffineLiftingRequestTimeSpec.ReadMasksTime := by
  intro _ hParts hExact _ _ m _
  have hq : polyTime id (tagged quotientWire) (readQuotientWord m) := by
    apply reencode id (fun _ => rfl) ?_ (hParts m)
    intro input
    cases h : readQuotientWord m input <;> simp [h, tagged,
      AffineQuotientScansSpec.readQuotientParts, AffineQuotientScansSpec.partsReply,
      AffineQuotientScansSpec.QuotientRecord.parts, quotientWire, fieldPair, TimeModelSpec.optionalPair]
  let decode (p : Word × Word) : Option (QuotientRecord × Word) := do
    let q ← readQuotientWord m p.1
    let payload ← successfulPayload p.2
    pure (q, payload)
  have hd : polyTime separatePair (tagged (fieldPair quotientWire id)) decode := by
    have hread := retainSome (pairSecond (id : Word → Word) id)
      (polyTime_comp (pairFirst (id : Word → Word) id) hq)
    have hcut := retainSome (pairSecond (id : Word → Word) quotientWire)
      (polyTime_comp (pairFirst (id : Word → Word) quotientWire) maskSuccessTag_time)
    apply reencode id (fun _ => rfl) ?_ (bindTagged hread hcut)
    intro p
    cases h : readQuotientWord m p.1 <;> cases hr : successfulPayload p.2 <;>
      simp [h, hr, decode, tagged]
  have hr : polyTime (fieldPair quotientWire id) id
      (fun p : QuotientRecord × Word => verifiedMaskReply p.1 p.2) := maskReply_time
  have hprocess := polyTime_comp hd (runOptional hr)
  have htry : polyTime optionalPair id
      (fun p : Option (Word × Word) => (p.map ((fun q =>
        (q.map (fun r : QuotientRecord × Word => verifiedMaskReply r.1 r.2)).getD []) ∘ decode)).getD []) :=
    reencode id (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl) (runOptional hprocess)
  have hfull := polyTime_comp TopicsUA.CSP.unpairWords_polyTime htry
  apply reencode id (fun _ => rfl) ?_ hfull
  intro input
  cases hi : unpairWords input with
  | none => simp [AffineLiftingRequestTimeSpec.readMasks, hi, Function.comp_def]
  | some p =>
    obtain ⟨quotient, result⟩ := p
    cases hq : readQuotientWord m quotient with
    | none => simp [AffineLiftingRequestTimeSpec.readMasks, hi, hq, Function.comp_def, decode]
    | some q =>
      have hv := ((hExact m quotient q).mp hq).1
      rcases result with _ | ⟨bit, payload⟩
      · simp [AffineLiftingRequestTimeSpec.readMasks, hi, hq, Function.comp_def, decode,
          successfulPayload]
      cases bit
      · simp [AffineLiftingRequestTimeSpec.readMasks, hi, hq, Function.comp_def, decode,
          successfulPayload]
      · simp only [AffineLiftingRequestTimeSpec.readMasks, hi, Option.bind_eq_bind,
          Option.bind_some, hq, Function.comp_apply, Option.map_some, Option.getD_some,
          decode, successfulPayload, Option.pure_def, id_eq]
        rw [verifiedMaskReply_agrees q m hv payload]
        cases hm : AffineLiftingRequestTimeSpec.readOwnerMasks (q.values.map List.length) payload with
        | none => rfl
        | some p =>
          obtain ⟨masks, ending⟩ := p
          cases ending <;> rfl


end MaskResult


namespace Evaluation

set_option backward.isDefEq.respectTransparency false

open TimeModelSpec (Word unary readUnary readList unpairWords pairWords polyTime optionalPair separatePair)
open AffineHeaderScansSpec (SpaceHeader writeHeaderEntry readHeaderEntry writeSpaceHeader blockWidth)
open AffineArrayScansSpec (DenseProfile denseInput alignDenseProfile writeDenseProfile readDenseBlocksWord
  readVectorBlocks readVectorBlocksWord readResidues readResiduesWord writeVectorBlocks)
open FrameEncoding
open FrameWordScans (polyTime_comp recordStream)
open FrameEncoding.RetainedPair (reencode)
open private FrameEncoding.TableReplyParts.prependTime FrameEncoding.TableReplyParts.constantTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact readUnary_encode readList_exact readList_length from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel


private theorem compTime {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → B} {g : B → C} (hf : polyTime ea eb f) (hg : polyTime eb ec g) :
    polyTime ea ec (fun a => g (f a)) :=
  polyTime_comp hf hg

private theorem wireConstant {A B : Type} {ea : A → Word} {eb : B → Word} (b : B) :
    polyTime ea eb (fun _ : A => b) :=
  reencode ea (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
    (FrameEncoding.TableReplyParts.constantTime (eb b))

private theorem concatFields {A B : Type} (ea : A → Word) (eb : B → Word) :
    polyTime (fieldPair ea eb) id (fun p : A × B => ea p.1 ++ eb p.2) :=
  reencode (fun p : A × B => (ea p.1, eb p.2)) (fun _ => rfl) (fun _ => rfl)
    RetainedPair.concatTime

private theorem remapTagged {A B C : Type} {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {f : A → Option B} {g : B → C} (hf : polyTime ea (tagged eb) f) (hg : polyTime eb ec g) :
    polyTime ea (tagged ec) (fun a => (f a).map g) :=
  compTime hf (RetainedPair.mapOptionalTime hg)

private theorem readHeaderEntry_exact {w tail : Word} {r : Nat × Nat} :
    readHeaderEntry w = some (r, tail) ↔ w = writeHeaderEntry r ++ tail := by
  rcases r with ⟨p, n⟩
  unfold readHeaderEntry writeHeaderEntry
  constructor
  · intro h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨⟨p', tail'⟩, h₁, ⟨n', tail''⟩, h₂, he⟩ := h
    rcases he with ⟨rfl, rfl, rfl⟩
    change readUnary tail' = some (n', tail'') at h₂
    rw [readUnary_exact.mp h₁, readUnary_exact.mp h₂, List.append_assoc]
  · intro h
    rw [h, List.append_assoc, readUnary_encode]
    simp only [Option.bind_eq_bind, Option.bind_some, readUnary_encode, Option.pure_def]

section HeaderMap

variable (hUnary : polyTime id (tagged (fieldPair unary id)) readUnary)

include hUnary

private theorem readHeaderEntry_time :
    polyTime id (tagged (fieldPair writeHeaderEntry id)) readHeaderEntry := by
  let wire := fieldPair unary id
  have hretain := retainSome (firstField (ea := unary) (eb := id))
    (compTime (secondField (ea := unary) (eb := id)) hUnary)
  let reassociate (p : Nat × Nat × Word) : (Nat × Nat) × Word :=
    ((p.1, p.2.1), p.2.2)
  have hn := pairFields
    (pairFields (firstField (ea := unary) (eb := wire))
      (compTime (secondField (ea := unary) (eb := wire)) (firstField (ea := unary) (eb := id))))
    (compTime (secondField (ea := unary) (eb := wire)) (secondField (ea := unary) (eb := id)))
  have hr : polyTime (fieldPair unary wire) (fieldPair writeHeaderEntry id) reassociate := by
    have merge := compTime
      (firstField (ea := fieldPair unary unary) (eb := id)) (concatFields unary unary)
    exact reencode (id : Nat × Nat × Word → Nat × Nat × Word) (eb := fieldPair id id)
      (fun _ => rfl) (fun _ => rfl)
      (compTime hn (pairFields merge (secondField (ea := fieldPair unary unary) (eb := id))))
  have h := bindTagged hUnary (remapTagged hretain hr)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  cases h₁ : readUnary w with
  | none => simp [readHeaderEntry, h₁]
  | some p =>
    rcases p with ⟨n, rest⟩
    cases h₂ : readUnary rest <;> simp [readHeaderEntry, h₁, h₂, reassociate, Bind.bind, Option.bind]

private def mapEntry (act : Word × (Nat × Nat) → Word) (store input : Word) :
    Option (Word × Word) :=
  (readHeaderEntry input).map fun (entry, tail) => (act (store, entry), tail)

private theorem mapEntry_time (act : Word × (Nat × Nat) → Word)
    (ha : polyTime (fieldPair id writeHeaderEntry) id act) :
    polyTime separatePair optionalPair (fun p : Word × Word => mapEntry act p.1 p.2) := by
  let entryWire := fieldPair writeHeaderEntry id
  have hparse := retainSome (firstField (ea := id) (eb := id))
    (compTime (secondField (ea := id) (eb := id)) (readHeaderEntry_time hUnary))
  have harg := pairFields (firstField (ea := id) (eb := entryWire))
    (compTime (secondField (ea := id) (eb := entryWire))
      (firstField (ea := writeHeaderEntry) (eb := id)))
  have htail := compTime (secondField (ea := id) (eb := entryWire))
    (secondField (ea := writeHeaderEntry) (eb := id))
  have h := remapTagged hparse (pairFields (compTime harg ha) htail)
  apply reencode (id : Word × Word → Word × Word) (eb := tagged (fieldPair id id))
    (fun _ => rfl) ?_ h
  intro p
  cases he : readHeaderEntry p.2 with
  | none => simp [mapEntry, he]; rfl
  | some q => cases q; simp [mapEntry, he]; rfl

private theorem mapHeader_time (act : Word × (Nat × Nat) → Word) (c : Nat)
    (ha : polyTime (fieldPair id writeHeaderEntry) id act)
    (hb : ∀ (p : Word × (Nat × Nat)),
      (act p).length ≤ c * (p.1.length + (writeHeaderEntry p.2).length + 1)) :
    polyTime (fieldPair id writeSpaceHeader) FrameWordScansSpec.writeCounted
      (fun p : Word × SpaceHeader => p.2.map fun b => act (p.1, b)) := by
  let one := mapEntry act
  have hsize : ∀ store input report tail, one store input = some (report, tail) →
      tail.length ≤ input.length ∧ report.length ≤ c * (store.length + input.length + 1) := by
    intro store input report tail h
    obtain ⟨⟨entry, suffix⟩, hr, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    have hinput := readHeaderEntry_exact.mp hr
    rw [hinput, List.length_append]
    refine ⟨by omega, (hb (store, entry)).trans ?_⟩
    apply Nat.mul_le_mul_left
    change store.length + (writeHeaderEntry entry).length + 1 ≤ _
    omega
  have hcollect := TableScan.collectTypedTime one c hsize
    (TableScan.stepStateTime one (mapEntry_time hUnary act ha))
  have htag : polyTime (fieldPair id writeSpaceHeader) optionalPair
      (fun p : Word × SpaceHeader => some (p.1, writeSpaceHeader p.2)) :=
    reencode (fieldPair id writeSpaceHeader) (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  have hproj : polyTime optionalPair id (fun p : Option (Word × Word) => (p.map Prod.snd).getD []) :=
    reencode (id : Option (Word × Word) → Option (Word × Word)) (fun p => by cases p <;> rfl)
      (fun _ => rfl) (finishTagged (secondField (ea := id) (eb := id)))
  have hrecords := compTime htag (compTime hcollect hproj)
  have hcount := compTime (secondField (ea := id) (eb := writeSpaceHeader))
    (reencode writeSpaceHeader (fun _ => rfl) (fun _ => rfl) FrameEncoding.DomainHeader.unaryPrefixTime)
  have h := compTime (pairFields hcount hrecords) (concatFields id id)
  apply reencode (id : Word × SpaceHeader → Word × SpaceHeader) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  rintro ⟨store, header⟩
  have hcount' : readUnary (writeSpaceHeader header) =
      some (header.length, header.flatMap writeHeaderEntry) := readUnary_encode _ _
  have hrows : ∀ hs : SpaceHeader,
      readList (one store) hs.length (hs.flatMap writeHeaderEntry) =
        some (hs.map fun b => act (store, b), []) := by
    intro hs
    induction hs with
    | nil => rfl
    | cons e es ih =>
      have hentry : readHeaderEntry ((e :: es).flatMap writeHeaderEntry) =
          some (e, es.flatMap writeHeaderEntry) :=
        readHeaderEntry_exact.mpr rfl
      change readHeaderEntry (writeHeaderEntry e ++ es.flatMap writeHeaderEntry) =
        some (e, es.flatMap writeHeaderEntry) at hentry
      simp only [List.length_cons, List.flatMap_cons, readList, List.map_cons]
      change (do
        let (report, tail) ← one store (writeHeaderEntry e ++ es.flatMap writeHeaderEntry)
        let (reports, ending) ← readList (one store) es.length tail
        pure (report :: reports, ending)) = some _
      have hr : one store (writeHeaderEntry e ++ es.flatMap writeHeaderEntry) =
          some (act (store,e), es.flatMap writeHeaderEntry) := by simp [one, mapEntry, hentry]
      simp [hr, ih]
  change FrameWordScansSpec.writeCounted (header.map fun b => act (store, b)) =
    FrameEncoding.DomainHeader.unaryPrefix (writeSpaceHeader header) ++
      ((TableScan.collect one (some (store, writeSpaceHeader header))).map Prod.snd).getD []
  simp [FrameEncoding.DomainHeader.unaryPrefix, TableScan.collect, hcount', hrows,
    FrameWordScansSpec.writeCounted, recordStream]

end HeaderMap


open private readShapeEntry readShapeEntry_exact readCounted_exact encodeShapeEntry
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.ScopedFieldWords

private theorem canonicalUnary_time :
    polyTime id (tagged (fieldPair unary id)) readUnary := by
  apply reencode (id : Word → Word) (eb := optionalPair) (fun _ => rfl) ?_
    AffineHeaderScans.readUnaryField_time
  intro w
  cases hp : readUnary w <;> simp [AffineHeaderScans.readUnaryField,
    AffineHeaderScansSpec.readUnaryField, hp, tagged, TimeModelSpec.optionalPair, fieldPair]

private theorem removeWireCount_time : polyTime id id (fun w : Word => ((readUnary w).map Prod.snd).getD []) :=
  compTime canonicalUnary_time (finishTagged (secondField (ea := unary) (eb := id)))

private theorem flatHeaderMap_time (act : Word × (Nat × Nat) → Word) (c : Nat)
    (ha : polyTime (fieldPair id writeHeaderEntry) id act)
    (hb : ∀ (p : Word × (Nat × Nat)),
      (act p).length ≤ c * (p.1.length + (writeHeaderEntry p.2).length + 1)) :
    polyTime (fieldPair id writeSpaceHeader)
      (fun p : List Word => true :: (unary p.length ++ p.flatten))
      (fun p : Word × SpaceHeader => p.2.map fun b => act (p.1, b)) := by
  have h := compTime (mapHeader_time canonicalUnary_time act c ha hb)
    (reencode FrameWordScansSpec.writeCounted (fun _ => rfl) (fun _ => rfl)
      CountedRecords.flattenTime)
  apply reencode (id : Word × SpaceHeader → Word × SpaceHeader) (eb := (id : Word → Word))
    (fun _ => rfl) ?_ h
  rintro ⟨store, header⟩
  exact (CountedRecords.flatten_writeCounted _).symm

private theorem plainHeaderMap_time (act : Word × (Nat × Nat) → Word) (c : Nat)
    (ha : polyTime (fieldPair id writeHeaderEntry) id act)
    (hb : ∀ (p : Word × (Nat × Nat)),
      (act p).length ≤ c * (p.1.length + (writeHeaderEntry p.2).length + 1)) :
    polyTime (fieldPair id writeSpaceHeader) id
      (fun p : Word × SpaceHeader => p.2.flatMap fun b => act (p.1, b)) := by
  let codec (p : List Word) := unary p.length ++ p.flatten
  have hremove : polyTime codec id (List.flatten : List Word → Word) :=
    reencode codec (eb := (id : Word → Word)) (fun _ => rfl)
      (fun p => by simp [codec, readUnary_encode]) removeWireCount_time
  have hfinish := finishTagged hremove
  have hfirst : polyTime (fieldPair id writeSpaceHeader) (tagged codec)
      (fun p : Word × SpaceHeader => some (p.2.map fun b => act (p.1, b))) :=
    reencode (id : Word × SpaceHeader → Word × SpaceHeader)
      (fun _ => rfl) (fun _ => rfl) (flatHeaderMap_time act c ha hb)
  have h := compTime hfirst hfinish
  simpa [List.flatMap_def] using h

private def widthReport (p : Word × (Nat × Nat)) : Word :=
  AffineHeaderScans.WidthLookup.run (unary p.2.1 ++ p.1)

private theorem entryKey_time : polyTime writeHeaderEntry unary (Prod.fst : Nat × Nat → Nat) := by
  have h := compTime canonicalUnary_time (finishTagged (firstField (ea := unary) (eb := id)))
  apply reencode writeHeaderEntry (eb := (id : Word → Word)) (fun _ => rfl) ?_ h
  rintro ⟨p,n⟩
  simp [writeHeaderEntry, readUnary_encode]

private theorem widthReport_time : polyTime (fieldPair id writeHeaderEntry) id widthReport := by
  have hin := pairFields
    (compTime (secondField (ea := id) (eb := writeHeaderEntry)) entryKey_time)
    (firstField (ea := id) (eb := writeHeaderEntry))
  have hout : polyTime (fieldPair unary id) id
      (fun p : Nat × Word => AffineHeaderScans.WidthLookup.run (unary p.1 ++ p.2)) :=
    compTime (concatFields unary id) AffineHeaderScans.WidthLookup.run_time
  have h := compTime hin hout
  exact reencode (id : Word × (Nat × Nat) → Word × (Nat × Nat))
    (fun _ => rfl) (fun _ => rfl) h

private theorem width_bound (header : SpaceHeader) (key : Nat) :
    (unary (blockWidth header key)).length ≤ (writeSpaceHeader header).length := by
  unfold AffineHeaderScansSpec.blockWidth
  have hbase : ∀ h : SpaceHeader,
      (unary (((h.find? fun pn => pn.1 == key).map Prod.snd).getD 0)).length ≤
        (h.flatMap writeHeaderEntry).length + 1 := by
    intro h
    induction h with
    | nil => simp [unary]
    | cons p ps ih =>
      obtain ⟨k,n⟩ := p
      simp only [List.find?_cons, List.flatMap_cons, List.length_append]
      split
      · simp [writeHeaderEntry, unary]
        omega
      · omega
  have h := hbase header
  change _ ≤ (unary header.length ++ header.flatMap writeHeaderEntry).length
  simp only [List.length_append, unary, List.length_replicate, List.length_cons, List.length_nil] at *
  omega

private theorem widthReport_bound (p : Word × (Nat × Nat)) :
    (widthReport p).length ≤ p.1.length + (writeHeaderEntry p.2).length + 1 := by
  unfold widthReport AffineHeaderScans.WidthLookup.run
  rw [readUnary_encode]
  dsimp only
  cases h : FrameEncodingSpec.readCounted readShapeEntry p.1 with
  | none => simp
  | some q =>
    rcases q with ⟨header, _ | ⟨b, rest⟩⟩
    · simp only
      have hw : p.1 = writeSpaceHeader header :=
        by
          have he : encodeShapeEntry = writeHeaderEntry := by
            funext q
            cases q
            rfl
          simpa only [List.append_nil, AffineHeaderScansSpec.writeSpaceHeader,
            ScopedFieldWordsSpec.encodeList, he] using
            (readCounted_exact (fun {_ _ _} => readShapeEntry_exact)).mp h
      change (unary (blockWidth header p.2.1)).length ≤ _
      rw [hw]
      exact (width_bound header p.2.1).trans (by omega)
    · simp

private theorem alignProfile_time :
    polyTime (fieldPair writeSpaceHeader writeSpaceHeader) writeDenseProfile
      (fun p : SpaceHeader × SpaceHeader => alignDenseProfile p.1 p.2) := by
  let entry (p : Word × (Nat × Nat)) : Word := writeHeaderEntry p.2 ++ widthReport p
  have hentry : polyTime (fieldPair id writeHeaderEntry) id entry :=
    compTime (pairFields (secondField (ea := id) (eb := writeHeaderEntry)) widthReport_time)
      (concatFields writeHeaderEntry id)
  have hb : ∀ p : Word × (Nat × Nat),
      (entry p).length ≤ 2 * (p.1.length + (writeHeaderEntry p.2).length + 1) := by
    intro p
    have h := widthReport_bound p
    simp only [entry, List.length_append]
    omega
  have h := flatHeaderMap_time entry 2 hentry hb
  let codec (xs : List Word) := unary xs.length ++ xs.flatten
  have hd := finishTagged (fieldId codec)
  have hfirst : polyTime (fieldPair id writeSpaceHeader) (tagged codec)
      (fun p : Word × SpaceHeader => some (p.2.map fun b => entry (p.1, b))) :=
    reencode (id : Word × SpaceHeader → Word × SpaceHeader) (fun _ => rfl) (fun _ => rfl) h
  have ha := compTime hfirst hd
  apply reencode (fun p : SpaceHeader × SpaceHeader => (writeSpaceHeader p.1, p.2))
    (eb := (id : Word → Word)) (fun _ => rfl) ?_ ha
  rintro ⟨parameter, ambient⟩
  simp [codec, entry, widthReport, writeHeaderEntry, AffineHeaderScans.WidthLookup.run_encoded,
    AffineArrayScansSpec.alignDenseProfile, AffineArrayScansSpec.writeDenseProfile,
    AffineHeaderScansSpec.blockWidth, List.flatMap_def, List.map_map, List.append_assoc, Function.comp_def]

private theorem alignedWidths_time :
    polyTime (fieldPair writeSpaceHeader writeSpaceHeader) id
      (fun p : SpaceHeader × SpaceHeader => p.2.flatMap fun b => unary (blockWidth p.1 b.1)) := by
  apply reencode (fun p : SpaceHeader × SpaceHeader => (writeSpaceHeader p.1, p.2)) (fun _ => rfl) ?_
    (plainHeaderMap_time widthReport 1 widthReport_time (by simpa using widthReport_bound))
  rintro ⟨parameter, ambient⟩
  simp [widthReport, AffineHeaderScans.WidthLookup.run_encoded]

open AffineLiftingRequestTimeSpec (readChartWord readProperVector vectorBlockAt prepareEvaluation
  PrepareEvaluationTime)

private def complete {A : Type} : Option (A × Word) → Option A
  | some (field, []) => some field
  | _ => none

private theorem complete_time {A : Type} (ea : A → Word) :
    polyTime (tagged (fieldPair ea id)) (tagged ea) (complete (A := A)) := by
  apply reencode (fun o : Option (A × Word) => o.map fun p => (ea p.1, p.2))
    ?_ ?_ completeField_time
  · rintro (_ | ⟨field, tail⟩) <;> rfl
  · rintro (_ | ⟨field, _ | ⟨bit, tail⟩⟩) <;> rfl

private theorem completeHeader_time (m : Nat) :
    polyTime id (tagged writeSpaceHeader)
      (fun w => complete (AffineHeaderScansSpec.readSpaceHeader m w)) := by
  have hp : polyTime id (tagged (fieldPair writeSpaceHeader id))
      (AffineHeaderScansSpec.readSpaceHeader m) := by
    apply reencode (id : Word → Word) (eb := optionalPair) (fun _ => rfl) ?_
      (AffineHeaderScans.readSpaceHeaderPrefix_time m)
    intro w
    cases he : AffineHeaderScansSpec.readSpaceHeader m w with
    | none => simp [AffineHeaderScans.readSpaceHeaderPrefix,
        AffineHeaderScansSpec.readSpaceHeaderPrefix, he, tagged, TimeModelSpec.optionalPair]
    | some p =>
      cases p
      simp [AffineHeaderScans.readSpaceHeaderPrefix, AffineHeaderScansSpec.readSpaceHeaderPrefix,
        he, tagged, fieldPair, TimeModelSpec.optionalPair]
  exact compTime hp (complete_time writeSpaceHeader)

private theorem denseComplete_time :
    polyTime denseInput (tagged id) (complete ∘ readDenseBlocksWord) := by
  have h : polyTime denseInput (tagged (fieldPair id id)) readDenseBlocksWord :=
    reencode (id : DenseProfile × Word → DenseProfile × Word) (eb := optionalPair)
      (fun _ => rfl) (fun p => by cases h : readDenseBlocksWord p <;> simp [h, tagged, TimeModelSpec.optionalPair, fieldPair])
      AffineArrayScans.readDenseBlocksWord_time
  exact polyTime_comp h (complete_time id)

private theorem unpairTime : polyTime id (tagged (fieldPair id id)) unpairWords :=
  reencode (id : Word → Word) (eb := optionalPair) (fun _ => rfl)
    (fun w => by cases h : unpairWords w <;> simp [h, tagged, TimeModelSpec.optionalPair, fieldPair]) TopicsUA.CSP.unpairWords_polyTime

private def chartWire : SpaceHeader × (SpaceHeader × Word) → Word :=
  fieldPair writeSpaceHeader (fieldPair writeSpaceHeader id)

private def chartParts (m : Nat) (p : SpaceHeader × Word) :
    Option (SpaceHeader × (SpaceHeader × Word)) := do
  let (header, dense) ← unpairWords p.2
  let parameter ← complete (AffineHeaderScansSpec.readSpaceHeader m header)
  pure (p.1, parameter, dense)

private theorem chartParts_time (m : Nat) :
    polyTime (fieldPair writeSpaceHeader id) (tagged chartWire) (chartParts m) := by
  let e := fieldPair id id
  have hunpair := retainSome (firstField (ea := writeSpaceHeader) (eb := id))
    (compTime (secondField (ea := writeSpaceHeader) (eb := id)) unpairTime)
  have hkeep := pairFields (firstField (ea := writeSpaceHeader) (eb := e))
    (compTime (secondField (ea := writeSpaceHeader) (eb := e)) (secondField (ea := id) (eb := id)))
  have hparse := retainSome hkeep (compTime
    (compTime (secondField (ea := writeSpaceHeader) (eb := e)) (firstField (ea := id) (eb := id)))
    (completeHeader_time m))
  let e' := fieldPair (fieldPair writeSpaceHeader id) writeSpaceHeader
  have hfirst := compTime (firstField (ea := fieldPair writeSpaceHeader id) (eb := writeSpaceHeader))
    (firstField (ea := writeSpaceHeader) (eb := id))
  have hsecond := pairFields (secondField (ea := fieldPair writeSpaceHeader id) (eb := writeSpaceHeader))
    (compTime (firstField (ea := fieldPair writeSpaceHeader id) (eb := writeSpaceHeader))
      (secondField (ea := writeSpaceHeader) (eb := id)))
  have h := bindTagged hunpair (remapTagged hparse (pairFields hfirst hsecond))
  apply reencode (id : SpaceHeader × Word → SpaceHeader × Word) (fun _ => rfl) ?_ h
  rintro ⟨ambient, chart⟩
  cases hu : unpairWords chart with
  | none => simp [chartParts, hu, tagged]
  | some p =>
    obtain ⟨header, dense⟩ := p
    cases hc : complete (AffineHeaderScansSpec.readSpaceHeader m header) <;>
      simp [chartParts, hu, hc, tagged, chartWire]

private def checkedChart (m : Nat) (p : SpaceHeader × Word) :
    Option (SpaceHeader × Word) := do
  let (ambient, parameter, dense) ← chartParts m p
  let checked ← complete (readDenseBlocksWord (alignDenseProfile parameter ambient, dense))
  pure (parameter, checked)

private theorem checkedChart_time (m : Nat) :
    polyTime (fieldPair writeSpaceHeader id) (tagged (fieldPair writeSpaceHeader id))
      (checkedChart m) := by
  let cd := fieldPair writeSpaceHeader id
  have hp := compTime (secondField (ea := writeSpaceHeader) (eb := cd))
    (firstField (ea := writeSpaceHeader) (eb := id))
  have hab := pairFields hp (firstField (ea := writeSpaceHeader) (eb := cd))
  have hd := compTime (secondField (ea := writeSpaceHeader) (eb := cd))
    (secondField (ea := writeSpaceHeader) (eb := id))
  have hprofile := pairFields (compTime hab alignProfile_time) hd
  have hdense := compTime hprofile denseComplete_time
  have h := bindTagged (chartParts_time m) (retainSome hp hdense)
  apply reencode (id : SpaceHeader × Word → SpaceHeader × Word) (fun _ => rfl) ?_ h
  rintro ⟨ambient, chart⟩
  cases hc : chartParts m (ambient, chart) with
  | none => simp [checkedChart, hc]
  | some p =>
    obtain ⟨ambient', parameter, dense⟩ := p
    cases he : complete (readDenseBlocksWord (alignDenseProfile parameter ambient', dense)) <;>
      simp [checkedChart, hc, he]

private theorem checkedChart_agrees (m : Nat) (ambient : SpaceHeader) (chart : Word) :
    checkedChart m (ambient, chart) = (do
      let (parameter, _) ← readChartWord m ambient chart
      let (_, dense) ← unpairWords chart
      pure (parameter, dense)) := by
  cases hs : unpairWords chart with
  | none => simp [checkedChart, chartParts, readChartWord, hs]
  | some p =>
    obtain ⟨header,dense⟩ := p
    cases hh : AffineHeaderScansSpec.readSpaceHeader m header with
    | none => simp [checkedChart, chartParts, readChartWord, hs, hh, complete]
    | some hr =>
      obtain ⟨parameter, _ | ⟨b,tail⟩⟩ := hr
      · cases hd : AffineArrayScansSpec.readDenseBlocksAligned
          (alignDenseProfile parameter ambient) dense with
        | none =>
          simp [checkedChart, chartParts, readChartWord, hs, hh, complete,
            readDenseBlocksWord, AffineArrayScansSpec.readDenseBlocks, hd]
        | some r =>
          obtain ⟨blocks, _ | ⟨b,tail⟩⟩ := r
          · have he : readDenseBlocksWord (alignDenseProfile parameter ambient, dense) =
                some (AffineArrayScansSpec.writeDenseBlocks blocks, []) := by
              simp [readDenseBlocksWord, hd]
            have hw := AffineArrayScans.readDenseBlocksWord_splits _ _ _ _ he
            simp [checkedChart, chartParts, readChartWord, hs, hh, complete, he,
              AffineArrayScansSpec.readDenseBlocks, hd]
            simpa using hw.symm
          · simp [checkedChart, chartParts, readChartWord, hs, hh, complete,
              readDenseBlocksWord, AffineArrayScansSpec.readDenseBlocks, hd]
      · simp [checkedChart, chartParts, readChartWord, hs, hh, complete]

open private AffineHeaderScans.equalWordsTag_time AffineHeaderScans.presentWord_time
  AffineHeaderScans.completePairTag_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineHeaderScans

private def headerBody (header : SpaceHeader) : Word :=
  header.flatMap writeHeaderEntry

private def firstHeaderEntry : SpaceHeader → Option ((Nat × Nat) × SpaceHeader)
  | [] => none
  | entry :: rest => some (entry, rest)

private theorem firstHeaderEntry_time :
    polyTime headerBody (tagged (fieldPair writeHeaderEntry headerBody)) firstHeaderEntry := by
  apply reencode headerBody (fun _ => rfl) ?_ (readHeaderEntry_time canonicalUnary_time)
  rintro (_ | ⟨hd,tl⟩)
  · rfl
  · have h : readHeaderEntry (headerBody (hd :: tl)) = some (hd, headerBody tl) :=
      readHeaderEntry_exact.mpr rfl
    simp [h, firstHeaderEntry, tagged, fieldPair]

private theorem readOneBlock_time :
    polyTime (fieldPair writeHeaderEntry id) (tagged (fieldPair id id)) readResiduesWord := by
  apply reencode (id : (Nat × Nat) × Word → (Nat × Nat) × Word) (eb := optionalPair)
    (fun _ => rfl) ?_ AffineArrayScans.readResidues_time
  intro p
  cases h : readResiduesWord p <;> simp [h, TimeModelSpec.optionalPair, tagged, fieldPair]

private theorem readOneBlock_sound (entry : Nat × Nat) (input report tail : Word)
    (hr : readResiduesWord (entry,input) = some (report,tail)) : input = report ++ tail := by
  rcases entry with ⟨p,n⟩
  obtain ⟨⟨row,rest⟩, he, rfl, rfl⟩ := Option.map_eq_some_iff.mp hr
  have ha : readVectorBlocks [(p,n)] input = some ([row], tail) := by
    simp [readVectorBlocks, he, Bind.bind, Option.bind]
  simpa [writeVectorBlocks] using AffineArrayScans.readVectorBlocks_splits ha

private theorem equalKey_time :
    polyTime (fieldPair unary unary) id
      (fun p : Nat × Nat => if p.1 = p.2 then [true] else []) := by
  apply reencode (fun p : Nat × Nat => (unary p.1, unary p.2)) (fun _ => rfl) ?_
    AffineHeaderScans.equalWordsTag_time
  rintro ⟨p,q⟩
  have he : unary p = unary q ↔ p = q := by
    constructor
    · intro h
      have hl := congrArg List.length h
      simp [unary] at hl
      omega
    · rintro rfl
      rfl
  simp [he]

private abbrev BlockScan := Nat × (SpaceHeader × (Word × Word))
private abbrev BlockStep := (Nat × ((Nat × Nat) × SpaceHeader)) × (Word × Word)

private def blockScanWire : BlockScan → Word :=
  fieldPair unary (fieldPair headerBody (fieldPair id id))

private def blockStepWire : BlockStep → Word :=
  fieldPair (fieldPair unary (fieldPair writeHeaderEntry headerBody)) (fieldPair id id)

private def stageBlock (p : BlockScan) : Option BlockStep :=
  (firstHeaderEntry p.2.1).map fun r => ((p.1, r), p.2.2)

private theorem stageBlock_time : polyTime blockScanWire (tagged blockStepWire) stageBlock := by
  let raw := fieldPair id id
  let saved := fieldPair unary raw
  let entry := fieldPair writeHeaderEntry headerBody
  have hkey := firstField (ea := unary) (eb := fieldPair headerBody raw)
  have htail := secondField (ea := unary) (eb := fieldPair headerBody raw)
  have hstay := pairFields hkey (compTime htail (secondField (ea := headerBody) (eb := raw)))
  have hnext := compTime
    (compTime htail (firstField (ea := headerBody) (eb := raw))) firstHeaderEntry_time
  have hhold := retainSome hstay hnext
  have ha := firstField (ea := saved) (eb := entry)
  have hb := secondField (ea := saved) (eb := entry)
  have hk := compTime ha (firstField (ea := unary) (eb := raw))
  have hwords := compTime ha (secondField (ea := unary) (eb := raw))
  have h := remapTagged hhold (pairFields (pairFields hk hb) hwords)
  apply reencode (id : BlockScan → BlockScan) (fun _ => rfl) ?_ h
  intro p
  cases h' : firstHeaderEntry p.2.1 <;> simp [h', stageBlock, blockStepWire, tagged, entry, raw]

private def readBlock (p : BlockStep) : Option (Word × Word) :=
  readResiduesWord (p.1.2.1, p.2.1)

private theorem readBlock_time : polyTime blockStepWire (tagged (fieldPair id id)) readBlock := by
  let ev := fieldPair writeHeaderEntry headerBody
  let fv := fieldPair unary ev
  let ww := fieldPair id id
  have hp := compTime
    (compTime (firstField (ea := fv) (eb := ww)) (secondField (ea := unary) (eb := ev)))
    (firstField (ea := writeHeaderEntry) (eb := headerBody))
  have harg := compTime (secondField (ea := fv) (eb := ww)) (firstField (ea := id) (eb := id))
  have h := compTime (pairFields hp harg) readOneBlock_time
  exact reencode (id : BlockStep → BlockStep) (fun _ => rfl) (fun _ => rfl) h

private theorem emptyWord_time :
    polyTime id id (fun w : Word => if w = [] then [true] else []) := by
  have ht : polyTime id optionalPair (fun w : Word => some ([],w)) :=
    reencode (id : Word → Word) (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true,false])
  apply reencode (id : Word → Word) (fun _ => rfl) ?_
    (compTime ht AffineHeaderScans.completePairTag_time)
  rintro (_ | ⟨b,bs⟩) <;> rfl

private def selectBlock (p : BlockStep × (Word × Word)) : BlockScan :=
  (p.1.1.1, p.1.1.2.2, p.2.2,
    p.1.2.2 ++ (if p.1.2.2 = [] ∧ p.1.1.2.1.1 = p.1.1.1 then true :: p.2.1 else []))

private theorem selectBlock_time :
    polyTime (fieldPair blockStepWire (fieldPair id id)) blockScanWire selectBlock := by
  let ev := fieldPair writeHeaderEntry headerBody
  let fv := fieldPair unary ev
  let ww := fieldPair id id
  have hs := firstField (ea := blockStepWire) (eb := ww)
  have hr := secondField (ea := blockStepWire) (eb := ww)
  have ht := compTime hs (firstField (ea := fv) (eb := ww))
  have hk := compTime ht (firstField (ea := unary) (eb := ev))
  have he := compTime ht (secondField (ea := unary) (eb := ev))
  have hkey := compTime
    (compTime he (firstField (ea := writeHeaderEntry) (eb := headerBody))) entryKey_time
  have htarg := compTime (pairFields hkey hk) equalKey_time
  have hpiece := compTime (compTime hr (firstField (ea := id) (eb := id)))
    (FrameEncoding.TableReplyParts.prependTime [true])
  have hsel := compTime (pairFields hpiece htarg) RetainedPair.selectPayloadTime
  have hbuf := compTime
    (compTime hs (secondField (ea := fv) (eb := ww))) (secondField (ea := id) (eb := id))
  have hcopy := compTime (pairFields hsel (compTime hbuf emptyWord_time)) RetainedPair.selectPayloadTime
  have hout := compTime (pairFields hbuf hcopy) (concatFields id id)
  have htail := compTime hr (secondField (ea := id) (eb := id))
  have hh := compTime he (secondField (ea := writeHeaderEntry) (eb := headerBody))
  have h := pairFields hk (pairFields hh (pairFields htail hout))
  apply reencode (id : BlockStep × (Word × Word) → BlockStep × (Word × Word))
    (fun _ => rfl) ?_ h
  intro p
  by_cases ho : p.1.2.2 = [] <;> by_cases heq : p.1.1.2.1.1 = p.1.1.1 <;>
    simp [blockScanWire, selectBlock, RetainedPair.selectPayload, ho, heq]

private def nextBlock (o : Option BlockScan) : Option BlockScan := do
  let state ← o
  let p ← stageBlock state
  let r ← readBlock p
  pure (selectBlock (p,r))

private theorem nextBlock_time :
    polyTime (tagged blockScanWire) (tagged blockScanWire) nextBlock := by
  have h := bindTagged stageBlock_time
    (remapTagged (retainSome (fieldId blockStepWire) readBlock_time) selectBlock_time)
  have h' := RetainedPair.runOptional h
  apply reencode (id : Option BlockScan → Option BlockScan) (fun _ => rfl) ?_ h'
  rintro (_ | ⟨key,header,args,out⟩)
  · rfl
  cases h₁ : stageBlock (key,header,args,out) with
  | none => simp [nextBlock, h₁, tagged]
  | some p =>
    cases h₂ : readBlock p <;> simp [nextBlock, h₁, h₂, tagged]

private theorem nextBlock_size (p : Option BlockScan) :
    (tagged blockScanWire (nextBlock p)).length ≤ (tagged blockScanWire p).length := by
  rcases p with _ | ⟨key, _ | ⟨entry, header⟩, input, out⟩
  · simp [nextBlock, tagged]
  · simp [nextBlock, stageBlock, firstHeaderEntry, tagged]
  · cases h : readResiduesWord (entry,input) with
    | none => simp [nextBlock, stageBlock, firstHeaderEntry, readBlock, h, tagged]
    | some r =>
      obtain ⟨rec, tail⟩ := r
      have he := congrArg List.length (readOneBlock_sound entry input rec tail h)
      simp only [List.length_append] at he
      have hlen : (headerBody (entry :: header)).length =
          (writeHeaderEntry entry).length + (headerBody header).length := by
        simp [headerBody]
      simp only [nextBlock, stageBlock, firstHeaderEntry, readBlock, h, Option.map_some,
        Option.bind_eq_bind, Option.bind_some, Option.pure_def, selectBlock, tagged, fieldPair,
        blockScanWire, TopicsUA.CSP.separatePair_length, List.length_cons, hlen, Option.getD_some]
      have hmin : 2 ≤ (writeHeaderEntry entry).length := by
        simp [writeHeaderEntry, unary]
        omega
      by_cases hk : entry.1 = key <;> by_cases ho : out = [] <;> simp [hk, ho] <;> omega

private theorem blockIteration_size (w : Option BlockScan) (j : Nat) :
    (tagged blockScanWire (nextBlock^[j] w)).length ≤ (tagged blockScanWire w).length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact (nextBlock_size _).trans ih

private theorem iterateBlocks_time :
    polyTime (CountedWordLoop.encodeWith (tagged blockScanWire)) (tagged blockScanWire)
      (fun p : Nat × Option BlockScan => nextBlock^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime nextBlock_time Polynomial.X
  intro n w i _
  simp only [Polynomial.eval_X]
  exact (blockIteration_size w i).trans (by simp [CountedWordLoop.encodeWith])

private def scanInput (p : Nat × (SpaceHeader × Word)) : Nat × Option BlockScan :=
  (p.2.1.length, some (p.1,p.2.1,p.2.2,[]))

private theorem scanInput_time :
    polyTime (fieldPair unary (fieldPair writeSpaceHeader id))
      (CountedWordLoop.encodeWith (tagged blockScanWire)) scanInput := by
  let wire := fieldPair unary (fieldPair writeSpaceHeader id)
  have hkey : polyTime wire unary (Prod.fst : Nat × (SpaceHeader × Word) → Nat) := firstField
  have hpair := secondField (ea := unary) (eb := fieldPair writeSpaceHeader id)
  have hhead := compTime hpair (firstField (ea := writeSpaceHeader) (eb := id))
  have harg := compTime hpair (secondField (ea := writeSpaceHeader) (eb := id))
  have htail : polyTime writeSpaceHeader headerBody (id : SpaceHeader → SpaceHeader) := by
    apply reencode writeSpaceHeader (eb := (id : Word → Word)) (fun _ => rfl) ?_ removeWireCount_time
    intro header
    have hr : readUnary (writeSpaceHeader header) =
        some (header.length, headerBody header) := readUnary_encode _ _
    simp [hr]
  have hcount : polyTime writeSpaceHeader unary (List.length : SpaceHeader → Nat) := by
    apply reencode writeSpaceHeader (fun _ => rfl) ?_ DomainHeader.unaryPrefixTime
    intro header
    have hr : readUnary (writeSpaceHeader header) =
        some (header.length, headerBody header) := readUnary_encode _ _
    simp [DomainHeader.unaryPrefix, hr]
  have hsave := pairFields hkey
    (pairFields (compTime hhead htail) (pairFields harg (wireConstant (ea := wire) (eb := id) [])))
  have htag : polyTime blockScanWire (tagged blockScanWire) (some : BlockScan → Option BlockScan) :=
    reencode blockScanWire (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl)
      (FrameEncoding.TableReplyParts.prependTime [true])
  have h := compTime (pairFields (compTime hhead hcount) (compTime hsave htag))
    (concatFields unary (tagged blockScanWire))
  exact reencode (id : Nat × SpaceHeader × Word → Nat × SpaceHeader × Word)
    (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl) h

private def scanArgumentBlock (p : Nat × (SpaceHeader × Word)) : Word :=
  let i := scanInput p
  ((nextBlock^[i.1] i.2).map fun r => r.2.2.2.drop 1).getD []

private theorem dropMarker_time : polyTime id id (fun w : Word => w.drop 1) := by
  have h := finishTagged (fieldId (id : Word → Word))
  let marker (w : Word) : Option Word := if w = [] then none else some (w.drop 1)
  have hmark : polyTime id (tagged id) marker := by
    apply reencode (id : Word → Word) (fun _ => rfl) ?_ AffineHeaderScans.presentWord_time
    rintro (_ | ⟨b,bits⟩) <;> rfl
  exact reencode (id : Word → Word) (fun _ => rfl) (by
    rintro (_ | ⟨b,bits⟩) <;> rfl) (compTime hmark h)

private theorem scanArgumentBlock_time :
    polyTime (fieldPair unary (fieldPair writeSpaceHeader id)) id scanArgumentBlock := by
  have hss := secondField (ea := unary) (eb := fieldPair headerBody (fieldPair id id))
  have hww := secondField (ea := headerBody) (eb := fieldPair id id)
  have hlast := secondField (ea := id) (eb := id)
  have h := compTime scanInput_time
    (compTime iterateBlocks_time
      (finishTagged (compTime hss (compTime hww (compTime hlast dropMarker_time)))))
  exact reencode (id : Nat × SpaceHeader × Word → Nat × SpaceHeader × Word)
    (fun _ => rfl) (fun _ => rfl) h

private def markedLookup (key : Nat) (header : SpaceHeader) (blocks : List (List Nat)) : Word :=
  tagged id (((header.zip blocks).find? fun r => r.1.1 == key).map (fun r => r.2.flatMap unary))

private theorem scanArgument_iterate (key : Nat) (header : SpaceHeader) (input out tail : Word)
    (blocks : List (List Nat)) (hread : readVectorBlocks header input = some (blocks,tail)) :
    nextBlock^[header.length] (some (key,header,input,out)) =
      some (key,[],tail, if out = [] then markedLookup key header blocks else out) := by
  induction header generalizing input out blocks with
  | nil =>
    cases hread
    by_cases ho : out = [] <;> simp [ho, markedLookup, tagged]
  | cons entry header ih =>
    rcases entry with ⟨p,n⟩
    simp only [readVectorBlocks, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hread
    rcases hread with ⟨⟨block,mid⟩, hblock, ⟨rest,finish⟩, htail, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    have hr : readResiduesWord ((p,n),input) = some (block.flatMap unary,mid) := by
      simp [readResiduesWord, hblock]
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [nextBlock, stageBlock, firstHeaderEntry, Option.bind_eq_bind, Option.map_some,
      Option.bind_some, readBlock, hr, Option.pure_def, selectBlock]
    rw [ih mid _ rest htail]
    by_cases ho : out = [] <;> by_cases hp : p = key <;>
      simp [ho, hp, markedLookup, tagged]

private theorem scanArgumentBlock_agrees (key : Nat) (header : SpaceHeader)
    (input tail : Word) (blocks : List (List Nat))
    (hr : readVectorBlocks header input = some (blocks,tail)) :
    scanArgumentBlock (key,header,input) = (vectorBlockAt header blocks key).flatMap unary := by
  change (((nextBlock^[header.length] (some (key,header,input,[]))).map
    fun r => r.2.2.2.drop 1).getD []) = _
  rw [scanArgument_iterate key header input [] tail blocks hr]
  unfold vectorBlockAt markedLookup
  cases (header.zip blocks).find? (fun r => r.1.1 == key) <;> simp [tagged]

private theorem scanArgumentBlock_bound (key : Nat) (header : SpaceHeader) (arg : Word) :
    (scanArgumentBlock (key,header,arg)).length ≤
      2 * (unary key).length + 2 * (writeSpaceHeader header).length + 2 * arg.length + 4 := by
  let init : Option BlockScan := some (key,header,arg,[])
  have h := blockIteration_size init header.length
  have hraw : (headerBody header).length ≤ (writeSpaceHeader header).length := by
    change _ ≤ (unary header.length ++ headerBody header).length
    simp
  have hh : (tagged blockScanWire init).length =
      2 * (unary key).length + 2 * (headerBody header).length + 2 * arg.length + 4 := by
    simp [init, tagged, blockScanWire, fieldPair, TopicsUA.CSP.separatePair_length]
    omega
  unfold scanArgumentBlock scanInput
  change (((nextBlock^[header.length] init).map fun r => r.2.2.2.drop 1).getD []).length ≤ _
  cases he : nextBlock^[header.length] init with
  | none => simp
  | some r =>
    obtain ⟨key',header',arg',out'⟩ := r
    rw [he, hh] at h
    have hlen : (out'.drop 1).length ≤ out'.length := by simp
    simp [tagged, blockScanWire, fieldPair, TopicsUA.CSP.separatePair_length] at h
    change (out'.drop 1).length ≤ _
    simp [unary]
    omega

private def parseHeaderSyntax (input : Word) : Option SpaceHeader :=
  complete (FrameEncodingSpec.readCounted readHeaderEntry input)

private theorem parseHeaderSyntax_time :
    polyTime id (tagged writeSpaceHeader) parseHeaderSyntax := by
  have h := compTime (AffineHeaderScans.SyntaxScan.readHeaderSyntax_time false) completeField_time
  apply reencode (id : Word → Word) (eb := FrameWordScansSpec.reply) (fun _ => rfl) ?_ h
  intro w
  cases hp : FrameEncodingSpec.readCounted readHeaderEntry w with
  | none => simp [parseHeaderSyntax, hp, AffineHeaderScans.SyntaxScan.readHeaderSyntax,
      complete, completeField, tagged, FrameWordScansSpec.reply]
  | some p =>
    rcases p with ⟨header,_ | ⟨b,tail⟩⟩ <;>
      simp [parseHeaderSyntax, hp, AffineHeaderScans.SyntaxScan.readHeaderSyntax,
        complete, completeField, tagged, FrameWordScansSpec.reply]

private def argumentReport (p : Word × (Nat × Nat)) : Word :=
  (do
    let (header, arg) ← unpairWords p.1
    let parameter ← parseHeaderSyntax header
    pure (scanArgumentBlock (p.2.1,parameter,arg))).getD []

private theorem argumentReport_time :
    polyTime (fieldPair id writeHeaderEntry) id argumentReport := by
  let kw := fieldPair unary (fieldPair id id)
  have hkey := compTime (secondField (ea := id) (eb := writeHeaderEntry)) entryKey_time
  have hunpair := retainSome hkey
    (compTime (firstField (ea := id) (eb := writeHeaderEntry)) unpairTime)
  have hfst := firstField (ea := unary) (eb := fieldPair id id)
  have hsnd := secondField (ea := unary) (eb := fieldPair id id)
  have harg := compTime hsnd (secondField (ea := id) (eb := id))
  have hheader := compTime hsnd (firstField (ea := id) (eb := id))
  have hparts := retainSome (pairFields hfst harg) (compTime hheader parseHeaderSyntax_time)
  let wire := fieldPair (fieldPair unary id) writeSpaceHeader
  have hk := compTime (firstField (ea := fieldPair unary id) (eb := writeSpaceHeader))
    (firstField (ea := unary) (eb := id))
  have ha := compTime (firstField (ea := fieldPair unary id) (eb := writeSpaceHeader))
    (secondField (ea := unary) (eb := id))
  have hp := secondField (ea := fieldPair unary id) (eb := writeSpaceHeader)
  have hs := compTime (pairFields hk (pairFields hp ha)) scanArgumentBlock_time
  have hmapped := bindTagged hunpair (remapTagged hparts hs)
  have h := compTime hmapped (finishTagged (fieldId id))
  apply reencode (id : Word × (Nat × Nat) → Word × (Nat × Nat)) (fun _ => rfl) ?_ h
  rintro ⟨store, entry⟩
  cases hpair : unpairWords store with
  | none => simp [argumentReport, hpair]
  | some p =>
    obtain ⟨header,arg⟩ := p
    cases hp : parseHeaderSyntax header <;> simp [argumentReport, hpair, hp]

private theorem argumentReport_bound (p : Word × (Nat × Nat)) :
    (argumentReport p).length ≤ 4 * (p.1.length + (writeHeaderEntry p.2).length + 1) := by
  unfold argumentReport
  cases hpair : unpairWords p.1 with
  | none => simp
  | some r =>
    obtain ⟨header,arg⟩ := r
    cases hp : parseHeaderSyntax header with
    | none => simp [hp]
    | some parameter =>
      have he : p.1 = pairWords header arg := FrameWordScans.codec.2.2 _ _ _ |>.mp hpair
      have hh : header = writeSpaceHeader parameter := by
        unfold parseHeaderSyntax at hp
        cases hparse : FrameEncodingSpec.readCounted readHeaderEntry header with
        | none => simp [hparse, complete] at hp
        | some q =>
          rcases q with ⟨header', _ | ⟨b,tail⟩⟩
          · have hs : header' = parameter := by simpa [hparse, complete] using hp
            rw [← hs]
            simpa using AffineHeaderScans.readHeaderSyntax_exact.mp hparse
          · simp [hparse, complete] at hp
      have hsize := scanArgumentBlock_bound p.2.1 parameter arg
      have hlen := congrArg List.length he
      rw [TopicsUA.CSP.pairWords_length, hh] at hlen
      have hkey : (unary p.2.1).length ≤ (writeHeaderEntry p.2).length := by
        simp [writeHeaderEntry]
      simp only [hp, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.getD_some]
      omega

private theorem alignArgumentBytes_time :
    polyTime (fieldPair (fieldPair writeSpaceHeader writeSpaceHeader) id) id
      (fun p : (SpaceHeader × SpaceHeader) × Word =>
        p.1.2.flatMap (fun b => argumentReport (pairWords (writeSpaceHeader p.1.1) p.2, b))) := by
  let ee := fieldPair writeSpaceHeader writeSpaceHeader
  have hheaders := firstField (ea := ee) (eb := id)
  have hparameter := compTime hheaders (firstField (ea := writeSpaceHeader) (eb := writeSpaceHeader))
  have hambient := compTime hheaders (secondField (ea := writeSpaceHeader) (eb := writeSpaceHeader))
  have harg := secondField (ea := ee) (eb := id)
  have hpair : polyTime (fieldPair writeSpaceHeader id) id
      (fun p : SpaceHeader × Word => pairWords (writeSpaceHeader p.1) p.2) :=
    reencode (fun p : SpaceHeader × Word => (writeSpaceHeader p.1,p.2)) (fun _ => rfl) (fun _ => rfl)
      TopicsUA.CSP.pairWords_polyTime
  have h := compTime (pairFields (compTime (pairFields hparameter harg) hpair) hambient)
    (plainHeaderMap_time argumentReport 4 argumentReport_time argumentReport_bound)
  exact reencode (id : (SpaceHeader × SpaceHeader) × Word → (SpaceHeader × SpaceHeader) × Word)
    (fun _ => rfl) (fun _ => rfl) h

private theorem alignedArgument_time :
    polyTime (fieldPair (fieldPair writeSpaceHeader writeSpaceHeader) id) (tagged id)
      (fun p : (SpaceHeader × SpaceHeader) × Word => (readProperVector p.1.1 p.2).map
        (fun x => writeVectorBlocks (p.1.2.map (fun b => vectorBlockAt p.1.1 x b.1)))) := by
  let e := fieldPair (fieldPair writeSpaceHeader writeSpaceHeader) id
  have hvec : polyTime (fieldPair writeSpaceHeader id) (tagged id)
      (complete ∘ readVectorBlocksWord) := by
    have ha : polyTime (fieldPair writeSpaceHeader id) (tagged (fieldPair id id)) readVectorBlocksWord :=
      reencode (id : SpaceHeader × Word → SpaceHeader × Word) (eb := optionalPair)
        (fun _ => rfl) (fun p => by cases h : readVectorBlocksWord p <;>
          simp [h, tagged, fieldPair, TimeModelSpec.optionalPair]) AffineArrayScans.readVectorBlocks_time
    exact polyTime_comp ha (complete_time id)
  have hparameter := compTime (firstField (ea := fieldPair writeSpaceHeader writeSpaceHeader) (eb := id))
    (firstField (ea := writeSpaceHeader) (eb := writeSpaceHeader))
  have harg := secondField (ea := fieldPair writeSpaceHeader writeSpaceHeader) (eb := id)
  have hkeep := retainSome (fieldId e) (compTime (pairFields hparameter harg) hvec)
  have hout := compTime (firstField (ea := e) (eb := id)) alignArgumentBytes_time
  have h := remapTagged hkeep hout
  apply reencode (id : (SpaceHeader × SpaceHeader) × Word → (SpaceHeader × SpaceHeader) × Word)
    (fun _ => rfl) ?_ h
  rintro ⟨⟨parameter,ambient⟩,arg⟩
  cases hr : readVectorBlocks parameter arg with
  | none => simp [readProperVector, hr, readVectorBlocksWord, complete, tagged]
  | some p =>
    rcases p with ⟨blocks, _ | ⟨b,tail⟩⟩
    · have hsyntax : parseHeaderSyntax (writeSpaceHeader parameter) = some parameter := by
        have hp : FrameEncodingSpec.readCounted readHeaderEntry (writeSpaceHeader parameter) =
            some (parameter, []) := AffineHeaderScans.readHeaderSyntax_exact.mpr (by simp)
        simp [parseHeaderSyntax, hp, complete]
      have hreport : ∀ b : Nat × Nat, argumentReport (pairWords (writeSpaceHeader parameter) arg,b) =
          (vectorBlockAt parameter blocks b.1).flatMap unary := by
        intro b
        simpa [argumentReport, TopicsUA.CSP.unpairWords_pair, hsyntax] using
          scanArgumentBlock_agrees b.1 parameter arg [] blocks hr
      simp [readProperVector, hr, readVectorBlocksWord, complete, tagged, hreport,
        writeVectorBlocks, List.flatMap_map]
    · simp [readProperVector, hr, readVectorBlocksWord, complete, tagged]

end Evaluation

open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

section EvaluationRequest

open AffineArrayScansSpec (writeVectorBlocks)

private def assembleEvaluation (ambient parameter : SpaceHeader) (dense argument : Word) : Word :=
  unary 2 ++ writeSpaceHeader ambient ++
    ambient.flatMap (fun block => unary (AffineHeaderScansSpec.blockWidth parameter block.1)) ++
    dense ++ argument

private theorem evaluationWithChart_time
    (m : Nat)
    (checkedChart : Nat → SpaceHeader × Word → Option (SpaceHeader × Word))
    (hchart : polyTime (fieldPair writeSpaceHeader id) (tagged (fieldPair writeSpaceHeader id))
      (checkedChart m))
    (hWidths : polyTime (fieldPair writeSpaceHeader writeSpaceHeader) id
      (fun p : SpaceHeader × SpaceHeader =>
        p.2.flatMap fun b => unary (AffineHeaderScansSpec.blockWidth p.1 b.1)))
    (hArgument : polyTime (fieldPair (fieldPair writeSpaceHeader writeSpaceHeader) id) (tagged id)
      (fun p : (SpaceHeader × SpaceHeader) × Word =>
        (readProperVector p.1.1 p.2).map fun x =>
          writeVectorBlocks (p.1.2.map fun b => vectorBlockAt p.1.1 x b.1))) :
    polyTime (fieldPair (fieldPair id writeSpaceHeader) (fieldPair id id)) id
      (fun p : (Word × SpaceHeader) × (Word × Word) =>
        (do
          let (parameter, dense) ← checkedChart m (p.1.2, p.2.1)
          let point ← (readProperVector parameter p.2.2).map fun x =>
            writeVectorBlocks (p.1.2.map fun (b : Nat × Nat) => vectorBlockAt parameter x b.1)
          pure (assembleEvaluation p.1.2 parameter dense point)).getD []) := by
  let enc := fieldPair (fieldPair (id : Word → Word) writeSpaceHeader)
    (fieldPair (id : Word → Word) (id : Word → Word))
  have hAmbient : polyTime enc writeSpaceHeader
      (fun p : (Word × SpaceHeader) × (Word × Word) => p.1.2) :=
    polyTime_comp firstField secondField
  have hStored : polyTime enc id (fun p : (Word × SpaceHeader) × (Word × Word) => p.2.1) :=
    polyTime_comp secondField firstField
  have hInput : polyTime enc id (fun p : (Word × SpaceHeader) × (Word × Word) => p.2.2) :=
    polyTime_comp secondField secondField
  have hParsed := retainSome (pairFields hAmbient hInput)
    (polyTime_comp (pairFields hAmbient hStored) hchart)
  let wire := fieldPair (fieldPair writeSpaceHeader (id : Word → Word))
    (fieldPair writeSpaceHeader (id : Word → Word))
  have hA : polyTime wire writeSpaceHeader
      (fun p : (SpaceHeader × Word) × (SpaceHeader × Word) => p.1.1) :=
    polyTime_comp firstField firstField
  have hP : polyTime wire writeSpaceHeader
      (fun p : (SpaceHeader × Word) × (SpaceHeader × Word) => p.2.1) :=
    polyTime_comp secondField firstField
  have hI : polyTime wire id
      (fun p : (SpaceHeader × Word) × (SpaceHeader × Word) => p.1.2) :=
    polyTime_comp firstField secondField
  have hD : polyTime wire id
      (fun p : (SpaceHeader × Word) × (SpaceHeader × Word) => p.2.2) :=
    polyTime_comp secondField secondField
  have hPA := pairFields hP hA
  have widths := polyTime_comp hPA hWidths
  have args := polyTime_comp (pairFields hPA hI) hArgument
  have hHead : polyTime wire id
      (fun p : (SpaceHeader × Word) × (SpaceHeader × Word) => writeSpaceHeader p.1.1) :=
    reencode id (eb := writeSpaceHeader) (fun _ => rfl) (fun _ => rfl) hA
  have hPrefix := polyTime_comp (appendFields hHead (appendFields widths hD))
    (FrameEncoding.TableReplyParts.prependTime (unary 2))
  have hrequest := polyTime_comp (retainSome hPrefix args)
    (finishTagged FrameEncoding.RetainedPair.concatTime)
  apply reencode id (fun _ => rfl) ?_ (polyTime_comp hParsed (finishTagged hrequest))
  rintro ⟨⟨q, ambient⟩, chart, argument⟩
  cases hc : checkedChart m (ambient, chart) with
  | none => simp [Function.comp_def, hc]
  | some chartData =>
    obtain ⟨parameter, dense⟩ := chartData
    cases hx : readProperVector parameter argument <;>
      simp [Function.comp_def, hc, hx, assembleEvaluation, List.append_assoc]

private theorem prepareEvaluation_time_of_scans
    (hHeader : QuotientHeaderReplyTime) (m : Nat)
    (checkedChart : Nat → SpaceHeader × Word → Option (SpaceHeader × Word))
    (hchart : polyTime (fieldPair writeSpaceHeader id) (tagged (fieldPair writeSpaceHeader id))
      (checkedChart m))
    (hchartAgrees : ∀ ambient chart,
      checkedChart m (ambient, chart) = (do
        let (parameter, _) ← readChartWord m ambient chart
        let (_, dense) ← TimeModelSpec.unpairWords chart
        pure (parameter, dense)))
    (hWidths : polyTime (fieldPair writeSpaceHeader writeSpaceHeader) id
      (fun p : SpaceHeader × SpaceHeader =>
        p.2.flatMap fun b => unary (AffineHeaderScansSpec.blockWidth p.1 b.1)))
    (hArgument : polyTime (fieldPair (fieldPair writeSpaceHeader writeSpaceHeader) id) (tagged id)
      (fun p : (SpaceHeader × SpaceHeader) × Word =>
        (readProperVector p.1.1 p.2).map fun x =>
          writeVectorBlocks (p.1.2.map fun b => vectorBlockAt p.1.1 x b.1))) :
    polyTime id id (prepareEvaluation m) := by
  have h := AffineArrayScans.withAdapterTriple_time (withQuotientHeader_time hHeader m
    (evaluationWithChart_time m checkedChart hchart hWidths hArgument))
  apply reencode id (fun _ => rfl) ?_ h
  intro input
  change prepareEvaluation m input =
    ((parseAdapterTriple input).map fun p =>
      ((readQuotientWord m p.1).map fun q =>
        (do
          let (parameter, dense) ← checkedChart m (q.space, p.2.1)
          let point ← (readProperVector parameter p.2.2).map fun x =>
            writeVectorBlocks (q.space.map fun (b : Nat × Nat) => vectorBlockAt parameter x b.1)
          pure (assembleEvaluation q.space parameter dense point)).getD []).getD []).getD []
  cases hparse : parseAdapterTriple input with
  | none => simp [prepareEvaluation, hparse]
  | some p =>
    obtain ⟨quotient, chart, argument⟩ := p
    cases hq : readQuotientWord m quotient with
    | none => simp [prepareEvaluation, hparse, hq]
    | some q =>
      simp only [Option.map_some, Option.getD_some, hq]
      rw [hchartAgrees]
      cases hc : readChartWord m q.space chart with
      | none => simp [prepareEvaluation, hparse, hq, hc]
      | some chartData =>
        obtain ⟨parameter, matrix⟩ := chartData
        cases hd : TimeModelSpec.unpairWords chart with
        | none => simp [prepareEvaluation, hparse, hq, hd]
        | some chartFields =>
          obtain ⟨header, dense⟩ := chartFields
          cases ha : readProperVector parameter argument <;>
            simp [prepareEvaluation, assembleEvaluation, hparse, hq, hc, hd, ha]

end EvaluationRequest

/-- Time the complete evaluation request using the checked quotient header and stored chart. -/
theorem prepareEvaluation_time_conditional :
    QuotientHeaderReplyTime → ReadQuotientPartsTime → ReadQuotientWordExact →
    ReadQuotientWordSound → ReadQuotientWordTime →
    PrepareEvaluationTime := by
  intro hHeader _ _ _ _ m _
  exact prepareEvaluation_time_of_scans hHeader m Evaluation.checkedChart
    (Evaluation.checkedChart_time m) (Evaluation.checkedChart_agrees m)
    Evaluation.alignedWidths_time Evaluation.alignedArgument_time

end TopicsUA.CSP.Runtime.AffineLiftingRequestTime

theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«prepareEvaluation_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTimeSpec».«PrepareEvaluationTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«prepareEvaluation_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«prepareMasks_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTimeSpec».«PrepareMasksTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«prepareMasks_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«prepareSelection_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTimeSpec».«PrepareSelectionTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«prepareSelection_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
theorem _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«readMasks_time» : _root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTimeSpec».«ReadMasksTime» :=
  @_root_.«TopicsUA».«CSP».«Runtime».«AffineLiftingRequestTime».«readMasks_time_conditional» (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«quotientHeaderReply_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientParts_time») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_exact») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_sound») (@_root_.«TopicsUA».«CSP».«Runtime».«AffineQuotientScans».«readQuotientWord_time»)
