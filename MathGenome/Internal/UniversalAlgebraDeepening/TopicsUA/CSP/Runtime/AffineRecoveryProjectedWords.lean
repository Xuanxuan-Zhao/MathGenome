import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryProjectedWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryProjectionLayoutWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.ProjectedRecovery

open Affine
open AffineRecoveryWordsSpec (Port portWord tagOption)
open AffineRecoveryWordsSpec.ProjectionFields (Fields encodeFields optionalFields assemble projectedFields)
open TimeModelSpec (Word unary pairWords separatePair optionalPair unpairWords polyTime)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open FrameWordScans (polyTime_comp)
open private constantTime prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private productWord resultWord resultPair_eq encode_value_time first_time
  second_time pair_time append_time composeOption_time
  withLeft_time id_time unaryRead_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords

set_option backward.isDefEq.respectTransparency false

private theorem resultWord_tagOption :
    resultWord (id : Word → Word) = tagOption := rfl

private theorem resultWord_fields : resultWord encodeFields = optionalFields := by
  funext o
  cases o <;> rfl

private theorem const_time {α : Type} (ea : α → Word) (word : Word) :
    polyTime ea id (fun _ => word) :=
  reencode ea (fun _ => rfl) (fun _ => rfl) (constantTime word)

private theorem prefix_time {α : Type} (ea : α → Word) (tag : Word) :
    polyTime ea id (fun x => tag ++ ea x) :=
  reencode ea (fun _ => rfl) (fun _ => rfl) (prependTime tag)

private theorem optionElse_time {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (hf : polyTime ea eb f) (fallback : β) :
    polyTime (resultWord ea) eb (fun o : Option α => (o.map f).getD fallback) := by
  let defaultWord (input : Word) := if input.isEmpty then eb fallback else []
  have hdefault : polyTime id id defaultWord := by
    apply ControlSummary.boundedLookup 0 _ []
    · intro input hi
      cases input <;> simp_all [defaultWord]
    · intro input
      exact Or.inr rfl
  have hnone : polyTime (resultWord ea) id
      (fun o : Option α => if o.isNone then eb fallback else []) := by
    refine reencode (resultWord ea) (fun _ => rfl) ?_ hdefault
    intro o
    cases o <;> rfl
  have hsome : polyTime (resultWord ea) id
      (fun o : Option α => (o.map (eb ∘ f)).getD []) := RetainedPair.runOptional hf
  refine reencode (id : Option α → Option α) (fun _ => rfl) ?_ (append_time hsome hnone)
  intro o
  cases o <;> simp

private def bitWord {α : Type} (ea : α → Word) (p : Bool × α) : Word :=
  p.1 :: ea p.2

private theorem bitGate_time {α : Type} (ea : α → Word) (b : Bool) :
    polyTime (bitWord ea) (resultWord ea)
      (fun p : Bool × α => if p.1 == b then some p.2 else none) := by
  refine reencode (bitWord ea) (fun _ => rfl) ?_ (stripWirePrefix_time [b])
  rintro ⟨bit, value⟩
  cases bit <;> cases b
  · have h := (stripWirePrefix_exact [false] (false :: ea value) (ea value)).mpr rfl
    simp [bitWord, resultWord, h, tagOption]
  · have h : stripWirePrefix [true] (false :: ea value) = none := by
      cases ho : stripWirePrefix [true] (false :: ea value) with
      | none => rfl
      | some w => simpa using (stripWirePrefix_exact _ _ _).mp ho
    simp [bitWord, resultWord, h, tagOption]
  · have h : stripWirePrefix [false] (true :: ea value) = none := by
      cases ho : stripWirePrefix [false] (true :: ea value) with
      | none => rfl
      | some w => simpa using (stripWirePrefix_exact _ _ _).mp ho
    simp [bitWord, resultWord, h, tagOption]
  · have h := (stripWirePrefix_exact [true] (true :: ea value) (ea value)).mpr rfl
    simp [bitWord, resultWord, h, tagOption]

private theorem branchTime {α β : Type} {ea : α → Word} {eb : β → Word}
    {yes no : α → β} (hy : polyTime ea eb yes) (hn : polyTime ea eb no) :
    polyTime (bitWord ea) eb (fun p : Bool × α => if p.1 then yes p.2 else no p.2) := by
  have hyes := polyTime_comp (bitGate_time ea true) (RetainedPair.runOptional hy)
  have hno := polyTime_comp (bitGate_time ea false) (RetainedPair.runOptional hn)
  refine reencode (id : Bool × α → Bool × α) (fun _ => rfl) ?_ (append_time hyes hno)
  rintro ⟨b, value⟩
  cases b <;> simp

/-- Select the first successful local machine, evaluating the second branch
only when the checked first branch rejects. -/
private theorem orElse_time {α β : Type} {ea : α → Word} {eb : β → Word}
    {f g : α → Option β} (hf : polyTime ea (resultWord eb) f)
    (hg : polyTime ea (resultWord eb) g) :
    polyTime ea (resultWord eb) (fun x => (f x).orElse fun _ => g x) := by
  let pairEnc := productWord (resultWord eb) ea
  have hpair : polyTime ea pairEnc (fun x : α => (f x, x)) :=
    pair_time hf (reencode ea (fun _ => rfl) (fun _ => rfl) id_time)
  have hflag : polyTime (resultWord eb) id
      (fun o : Option β => [o.isNone]) := by
    refine reencode (id : Option β → Option β) (fun _ => rfl) ?_
      (optionElse_time (const_time eb [false]) [true])
    intro o
    cases o <;> rfl
  have hprefix : polyTime pairEnc (bitWord ea)
      (fun p : Option β × α => (p.1.isNone, p.2)) := by
    have hleft := polyTime_comp (first_time (resultWord eb) ea) hflag
    have hright := encode_value_time (second_time (resultWord eb) ea)
    exact reencode (id : Option β × α → Option β × α)
      (fun _ => rfl) (fun _ => rfl) (append_time hleft hright)
  have hfail : polyTime ea (resultWord eb) (fun _ : α => (none : Option β)) :=
    reencode ea (fun _ => rfl) (fun _ => rfl) (constantTime [])
  have hsecond := encode_value_time (polyTime_comp hprefix (branchTime hg hfail))
  have hfirst := encode_value_time (first_time (resultWord eb) ea)
  refine reencode (id : α → α) (fun _ => rfl) ?_
    (polyTime_comp hpair (append_time hfirst hsecond))
  intro x
  change resultWord eb ((f x).orElse fun _ => g x) =
    resultWord eb (f x) ++ resultWord eb (if (f x).isNone then g x else none)
  cases f x <;> simp [resultWord]

private def parsePhasePair (p : Word × Word) : Option (Fields × Word) :=
  (ProjectionFields.splitState p.1).map (fun fields => (fields, p.2))

private theorem parsePhasePair_time :
    polyTime separatePair (resultWord (productWord encodeFields id)) parsePhasePair := by
  have hsplit : polyTime (id : Word → Word) (resultWord encodeFields) ProjectionFields.splitState := by
    rw [resultWord_fields]
    exact ProjectionFields.splitState_time
  have h := withLeft_time (second_time (id : Word → Word) (id : Word → Word))
    (polyTime_comp (first_time (id : Word → Word) (id : Word → Word)) hsplit)
  have hswap : polyTime (productWord (id : Word → Word) encodeFields)
      (productWord encodeFields (id : Word → Word)) (Prod.swap : Word × Fields → Fields × Word) :=
    pair_time (second_time id encodeFields) (first_time id encodeFields)
  have h' := polyTime_comp h (RetainedPair.mapOptionalTime hswap)
  refine reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h'
  intro p
  cases hstate : ProjectionFields.splitState p.1 <;>
    simp [parsePhasePair, hstate, resultWord]

/-- Read a tagged projected continuation and retain the linked payload. -/
private def readPhase (tag input : Word) : Option (Fields × Word) :=
  ((stripWirePrefix tag input).bind unpairWords).bind parsePhasePair

private theorem readPhase_time (tag : Word) :
    polyTime id (resultWord (productWord encodeFields id)) (readPhase tag) := by
  have hunpair : polyTime (id : Word → Word) (resultWord (productWord id id)) unpairWords := by
    rw [resultPair_eq]
    exact TopicsUA.CSP.unpairWords_polyTime
  have hstrip : polyTime id (resultWord (id : Word → Word)) (stripWirePrefix tag) := by
    rw [resultWord_tagOption]
    exact stripWirePrefix_time tag
  exact polyTime_comp (polyTime_comp hstrip (composeOption_time hunpair))
    (composeOption_time parsePhasePair_time)

private theorem readPhase_exact (tag : Word) (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (LiftingQueriesSpec.ProjectedEquation P))
    (payload : Word) :
    readPhase tag (tag ++ pairWords (assemble (projectedFields P cs free rows)) payload) =
      some (projectedFields P cs free rows, payload) := by
  simp [readPhase, (stripWirePrefix_exact _ _ _).mpr rfl, TopicsUA.CSP.unpairWords_pair,
    parsePhasePair, ProjectionFields.splitState_assemble]

/-- Read a word reply paired with a tagged projected continuation. -/
private def readPairedPhase (tag input : Word) : Option (Word × Fields × Word) :=
  (unpairWords input).bind fun p => (readPhase tag p.2).map (Prod.mk p.1)

private theorem readPairedPhase_time (tag : Word) :
    polyTime id (resultWord (productWord id (productWord encodeFields id))) (readPairedPhase tag) := by
  have hunpair : polyTime (id : Word → Word) (resultWord (productWord id id)) unpairWords := by
    rw [resultPair_eq]
    exact TopicsUA.CSP.unpairWords_polyTime
  have hbranch := withLeft_time (first_time (id : Word → Word) (id : Word → Word))
    (polyTime_comp (second_time (id : Word → Word) (id : Word → Word)) (readPhase_time tag))
  exact polyTime_comp hunpair (composeOption_time hbranch)

private theorem readPairedPhase_exact (tag : Word) (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (LiftingQueriesSpec.ProjectedEquation P))
    (result payload : Word) :
    readPairedPhase tag
      (pairWords result (tag ++ pairWords (assemble (projectedFields P cs free rows)) payload)) =
      some (result, projectedFields P cs free rows, payload) := by
  simp [readPairedPhase, TopicsUA.CSP.unpairWords_pair, readPhase_exact]

private theorem portAskSome_time :
    polyTime (productWord id separatePair) portWord
      (fun p : Word × Word × Word => Port.ask (some p.1) p.2.1 p.2.2) := by
  let tagged : Word → Word := (true :: ·)
  have hmask : polyTime (id : Word → Word) tagged id :=
    reencode (eb := (id : Word → Word)) (id : Word → Word)
      (fun _ => rfl) (fun _ => rfl) (prefix_time id [true])
  have packed := pair_time (polyTime_comp (first_time (id : Word → Word) separatePair) hmask)
    (second_time (id : Word → Word) separatePair)
  have hport : polyTime (productWord tagged separatePair) portWord
      (fun p : Word × Word × Word => Port.ask (some p.1) p.2.1 p.2.2) :=
    reencode (fun p : Word × Word × Word => (some p.1, p.2))
      (fun _ => rfl) (fun _ => rfl) portAsk_time
  exact polyTime_comp packed hport

private theorem tagPhase_time (tag : Word) :
    polyTime (productWord encodeFields id) id
      (fun p : Fields × Word => tag ++ pairWords (assemble p.1) p.2) := by
  have hpack : polyTime (productWord encodeFields id) separatePair
      (fun p : Fields × Word => (assemble p.1, p.2)) :=
    pair_time (polyTime_comp (first_time encodeFields id) ProjectionFields.assemble_time)
      (second_time encodeFields id)
  exact polyTime_comp (polyTime_comp hpack TopicsUA.CSP.pairWords_polyTime)
    (prependTime tag)

section EntryTransitions

open Affine.LiftingQueriesSpec
open AffineRecoveryWordsSpec
open FieldArithmeticSpec (Request encodeList encodeSelected encodeSpace)
open TimeModelSpec (readUnary)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def nextAddressBody (p : Nat × Word) : Option (Word × Word) :=
  (UnaryFields.split 2 p.2).map (fun q => (q.1, unary p.1 ++ q.2))

private theorem nextAddressBody_time :
    polyTime (productWord unary id) optionalPair nextAddressBody := by
  have hsplit : polyTime (productWord unary id) (resultWord (productWord id id))
      (fun p : Nat × Word => UnaryFields.split 2 p.2) := by
    rw [resultPair_eq]
    refine reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) ?_
      (polyTime_comp (polyTime_comp (second_time unary id)
        (prependTime (unary 2))) Entry.splitTime)
    intro p
    simp [UnaryFields.splitInput, AffineRecoveryWordsSpec.UnaryFields.splitInput, readUnary_encode]
  have hheld := withLeft_time (first_time unary id) hsplit
  have hright := second_time unary (productWord (id : Word → Word) id)
  have hbuild : polyTime (productWord unary (productWord id id)) (productWord id id)
      (fun p : Nat × Word × Word => (p.2.1, unary p.1 ++ p.2.2)) :=
    pair_time (polyTime_comp hright (first_time id id))
      (append_time (encode_value_time (first_time unary (productWord id id)))
        (polyTime_comp hright (second_time id id)))
  have h := polyTime_comp hheld (RetainedPair.mapOptionalTime hbuild)
  apply reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) ?_ h
  intro p
  cases hs : UnaryFields.split 2 p.2 <;> simp [nextAddressBody, hs, TimeModelSpec.optionalPair, productWord]

private def nextAddress (input : Word) : Option (Word × Word) :=
  (readUnary input).bind nextAddressBody

private theorem nextAddress_time :
    polyTime id (resultWord (productWord id id)) nextAddress := by
  apply polyTime_comp unaryRead_time (composeOption_time ?_)
  rw [resultPair_eq]
  exact nextAddressBody_time

/-- The mask of the tested augmented selection is obtained from checked layout insertion. -/
def selectedMask (insertSelected : Word → Option Word) (fields : Fields) (address : Word) :
    Option Word :=
  insertSelected (pairWords fields.1 (pairWords address fields.2.2.1))

private theorem header_time : polyTime encodeFields id (Prod.fst : Fields → Word) :=
  first_time id (productWord id (productWord id id))

private theorem pending_time : polyTime encodeFields id (fun f : Fields => f.2.1) :=
  polyTime_comp (second_time id (productWord id (productWord id id)))
    (first_time id (productWord id id))

private theorem freeMask_time : polyTime encodeFields id (fun f : Fields => f.2.2.1) := by
  have h := polyTime_comp (second_time id (productWord id (productWord id id)))
    (polyTime_comp (second_time id (productWord id id)) (first_time id id))
  exact h

private theorem rows_time : polyTime encodeFields id (fun f : Fields => f.2.2.2) := by
  have h := polyTime_comp (second_time id (productWord id (productWord id id)))
    (polyTime_comp (second_time id (productWord id id)) (second_time id id))
  exact h

theorem selectedMask_time (insertSelected : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) :
    polyTime (productWord encodeFields id) tagOption
      (fun p : Fields × Word => selectedMask insertSelected p.1 p.2) := by
  have hstate := first_time encodeFields (id : Word → Word)
  have haddress := second_time encodeFields (id : Word → Word)
  have hinner := polyTime_comp
    (pair_time haddress (polyTime_comp hstate freeMask_time)) TopicsUA.CSP.pairWords_polyTime
  exact polyTime_comp (polyTime_comp (pair_time (polyTime_comp hstate header_time) hinner)
    TopicsUA.CSP.pairWords_polyTime) hi

theorem selectedMask_encode (insertSelected : Word → Option Word)
    (hi : AffineRecoveryProjectionLayoutWordsSpec.InsertSelected insertSelected)
    (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) :
    selectedMask insertSelected (projectedFields P (c :: cs) free rows) (encodeCoordinate c) =
      some (encodeSelected P (insert c free)) :=
  hi.2.2 P c free

private def requestAt (insertSelected seedRequest : Word → Option Word)
    (p : Fields × Word) : Option Word := do
  let mask ← selectedMask insertSelected p.1 p.2
  seedRequest (pairWords p.1.1 mask)

private theorem requestAt_time (insertSelected seedRequest : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) (hs : polyTime id tagOption seedRequest) :
    polyTime (productWord encodeFields id) (resultWord id) (requestAt insertSelected seedRequest) := by
  have hsel : polyTime (productWord encodeFields id) (resultWord id)
      (fun p : Fields × Word => selectedMask insertSelected p.1 p.2) :=
    selectedMask_time insertSelected hi
  have h := withLeft_time (polyTime_comp (first_time encodeFields id) header_time) hsel
  have hrequest : polyTime (productWord (id : Word → Word) id) (resultWord id)
      (fun p : Word × Word => seedRequest (pairWords p.1 p.2)) :=
    polyTime_comp TopicsUA.CSP.pairWords_polyTime hs
  apply reencode (id : Fields × Word → Fields × Word) (fun _ => rfl) ?_
    (polyTime_comp h (composeOption_time hrequest))
  intro p
  cases ht : selectedMask insertSelected p.1 p.2 <;> simp [requestAt, ht]

private def seedAt (insertSelected seedRequest : Word → Option Word) (fullness : Bool)
    (p : Fields × (Word × Word)) : Option Port :=
  (requestAt insertSelected seedRequest (p.1, p.2.1)).map
    (fun request => Port.seed request (fullness :: assemble p.1))

private theorem seedAt_time (insertSelected seedRequest : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) (hs : polyTime id tagOption seedRequest)
    (fullness : Bool) :
    polyTime (productWord encodeFields (productWord id id)) (resultWord portWord)
      (seedAt insertSelected seedRequest fullness) := by
  have hfields := first_time encodeFields (productWord (id : Word → Word) id)
  have haddress := polyTime_comp (second_time encodeFields (productWord (id : Word → Word) id))
    (first_time id id)
  have hreq := polyTime_comp (pair_time hfields haddress)
    (requestAt_time insertSelected seedRequest hi hs)
  have hsaved := polyTime_comp (polyTime_comp hfields ProjectionFields.assemble_time)
    (prependTime [fullness])
  have h := withLeft_time hsaved hreq
  have hport : polyTime (productWord (id : Word → Word) id) portWord
      (fun t : Word × Word => Port.seed t.2 t.1) :=
    polyTime_comp (pair_time (second_time id id) (first_time id id)) portSeed_time
  apply reencode (id : Fields × Word × Word → Fields × Word × Word) (fun _ => rfl) ?_
    (polyTime_comp h (RetainedPair.mapOptionalTime hport))
  intro p
  cases ht : requestAt insertSelected seedRequest (p.1, p.2.1) <;>
    simp [seedAt, ht, resultWord, Function.comp_def]

/-- The successful nonempty branch of the pending-coordinate parser. -/
def pendingAddress (input : Word) : Option (Word × Word) :=
  (stripWirePrefix [true] input).bind nextAddress

theorem pendingAddress_time :
    polyTime id (resultWord (productWord id id)) pendingAddress :=
  polyTime_comp (show polyTime id (resultWord id) (stripWirePrefix [true]) from
    stripWirePrefix_time [true]) (composeOption_time nextAddress_time)

theorem pendingAddress_cons {P : PrimeSpace} (c : P.Coordinate) (cs : List P.Coordinate) :
    pendingAddress (encodeList encodeCoordinate (c :: cs)) =
      some (encodeCoordinate c, encodeList encodeCoordinate cs) := by
  let tail := unary cs.length ++ encodeCoordinate c ++ cs.flatMap encodeCoordinate
  have hword : encodeList encodeCoordinate (c :: cs) = true :: tail := by
    simp [encodeList, unary, List.replicate_succ, tail, List.append_assoc]
  have hstart : stripWirePrefix [true] (encodeList encodeCoordinate (c :: cs)) = some tail :=
    (stripWirePrefix_exact _ _ _).mpr hword
  have hread : readUnary tail = some (cs.length, encodeCoordinate c ++ cs.flatMap encodeCoordinate) := by
    simpa [tail, List.append_assoc] using
      readUnary_encode cs.length (encodeCoordinate c ++ cs.flatMap encodeCoordinate)
  have hsplit : UnaryFields.split 2 (encodeCoordinate c ++ cs.flatMap encodeCoordinate) =
      some (encodeCoordinate c, cs.flatMap encodeCoordinate) := by
    simpa [encodeCoordinate, List.append_assoc] using
      Entry.split_fields [c.1.val, c.2.val] (cs.flatMap encodeCoordinate)
  rw [pendingAddress, hstart]
  simp [nextAddress, hread, nextAddressBody, hsplit, encodeList]

private def seedOption (insertSelected seedRequest : Word → Option Word) (fullness : Bool)
    (fields : Fields) : Option Port :=
  (pendingAddress fields.2.1).bind (fun p => seedAt insertSelected seedRequest fullness (fields, p))

private theorem seedOption_time (insertSelected seedRequest : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) (hs : polyTime id tagOption seedRequest)
    (fullness : Bool) :
    polyTime encodeFields (resultWord portWord) (seedOption insertSelected seedRequest fullness) := by
  have hp := polyTime_comp pending_time pendingAddress_time
  have hid : polyTime encodeFields encodeFields (id : Fields → Fields) :=
    reencode encodeFields (fun _ => rfl) (fun _ => rfl) id_time
  have h := withLeft_time hid hp
  apply reencode (id : Fields → Fields) (fun _ => rfl) ?_
    (polyTime_comp h (composeOption_time (seedAt_time insertSelected seedRequest hi hs fullness)))
  intro f
  cases ht : pendingAddress f.2.1 <;> simp [seedOption, ht]

def seedPort (insertSelected seedRequest : Word → Option Word) (fields : Fields) (fullness : Bool) :
    Port :=
  (seedOption insertSelected seedRequest fullness fields).getD (.done [false])

theorem seedPort_time (insertSelected seedRequest : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) (hs : polyTime id tagOption seedRequest)
    (fullness : Bool) :
    polyTime encodeFields portWord (fun fields => seedPort insertSelected seedRequest fields fullness) := by
  have hid : polyTime portWord portWord (id : Port → Port) :=
    reencode portWord (fun _ => rfl) (fun _ => rfl) id_time
  simpa [seedPort, Function.comp_def] using
    polyTime_comp (seedOption_time insertSelected seedRequest hi hs fullness)
      (optionElse_time hid (.done [false]))

theorem seedPort_cons (insertSelected seedRequest : Word → Option Word)
    (hi : AffineRecoveryProjectionLayoutWordsSpec.InsertSelected insertSelected)
    (hs : AffineRecoveryProjectionLayoutWordsSpec.SeedRequest seedRequest)
    (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) (fullness : Bool) :
    let fields := projectedFields P (c :: cs) free rows
    seedPort insertSelected seedRequest fields fullness =
      .seed (Request.seeds (projectionSpace P (insert c free))).encode (fullness :: assemble fields) := by
  have h : seedRequest (pairWords (encodeSpace P) (encodeSelected P (insert c free))) =
      some (Request.seeds (projectionSpace P (insert c free))).encode :=
    hs.2.2 P (insert c free)
  simp [seedPort, seedOption, show (projectedFields P (c :: cs) free rows).2.1 =
    encodeList encodeCoordinate (c :: cs) from rfl, pendingAddress_cons, seedAt, requestAt,
    selectedMask_encode insertSelected hi, show (projectedFields P (c :: cs) free rows).1 =
    encodeSpace P from rfl, h]

private def finishOption (fields : Fields) : Option Port :=
  (stripWirePrefix [false] fields.2.1).map (fun _ => Port.done (true :: fields.2.2.2))

private theorem finishOption_time : polyTime encodeFields (resultWord portWord) finishOption := by
  have hr := polyTime_comp rows_time
    (prependTime [true])
  have he := polyTime_comp pending_time (stripWirePrefix_time [false])
  have h := withLeft_time hr (show polyTime encodeFields (resultWord id)
      (fun f : Fields => stripWirePrefix [false] f.2.1) from he)
  have hdone := RetainedPair.mapOptionalTime (polyTime_comp
    (first_time (id : Word → Word) id) portDone_time)
  apply reencode (id : Fields → Fields) (fun _ => rfl) ?_ (polyTime_comp h hdone)
  intro f
  cases ht : stripWirePrefix [false] f.2.1 <;> simp [finishOption, ht, resultWord, Function.comp_def]

private def advanceOption (insertSelected seedRequest : Word → Option Word) (fields : Fields) :
    Option Port :=
  (finishOption fields).orElse (fun _ => seedOption insertSelected seedRequest true fields)

private theorem advanceOption_time (insertSelected seedRequest : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) (hs : polyTime id tagOption seedRequest) :
    polyTime encodeFields (resultWord portWord) (advanceOption insertSelected seedRequest) :=
  orElse_time finishOption_time (seedOption_time insertSelected seedRequest hi hs true)

/-- Exhaustion returns the accumulated rows. Otherwise request seeds for the next
augmented selection while retaining the unmodified state in the continuation. -/
def advance (insertSelected seedRequest : Word → Option Word) (fields : Fields) : Port :=
  (advanceOption insertSelected seedRequest fields).getD (.done [false])

theorem advance_time (insertSelected seedRequest : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) (hs : polyTime id tagOption seedRequest) :
    polyTime encodeFields portWord (advance insertSelected seedRequest) := by
  have hid : polyTime portWord portWord (id : Port → Port) :=
    reencode portWord (fun _ => rfl) (fun _ => rfl) id_time
  change polyTime encodeFields portWord
    (fun f => (advanceOption insertSelected seedRequest f).getD (.done [false]))
  simpa [Function.comp_def] using
    polyTime_comp (advanceOption_time insertSelected seedRequest hi hs)
      (optionElse_time hid (.done [false]))

theorem advance_nil (insertSelected seedRequest : Word → Option Word)
    (P : PrimeSpace) (free : Finset P.Coordinate) (rows : List (ProjectedEquation P)) :
    advance insertSelected seedRequest (projectedFields P [] free rows) =
      .done (encodeProjection (some rows)) := by
  have h : stripWirePrefix [false] (encodeList (@encodeCoordinate P) []) = some [] :=
    (stripWirePrefix_exact _ _ _).mpr rfl
  simp [advance, advanceOption, finishOption, h, projectedFields, encodeProjection]

theorem advance_cons (insertSelected seedRequest : Word → Option Word)
    (hi : AffineRecoveryProjectionLayoutWordsSpec.InsertSelected insertSelected)
    (hs : AffineRecoveryProjectionLayoutWordsSpec.SeedRequest seedRequest)
    (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) :
    let fields := projectedFields P (c :: cs) free rows
    advance insertSelected seedRequest fields =
      .seed (Request.seeds (projectionSpace P (insert c free))).encode (true :: assemble fields) := by
  dsimp only
  have hzero : stripWirePrefix [false] (projectedFields P (c :: cs) free rows).2.1 = none := by
    cases h : stripWirePrefix [false] (projectedFields P (c :: cs) free rows).2.1 with
    | none => rfl
    | some tail =>
      have he := (stripWirePrefix_exact _ _ _).mp h
      simp [projectedFields, encodeList, unary, List.replicate_succ] at he
  simpa only [advance, advanceOption, finishOption, hzero, Option.map_none, Option.orElse_none,
    seedPort] using seedPort_cons insertSelected seedRequest hi hs P c cs free rows true

/-- Enter the projection loop with the supplied coordinates, mask and rows. -/
def startProjectedFromWord (insertSelected seedRequest : Word → Option Word) (input : Word) : Port :=
  ((ProjectionFields.splitState input).map (advance insertSelected seedRequest)).getD (.done [false])

theorem startProjectedFromWord_time (insertSelected seedRequest : Word → Option Word)
    (hi : polyTime id tagOption insertSelected) (hs : polyTime id tagOption seedRequest) :
    polyTime id portWord (startProjectedFromWord insertSelected seedRequest) :=
  polyTime_comp (show polyTime id (resultWord encodeFields) ProjectionFields.splitState by
    rw [resultWord_fields]; exact ProjectionFields.splitState_time)
    (optionElse_time (advance_time insertSelected seedRequest hi hs) (.done [false]))

theorem startProjectedFromWord_encode (insertSelected seedRequest : Word → Option Word)
    (P : PrimeSpace) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) :
    startProjectedFromWord insertSelected seedRequest (projectedFromInput P cs free rows) =
      advance insertSelected seedRequest (projectedFields P cs free rows) := by
  simp [startProjectedFromWord, ProjectionFields.splitState_projectedFromInput]

end EntryTransitions

section RecoveryTransitions

open Affine
open Affine.LiftingQueriesSpec
open AffineRecoveryWordsSpec (Port portWord encodeCoordinate encodeRecovery encodeRecovered encodeProjected)
open AffineRecoveryWordsSpec.ProjectionFields (Fields encodeFields projectedFields)
open AffineRecoveryProjectedWordsSpec (tagRecovery ContinuesRecovery ScalarEquation)
open FieldArithmeticSpec (encodeList encodeSelected)
open TimeModelSpec (Word pairWords unpairWords separatePair polyTime)

private def selectedWithTail (insertSelected : Word → Option Word)
    (fields : Fields) : Option (Word × Word) :=
  (pendingAddress fields.2.1).bind fun (address, pending) =>
    (selectedMask insertSelected fields address).map (Prod.mk pending)

private theorem selectedWithTail_step_time {insertSelected : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected) :
    polyTime (productWord encodeFields separatePair) (resultWord separatePair)
      (fun p : Fields × (Word × Word) =>
        (selectedMask insertSelected p.1 p.2.1).map (Prod.mk p.2.2)) := by
  have hf := first_time encodeFields separatePair
  have hs := second_time encodeFields separatePair
  have hx := pair_time hf (polyTime_comp hs (first_time (id : Word → Word) id))
  have ht := polyTime_comp hx (selectedMask_time insertSelected hi)
  exact withLeft_time (polyTime_comp hs (second_time (id : Word → Word) id)) ht

private theorem selectedWithTail_time {insertSelected : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected) :
    polyTime encodeFields (resultWord separatePair) (selectedWithTail insertSelected) := by
  have hp := polyTime_comp (second_time (id : Word → Word) (productWord id (productWord id id)))
    (first_time (id : Word → Word) (productWord id id))
  have ht := polyTime_comp hp pendingAddress_time
  have hid : polyTime encodeFields encodeFields (id : Fields → Fields) :=
    reencode encodeFields (fun _ => rfl) (fun _ => rfl) id_time
  have hm := withLeft_time hid ht
  refine reencode (id : Fields → Fields) (fun _ => rfl) ?_
    (polyTime_comp hm (composeOption_time (selectedWithTail_step_time hi)))
  intro fields
  cases h : pendingAddress fields.2.1 <;> simp [selectedWithTail, Function.comp_def, h]

private theorem selectedWithTail_encode {insertSelected : Word → Option Word}
    (hi : AffineRecoveryProjectionLayoutWordsSpec.InsertSelected insertSelected)
    (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (ProjectedEquation P)) :
    selectedWithTail insertSelected (projectedFields P (c :: cs) free rows) =
      some (encodeList encodeCoordinate cs, encodeSelected P (insert c free)) := by
  have hp : pendingAddress (projectedFields P (c :: cs) free rows).2.1 =
      some (encodeCoordinate c, encodeList encodeCoordinate cs) := pendingAddress_cons c cs
  simp [selectedWithTail, hp, selectedMask_encode insertSelected hi P c cs free rows]

private def readLinkedPair (tag input : Word) : Option (Word × Word) :=
  (stripWirePrefix tag input).bind unpairWords

private theorem readLinkedPair_time (tag : Word) :
    polyTime id (resultWord separatePair) (readLinkedPair tag) := by
  have hunpair : polyTime id (resultWord separatePair) unpairWords := by
    change polyTime id (resultWord (productWord id id)) unpairWords
    rw [resultPair_eq]
    exact TopicsUA.CSP.unpairWords_polyTime
  exact polyTime_comp (stripWirePrefix_time tag) (composeOption_time hunpair)

private theorem stripOwnTag (tag payload : Word) :
    stripWirePrefix tag (tag ++ payload) = some payload :=
  (stripWirePrefix_exact _ _ _).mpr rfl

private theorem stripOtherTag (tag input : Word) (h : ∀ tail, input ≠ tag ++ tail) :
    stripWirePrefix tag input = none := by
  cases hs : stripWirePrefix tag input with
  | none => rfl
  | some tail => exact (h tail ((stripWirePrefix_exact _ _ _).mp hs)).elim

private theorem readLinkedPair_exact (tag request saved : Word) :
    readLinkedPair tag (tag ++ pairWords request saved) = some (request, saved) := by
  simp [readLinkedPair, stripOwnTag, TopicsUA.CSP.unpairWords_pair]

private def recoveryAskTag : Word := [true, true, true, false, false]
private def recoveryScalarTag : Word := [true, false, true]
private def recoveryRowTag : Word := [false, true]

private def retagAsk (p : (Fields × (Word × Word)) × (Word × Word)) : Port :=
  .ask (some p.2.2) p.1.2.1 (tagRecovery p.1.1 p.1.2.2)

private theorem retagAsk_time :
    polyTime (productWord (productWord encodeFields separatePair) separatePair)
      portWord retagAsk := by
  let ea := productWord (productWord encodeFields separatePair) separatePair
  have ht : polyTime ea (productWord encodeFields separatePair) Prod.fst :=
    first_time (productWord encodeFields separatePair) separatePair
  have hs := polyTime_comp (second_time (productWord encodeFields separatePair) separatePair)
    (second_time (id : Word → Word) id)
  have ht₁ := polyTime_comp ht (first_time encodeFields separatePair)
  have ht₂ := polyTime_comp ht (second_time encodeFields separatePair)
  have hp := polyTime_comp ht₂ (first_time (id : Word → Word) id)
  have htag := polyTime_comp
    (pair_time ht₁ (polyTime_comp ht₂ (second_time (id : Word → Word) id)))
    (tagPhase_time [true, true, false])
  exact polyTime_comp (pair_time hs (pair_time hp htag)) portAskSome_time

private def linkedAsk (insertSelected : Word → Option Word)
    (p : Fields × (Word × Word)) : Option Port :=
  (selectedWithTail insertSelected p.1).map (fun pos => retagAsk (p, pos))

private theorem linkedAsk_time {insertSelected : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected) :
    polyTime (productWord encodeFields separatePair) (resultWord portWord) (linkedAsk insertSelected) := by
  have hid : polyTime (productWord encodeFields separatePair)
      (productWord encodeFields separatePair) (id : Fields × (Word × Word) → _) :=
    reencode (productWord encodeFields separatePair) (fun _ => rfl) (fun _ => rfl) id_time
  refine reencode (id : Fields × (Word × Word) → _) (fun _ => rfl) (fun p => ?_)
    (polyTime_comp
      (withLeft_time hid (polyTime_comp (first_time encodeFields separatePair)
        (selectedWithTail_time hi)))
      (RetainedPair.mapOptionalTime retagAsk_time))
  simp [linkedAsk, resultWord, Function.comp_def, Option.map_map]

private def linkedScalar (p : Fields × (Word × Word)) : Port :=
  .scalar p.2.1 (tagRecovery p.1 p.2.2)

private theorem linkedScalar_time :
    polyTime (productWord encodeFields separatePair) portWord linkedScalar := by
  have hs := second_time encodeFields separatePair
  have hreq := polyTime_comp hs (first_time (id : Word → Word) id)
  have htag := polyTime_comp
    (pair_time (first_time encodeFields separatePair)
      (polyTime_comp hs (second_time (id : Word → Word) id)))
    (tagPhase_time [true, true, false])
  exact polyTime_comp (pair_time hreq htag) portScalar_time

private def addLinkedRow (p : (Fields × Word) × (Word × Word)) : Option Fields :=
  (ProjectionFields.prependRow (p.2.2 ++ p.1.2, p.1.1.2.2.2)).map fun rows =>
    (p.1.1.1, p.2.1, p.1.1.2.2.1, rows)

private theorem addLinkedRow_time :
    polyTime (productWord (productWord encodeFields id) separatePair)
      (resultWord encodeFields) addLinkedRow := by
  let el := productWord encodeFields (id : Word → Word)
  have hl := first_time el separatePair
  have hf := polyTime_comp hl (first_time encodeFields (id : Word → Word))
  have hr := second_time el separatePair
  have hrow := append_time
    (polyTime_comp hr (second_time (id : Word → Word) id))
    (polyTime_comp hl (second_time encodeFields (id : Word → Word)))
  have hp := polyTime_comp hf
    (second_time (id : Word → Word) (productWord id (productWord id id)))
  have hm := polyTime_comp hp (second_time (id : Word → Word) (productWord id id))
  have hnew := polyTime_comp
    (pair_time hrow (polyTime_comp hm (second_time (id : Word → Word) id)))
    ProjectionFields.prependRow_time
  have hkeep := pair_time (polyTime_comp hf
    (first_time (id : Word → Word) (productWord id (productWord id id))))
    (pair_time (polyTime_comp hr (first_time (id : Word → Word) id))
      (polyTime_comp hm (first_time (id : Word → Word) id)))
  let eKeep := productWord (id : Word → Word) (productWord id id)
  have hleft := first_time eKeep (id : Word → Word)
  have htail := polyTime_comp hleft (second_time (id : Word → Word) (productWord id id))
  have hpack : polyTime (productWord eKeep id) encodeFields
      (fun p : (Word × Word × Word) × Word => (p.1.1, p.1.2.1, p.1.2.2, p.2)) :=
    pair_time (polyTime_comp hleft (first_time (id : Word → Word) (productWord id id)))
      (pair_time (polyTime_comp htail (first_time (id : Word → Word) id))
        (pair_time (polyTime_comp htail (second_time (id : Word → Word) id))
          (second_time eKeep (id : Word → Word))))
  refine reencode (id : (Fields × Word) × (Word × Word) → _) (fun _ => rfl) (fun p => ?_)
    (polyTime_comp (withLeft_time hkeep hnew) (RetainedPair.mapOptionalTime hpack))
  simp [addLinkedRow, resultWord, Function.comp_def, Option.map_map]

private def linkedRow (insertSelected seedRequest : Word → Option Word)
    (p : Fields × Word) : Option Port :=
  ((selectedWithTail insertSelected p.1).bind (fun pos => addLinkedRow (p, pos))).map
    (advance insertSelected seedRequest)

private theorem linkedRow_time {insertSelected seedRequest : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected)
    (hs : polyTime id AffineRecoveryWordsSpec.tagOption seedRequest) :
    polyTime (productWord encodeFields id) (resultWord portWord) (linkedRow insertSelected seedRequest) := by
  have hid : polyTime (productWord encodeFields id) (productWord encodeFields id)
      (id : Fields × Word → _) :=
    reencode (productWord encodeFields id) (fun _ => rfl) (fun _ => rfl) id_time
  have h := withLeft_time hid (polyTime_comp (first_time encodeFields (id : Word → Word))
    (selectedWithTail_time hi))
  refine reencode (id : Fields × Word → _) (fun _ => rfl) (fun p => ?_)
    (polyTime_comp (polyTime_comp h (composeOption_time addLinkedRow_time))
      (RetainedPair.mapOptionalTime (advance_time insertSelected seedRequest hi hs)))
  simp [linkedRow, resultWord, Function.comp_def, Option.bind_map]

private def recoverAsk (insertSelected : Word → Option Word) (p : Fields × Word) : Option Port :=
  ((readLinkedPair recoveryAskTag p.2).map (Prod.mk p.1)).bind (linkedAsk insertSelected)

private def recoverScalar (p : Fields × Word) : Option Port :=
  ((readLinkedPair recoveryScalarTag p.2).map (Prod.mk p.1)).map linkedScalar

private def recoverRow (insertSelected seedRequest : Word → Option Word)
    (p : Fields × Word) : Option Port :=
  ((stripWirePrefix recoveryRowTag p.2).map (Prod.mk p.1)).bind
    (linkedRow insertSelected seedRequest)

private theorem recoverAsk_time {insertSelected : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected) :
    polyTime (productWord encodeFields id) (resultWord portWord) (recoverAsk insertSelected) :=
  polyTime_comp
    (withLeft_time (first_time encodeFields (id : Word → Word))
      (polyTime_comp (second_time encodeFields (id : Word → Word))
        (readLinkedPair_time recoveryAskTag)))
    (composeOption_time (linkedAsk_time hi))

private theorem recoverScalar_time :
    polyTime (productWord encodeFields id) (resultWord portWord) recoverScalar :=
  polyTime_comp
    (withLeft_time (first_time encodeFields (id : Word → Word))
      (polyTime_comp (second_time encodeFields (id : Word → Word))
        (readLinkedPair_time recoveryScalarTag)))
    (RetainedPair.mapOptionalTime linkedScalar_time)

private theorem recoverRow_time {insertSelected seedRequest : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected)
    (hs : polyTime id AffineRecoveryWordsSpec.tagOption seedRequest) :
    polyTime (productWord encodeFields id) (resultWord portWord) (recoverRow insertSelected seedRequest) :=
  polyTime_comp
    (withLeft_time (first_time encodeFields (id : Word → Word))
      (polyTime_comp (second_time encodeFields (id : Word → Word))
        (stripWirePrefix_time recoveryRowTag)))
    (composeOption_time (linkedRow_time hi hs))

private def recoveryStep (insertSelected seedRequest : Word → Option Word)
    (p : Fields × Word) : Port :=
  ((recoverAsk insertSelected p).orElse fun _ =>
    (recoverScalar p).orElse fun _ => recoverRow insertSelected seedRequest p).getD (.done [false])

private theorem recoveryStep_time {insertSelected seedRequest : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected)
    (hs : polyTime id AffineRecoveryWordsSpec.tagOption seedRequest) :
    polyTime (productWord encodeFields id) portWord (recoveryStep insertSelected seedRequest) := by
  have h := orElse_time (recoverAsk_time hi)
    (orElse_time recoverScalar_time (recoverRow_time hi hs))
  have hid : polyTime portWord portWord (id : Port → Port) :=
    reencode portWord (fun _ => rfl) (fun _ => rfl) id_time
  refine reencode (id : Fields × Word → _) (fun _ => rfl) (fun p => ?_)
    (polyTime_comp h (optionElse_time hid (.done [false])))
  simp [recoveryStep]

/-- Process a linked port while preserving the ambient state and wrapping its saved word. -/
def continueRecovery (insertSelected seedRequest : Word → Option Word)
    (p : Fields × Port) : Port :=
  recoveryStep insertSelected seedRequest (p.1, portWord p.2)

theorem continueRecovery_time {insertSelected seedRequest : Word → Option Word}
    (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected)
    (hs : polyTime id AffineRecoveryWordsSpec.tagOption seedRequest) :
    polyTime (productWord encodeFields portWord) portWord (continueRecovery insertSelected seedRequest) :=
  reencode (fun p : Fields × Port => (p.1, portWord p.2)) (fun _ => rfl) (fun _ => rfl)
    (recoveryStep_time hi hs)

private theorem linkedAsk_wire (point saved : Word) :
    portWord (.ask none point saved) = recoveryAskTag ++ pairWords point saved := rfl

private theorem linkedScalar_wire (request saved : Word) :
    portWord (.scalar request saved) = recoveryScalarTag ++ pairWords request saved := rfl

private theorem linkedDone_wire (row : Word) :
    portWord (.done (true :: row)) = recoveryRowTag ++ row := rfl

theorem continueRecovery_equations {insertSelected seedRequest : Word → Option Word}
    (hi : AffineRecoveryProjectionLayoutWordsSpec.InsertSelected insertSelected) :
    ContinuesRecovery (advance insertSelected seedRequest)
      (continueRecovery insertSelected seedRequest) := by
  constructor
  · intro P c cs free rows e
    dsimp only
    have hr := ProjectionFields.prependRow_encode
      (⟨insert c free, e⟩ : ProjectedEquation P) rows
    have ha : ∀ row, stripWirePrefix recoveryAskTag (recoveryRowTag ++ row) = none := by
      intro row
      exact stripOtherTag _ _ (by simp [recoveryAskTag, recoveryRowTag])
    have hs : ∀ row, stripWirePrefix recoveryScalarTag (recoveryRowTag ++ row) = none := by
      intro row
      exact stripOtherTag _ _ (by simp [recoveryScalarTag, recoveryRowTag])
    have hx := selectedWithTail_encode hi P c cs free rows
    simp only [continueRecovery, encodeRecovery, linkedDone_wire, recoveryStep, recoverAsk,
      recoverScalar, recoverRow, readLinkedPair, ha, hs, stripOwnTag, Option.bind_none,
      Option.map_none, Option.map_some, Option.orElse, linkedRow, hx, Option.bind_some]
    change (addLinkedRow (_, _) |>.map (advance insertSelected seedRequest) |>.getD (.done [false])) = _
    unfold addLinkedRow
    change (ProjectionFields.prependRow (encodeProjected (⟨insert c free, e⟩ :
      ProjectedEquation P), encodeList encodeProjected rows) |>.map _ |>.map _ |>.getD _) = _
    rw [hr]
    rfl
  constructor
  · intro P c cs free rows point saved
    dsimp only
    simp [continueRecovery, recoveryStep, recoverAsk, linkedAsk_wire, readLinkedPair_exact,
      linkedAsk, selectedWithTail_encode hi, retagAsk]
  constructor
  · intro P c cs free rows request saved
    dsimp only
    have ha : stripWirePrefix recoveryAskTag
        (recoveryScalarTag ++ pairWords request saved) = none :=
      stripOtherTag _ _ (by simp [recoveryAskTag, recoveryScalarTag])
    simp [continueRecovery, recoveryStep, recoverAsk, linkedScalar_wire, readLinkedPair, ha,
      recoverScalar, stripOwnTag, TopicsUA.CSP.unpairWords_pair, linkedScalar]
  · intro P c cs free rows
    have ha : stripWirePrefix recoveryAskTag (portWord (.done [false])) = none :=
      stripOtherTag _ _ (by simp [recoveryAskTag, portWord])
    have hs : stripWirePrefix recoveryScalarTag (portWord (.done [false])) = none :=
      stripOtherTag _ _ (by simp [recoveryScalarTag, portWord])
    have hr : stripWirePrefix recoveryRowTag (portWord (.done [false])) = none :=
      stripOtherTag _ _ (by simp [recoveryRowTag, portWord])
    simp [continueRecovery, recoveryStep, recoverAsk, recoverScalar, recoverRow, readLinkedPair, ha, hs, hr]

private def scalarReply (resumeLinked : Word → Port) (p : Word × Fields × Word) : Fields × Port :=
  (p.2.1, resumeLinked (pairWords p.1 p.2.2))

private theorem scalarReply_time {resumeLinked : Word → Port}
    (hl : polyTime id portWord resumeLinked) :
    polyTime (productWord id (productWord encodeFields id))
      (productWord encodeFields portWord) (scalarReply resumeLinked) := by
  have ht := second_time (id : Word → Word) (productWord encodeFields id)
  have hf := polyTime_comp ht (first_time encodeFields (id : Word → Word))
  have hcall := polyTime_comp
    (pair_time (first_time (id : Word → Word) (productWord encodeFields id))
      (polyTime_comp ht (second_time encodeFields (id : Word → Word))))
    (polyTime_comp TopicsUA.CSP.pairWords_polyTime hl)
  exact pair_time hf hcall

/-- Forward the actual scalar result to the linked receiver, then route its next port. -/
def resumeProjectedScalar (insertSelected seedRequest : Word → Option Word)
    (resumeLinked : Word → Port) (input : Word) : Port :=
  ((readPairedPhase [true, true, false] input).map fun p =>
    continueRecovery insertSelected seedRequest (scalarReply resumeLinked p)).getD (.done [false])

theorem resumeProjectedScalar_time {insertSelected seedRequest : Word → Option Word}
    {resumeLinked : Word → Port} (hi : polyTime id AffineRecoveryWordsSpec.tagOption insertSelected)
    (hs : polyTime id AffineRecoveryWordsSpec.tagOption seedRequest)
    (hl : polyTime id portWord resumeLinked) :
    polyTime id portWord (resumeProjectedScalar insertSelected seedRequest resumeLinked) :=
  polyTime_comp (readPairedPhase_time [true, true, false])
    (optionElse_time (polyTime_comp (scalarReply_time hl) (continueRecovery_time hi hs)) (.done [false]))

theorem resumeProjectedScalar_equation (insertSelected seedRequest : Word → Option Word)
    (resumeLinked : Word → Port) :
    ScalarEquation resumeLinked (continueRecovery insertSelected seedRequest)
      (resumeProjectedScalar insertSelected seedRequest resumeLinked) := by
  intro P c cs free rows saved result
  dsimp only
  unfold resumeProjectedScalar tagRecovery
  rw [readPairedPhase_exact [true, true, false] P (c :: cs) free rows result saved]
  rfl

end RecoveryTransitions

section ProjectionReplies

open Affine
open AffineRecoveryWordsSpec
open AffineRecoveryWordsSpec.ProjectionFields (Fields assemble encodeFields projectedFields)
open AffineRecoveryProjectedWordsSpec
open AffineRecoveryProjectionLayoutWordsSpec (ProjectHeader InsertSelected SeedRequest
  projectInput insertInput)
open FieldArithmeticSpec (Request encodeList encodeSelected encodeVector)
open TimeModelSpec (Word unary readUnary pairWords unpairWords separatePair optionalPair polyTime)
open FrameWordScans (polyTime_comp)
open FrameWordScansSpec (writeCounted)
open FrameEncoding.RetainedPair (reencode)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private headerTally headerTally_time headerTally_encode
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords


private abbrev stateBatchWord : Fields × Word → Word :=
  productWord encodeFields id

/-- Retain the first supplied point and decrement the number of remaining points. -/
private def takePointRecord (input : Word) : Option (Word × Word) := do
  let body ← stripWirePrefix [true] input
  let (n, stream) ← readUnary body
  let (point, tail) ← unpairWords stream
  pure (point, unary n ++ tail)

private theorem takePointRecord_encode (point : Word) (rest : List Word) :
    takePointRecord (writeCounted (point :: rest)) = some (point, writeCounted rest) := by
  have hp : stripWirePrefix [true] (writeCounted (point :: rest)) =
      some (unary rest.length ++ pairWords point [] ++
        rest.flatMap (fun w => pairWords w [])) := by
    apply (stripWirePrefix_exact _ _ _).2
    simp [writeCounted, unary, List.replicate_succ, List.append_assoc]
  simp only [takePointRecord, hp, Option.bind_eq_bind, Option.bind_some]
  rw [List.append_assoc, readUnary_encode]
  rw [show pairWords point [] ++ rest.flatMap (fun w => pairWords w []) =
      pairWords point (rest.flatMap (fun w => pairWords w [])) by
        simp [TimeModelSpec.pairWords, List.append_assoc]]
  simp only [Option.bind_some, TopicsUA.CSP.unpairWords_pair]
  rfl

private def fullnessAccepted (insertSelected seedRequest : Word → Option Word)
    (p : Fields × Word) : Option Port := do
  let _ ← stripWirePrefix [false] p.2
  let (pending, mask) ← selectedWithTail insertSelected p.1
  pure (advance insertSelected seedRequest (p.1.1, pending, mask, p.1.2.2.2))

private def fullnessVisit (insertSelected : Word → Option Word) (p : Fields × Word) :
    Option Port := do
  let (point, rest) ← takePointRecord p.2
  let (_, mask) ← selectedWithTail insertSelected p.1
  pure (.ask (some mask) point (tagFullness p.1 rest))

def continueFullness (insertSelected seedRequest : Word → Option Word)
    (p : Fields × Word) : Port :=
  ((fullnessVisit insertSelected p).orElse (fun _ =>
    fullnessAccepted insertSelected seedRequest p)).getD (.done [false])

theorem continuesFullness {insertSelected seedRequest : Word → Option Word}
    (hinsert : InsertSelected insertSelected) :
    ContinuesFullness (advance insertSelected seedRequest)
      (continueFullness insertSelected seedRequest) := by
  constructor
  · intro P c cs free rows
    have hz : stripWirePrefix [false] (writeCounted []) = some [] :=
      (stripWirePrefix_exact _ _ _).2 rfl
    have hn : stripWirePrefix [true] (writeCounted []) = none := by
      cases h : stripWirePrefix [true] (writeCounted []) with
      | none => rfl
      | some w => have he := (stripWirePrefix_exact _ _ _).1 h; cases he
    simp [continueFullness, fullnessVisit, fullnessAccepted, takePointRecord, hz, hn,
      selectedWithTail_encode hinsert, Option.orElse]
    rfl
  · intro P c cs free rows point rest
    simp [continueFullness, fullnessVisit, takePointRecord_encode, selectedWithTail_encode hinsert,
      Option.orElse]

private def readSeedPhase (phase : Bool) (input : Word) : Option (Fields × Word) := do
  let (result, saved) ← unpairWords input
  let stateWord ← stripWirePrefix [phase] saved
  let fields ← ProjectionFields.splitState stateWord
  pure (fields, result)

private theorem readSeedPhase_encode (phase : Bool) (P : PrimeSpace) (cs : List P.Coordinate)
    (free : Finset P.Coordinate) (rows : List (LiftingQueriesSpec.ProjectedEquation P)) (result : Word) :
    readSeedPhase phase (pairWords result (phase :: assemble (projectedFields P cs free rows))) =
      some (projectedFields P cs free rows, result) := by
  have hs := (stripWirePrefix_exact [phase] (phase :: assemble (projectedFields P cs free rows))
    (assemble (projectedFields P cs free rows))).2 rfl
  rw [readSeedPhase, TopicsUA.CSP.unpairWords_pair]
  simp [hs, ProjectionFields.splitState_assemble]

private theorem readSeedPhase_wrong (phase : Bool) (state result : Word) :
    readSeedPhase (!phase) (pairWords result (phase :: state)) = none := by
  have hn : stripWirePrefix [!phase] (phase :: state) = none := by
    cases h : stripWirePrefix [!phase] (phase :: state) with
    | none => rfl
    | some w =>
      have he := (stripWirePrefix_exact _ _ _).1 h
      cases phase <;> simp at he
  simp [readSeedPhase, TopicsUA.CSP.unpairWords_pair, hn]

private def compressedArgs (projectHeader insertSelected : Word → Option Word)
    (p : Fields × Word) : Option (Fields × (Word × Word)) := do
  let (_, mask) ← selectedWithTail insertSelected p.1
  let header ← projectHeader (pairWords p.1.1 mask)
  pure (p.1, (header, p.2))

private theorem compressedArgs_encode {projectHeader insertSelected : Word → Option Word}
    (hproject : ProjectHeader projectHeader) (hinsert : InsertSelected insertSelected)
    (P : PrimeSpace) (c : P.Coordinate) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (LiftingQueriesSpec.ProjectedEquation P)) (result : Word) :
    compressedArgs projectHeader insertSelected (projectedFields P (c :: cs) free rows, result) =
      some (projectedFields P (c :: cs) free rows,
        (FieldArithmeticSpec.encodeSpace (LiftingQueriesSpec.projectionSpace P (insert c free)), result)) := by
  unfold compressedArgs
  rw [show (projectedFields P (c :: cs) free rows, result).1 =
    projectedFields P (c :: cs) free rows from rfl, selectedWithTail_encode hinsert]
  change (projectHeader (projectInput P (insert c free))).bind _ = _
  rw [hproject.2.2 P (insert c free)]
  rfl

private def seedFullness (projectHeader insertSelected seedRequest : Word → Option Word)
    (input : Word) : Option Port := do
  let args ← readSeedPhase true input
  let (fields, header, result) ← compressedArgs projectHeader insertSelected args
  let batch ← Entry.seedRecords (unary (headerTally header), result)
  pure (continueFullness insertSelected seedRequest (fields, batch))

private def seedRecovery (projectHeader insertSelected seedRequest : Word → Option Word)
    (startLinked : Word → Port) (input : Word) : Option Port :=
  ((readSeedPhase false input).bind (compressedArgs projectHeader insertSelected)).map
    (fun p => continueRecovery insertSelected seedRequest (p.1, startLinked (pairWords p.2.1 p.2.2)))

def resumeProjectedSeed (projectHeader insertSelected seedRequest : Word → Option Word)
    (startLinked : Word → Port) (input : Word) : Port :=
  ((seedFullness projectHeader insertSelected seedRequest input).orElse (fun _ =>
    seedRecovery projectHeader insertSelected seedRequest startLinked input)).getD (.done [false])

theorem seedEquations {projectHeader insertSelected seedRequest : Word → Option Word}
    (hproject : ProjectHeader projectHeader) (hinsert : InsertSelected insertSelected)
    (startLinked : Word → Port) :
    SeedEquations startLinked (continueFullness insertSelected seedRequest)
      (continueRecovery insertSelected seedRequest)
      (resumeProjectedSeed projectHeader insertSelected seedRequest startLinked) := by
  constructor
  · intro P c cs free rows batch
    simp only [resumeProjectedSeed, seedFullness, readSeedPhase_encode,
      compressedArgs_encode hproject hinsert, Option.bind_eq_bind, Option.bind_some]
    rw [headerTally_encode, ScopedFieldWords.coordinateCount, Entry.seedRecords_encode]
    rfl
  · intro P c cs free rows batch
    have hn := readSeedPhase_wrong false (assemble (projectedFields P (c :: cs) free rows))
      (encodeSeedBatch _ batch)
    change readSeedPhase true (pairWords (encodeSeedBatch _ batch)
      (false :: assemble (projectedFields P (c :: cs) free rows))) = none at hn
    simp [resumeProjectedSeed, seedFullness, hn, seedRecovery, readSeedPhase_encode,
      compressedArgs_encode hproject hinsert, linkedBatchInput, Option.orElse]


private def boolInitial (insertSelected seedRequest : Word → Option Word)
    (input : Word) : Option Port :=
  (readPhase [true, true, false, false] input).map
    (fun p => advance insertSelected seedRequest p.1)

private def boolFullnessYes (insertSelected seedRequest : Word → Option Word)
    (input : Word) : Option Port :=
  (readPhase [true, true, false, true] input).map (continueFullness insertSelected seedRequest)

private def boolFullnessNo (insertSelected seedRequest : Word → Option Word)
    (input : Word) : Option Port :=
  (readPhase [false, true, false, true] input).map
    (fun p => seedPort insertSelected seedRequest p.1 false)

private def boolRecovery (insertSelected seedRequest : Word → Option Word)
    (resumeLinked : Word → Port) (reply : Bool) (input : Word) : Option Port :=
  (readPhase [reply, true, true, false] input).map
    (fun p => continueRecovery insertSelected seedRequest (p.1, resumeLinked (reply :: p.2)))

def resumeProjectedBool (insertSelected seedRequest : Word → Option Word)
    (resumeLinked : Word → Port) (input : Word) : Port :=
  ((boolInitial insertSelected seedRequest input).orElse (fun _ =>
    (boolFullnessYes insertSelected seedRequest input).orElse (fun _ =>
      (boolFullnessNo insertSelected seedRequest input).orElse (fun _ =>
        (boolRecovery insertSelected seedRequest resumeLinked true input).orElse (fun _ =>
          boolRecovery insertSelected seedRequest resumeLinked false input))))).getD (.done [false])

private theorem readPhase_wrong {tag other : Word} (h : tag ≠ other)
    (hlen : tag.length = other.length) (state payload : Word) :
    readPhase tag (other ++ pairWords state payload) = none := by
  have hn : stripWirePrefix tag (other ++ pairWords state payload) = none := by
    cases hs : stripWirePrefix tag (other ++ pairWords state payload) with
    | none => rfl
    | some suffix =>
      have he := (stripWirePrefix_exact _ _ _).1 hs
      apply False.elim
      apply h
      have ht := congrArg (List.take tag.length) he
      have ho : (other ++ pairWords state payload).take tag.length = other := by
        rw [hlen, List.take_left]
      rw [ho, List.take_left] at ht
      exact ht.symm
  simp [readPhase, hn]

private theorem readPhase_bits (tag : Word) (hlen : tag.length = 4) (a b c d : Bool)
    (P : PrimeSpace) (cs : List P.Coordinate) (free : Finset P.Coordinate)
    (rows : List (LiftingQueriesSpec.ProjectedEquation P)) (payload : Word) :
    readPhase tag (a :: b :: c :: d :: pairWords (assemble (projectedFields P cs free rows)) payload) =
      if tag = [a, b, c, d] then some (projectedFields P cs free rows, payload) else none := by
  change readPhase tag ([a, b, c, d] ++ pairWords (assemble (projectedFields P cs free rows)) payload) = _
  by_cases he : tag = [a, b, c, d]
  · subst tag
    simpa only [ite_true] using readPhase_exact [a, b, c, d] P cs free rows payload
  · simpa [he] using readPhase_wrong he (by simpa using hlen)
      (assemble (projectedFields P cs free rows)) payload

theorem boolEquations {insertSelected seedRequest : Word → Option Word}
    (hinsert : InsertSelected insertSelected) (hseed : SeedRequest seedRequest)
    (resumeLinked : Word → Port) :
    BoolEquations resumeLinked (advance insertSelected seedRequest)
      (continueFullness insertSelected seedRequest)
      (continueRecovery insertSelected seedRequest)
      (resumeProjectedBool insertSelected seedRequest resumeLinked) := by
  constructor
  · intro P b
    cases b <;> simp [resumeProjectedBool, boolInitial, boolFullnessYes, boolFullnessNo,
      boolRecovery, tagInitial, readPhase_bits, Option.orElse]
  constructor
  · intro P c cs free rows rest b
    cases b <;> simp [resumeProjectedBool, boolInitial, boolFullnessYes, boolFullnessNo,
      boolRecovery, tagFullness, readPhase_bits, seedPort_cons insertSelected seedRequest hinsert hseed,
      Option.orElse]
  · intro P c cs free rows saved b
    cases b <;> simp [resumeProjectedBool, boolInitial, boolFullnessYes, boolFullnessNo,
      boolRecovery, tagRecovery, readPhase_bits, Option.orElse]


private theorem sb_bind {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → Option β} {g : β → Option γ}
    (hf : polyTime ea (resultWord eb) f) (hg : polyTime eb (resultWord ec) g) :
    polyTime ea (resultWord ec) (fun x => (f x).bind g) :=
  polyTime_comp hf (composeOption_time hg)

private theorem sb_map {α β γ : Type} {ea : α → Word} {eb : β → Word} {ec : γ → Word}
    {f : α → Option β} {g : β → γ}
    (hf : polyTime ea (resultWord eb) f) (hg : polyTime eb ec g) :
    polyTime ea (resultWord ec) (fun x => (f x).map g) :=
  polyTime_comp hf (FrameEncoding.RetainedPair.mapOptionalTime hg)

private theorem sb_finishPort_time : polyTime (resultWord portWord) portWord
    (fun o : Option Port => o.getD (.done [false])) := by
  have hid : polyTime portWord portWord (id : Port → Port) :=
    reencode portWord (fun _ => rfl) (fun _ => rfl) id_time
  simpa using optionElse_time hid (.done [false])

private abbrev wb : Word × Word → Word := productWord id id

private theorem sb_unpair : polyTime id (resultWord wb) unpairWords := by
  rw [resultPair_eq]
  exact TopicsUA.CSP.unpairWords_polyTime

private theorem sb_strip (tag : Word) : polyTime id (resultWord id) (stripWirePrefix tag) :=
  stripWirePrefix_time tag

private theorem takePointRecord_time : polyTime id (resultWord wb) takePointRecord := by
  have hu := sb_bind (sb_strip [true]) unaryRead_time
  have hb : polyTime (productWord unary id) (resultWord (productWord unary wb))
      (fun p : Nat × Word => (unpairWords p.2).map (Prod.mk p.1)) :=
    withLeft_time (first_time unary id) (polyTime_comp (second_time unary id) sb_unpair)
  have hc : polyTime (productWord unary wb) wb
      (fun p : Nat × (Word × Word) => (p.2.1, unary p.1 ++ p.2.2)) :=
    pair_time (polyTime_comp (second_time unary wb) (first_time id id))
      (append_time (encode_value_time (first_time unary wb))
        (polyTime_comp (second_time unary wb) (second_time id id)))
  have ht := sb_bind hu (sb_map hb hc)
  refine reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases hs : stripWirePrefix [true] w with
  | none => simp [takePointRecord, hs, Function.comp_def]
  | some rest =>
    cases hr : readUnary rest with
    | none => simp [takePointRecord, hs, hr, Function.comp_def]
    | some p =>
      rcases p with ⟨n, body⟩
      cases hu : unpairWords body <;> simp [takePointRecord, hs, hr, hu, Function.comp_def]

private theorem fullnessAccepted_time {insertSelected seedRequest : Word → Option Word}
    (hinsert : polyTime id tagOption insertSelected)
    (hadvance : polyTime encodeFields portWord (advance insertSelected seedRequest)) :
    polyTime stateBatchWord (resultWord portWord) (fullnessAccepted insertSelected seedRequest) := by
  let branchWord := productWord encodeFields id
  have hcheck := withLeft_time (first_time encodeFields (id : Word → Word))
    (polyTime_comp (second_time encodeFields (id : Word → Word)) (sb_strip [false]))
  have hcoords : polyTime branchWord (resultWord (productWord encodeFields wb))
      (fun p : Fields × Word => (selectedWithTail insertSelected p.1).map (Prod.mk p.1)) :=
    withLeft_time (first_time encodeFields id)
      (polyTime_comp (first_time encodeFields id) (selectedWithTail_time hinsert))
  have hf := first_time encodeFields wb
  have hs := second_time encodeFields wb
  have hrows : polyTime (productWord encodeFields wb) id
      (fun p : Fields × (Word × Word) => p.1.2.2.2) :=
    polyTime_comp (β := Fields) hf rows_time
  have hnext : polyTime (productWord encodeFields wb) encodeFields
      (fun p : Fields × (Word × Word) => (p.1.1, p.2.1, p.2.2, p.1.2.2.2)) :=
    pair_time (polyTime_comp (β := Fields) hf header_time)
      (pair_time (polyTime_comp hs (first_time id id))
        (pair_time (polyTime_comp hs (second_time id id)) hrows))
  have ht := sb_bind hcheck (sb_map hcoords (polyTime_comp hnext hadvance))
  refine reencode (id : Fields × Word → Fields × Word) (fun _ => rfl) ?_ ht
  rintro ⟨fields, batch⟩
  cases hp : stripWirePrefix [false] batch <;> cases hs : selectedWithTail insertSelected fields <;>
    simp [fullnessAccepted, hp, hs, Function.comp_def]

private theorem fullnessVisit_time {insertSelected : Word → Option Word}
    (hinsert : polyTime id tagOption insertSelected) :
    polyTime stateBatchWord (resultWord portWord) (fullnessVisit insertSelected) := by
  let argWord := productWord encodeFields wb
  let preparedWord := productWord argWord wb
  have hp := withLeft_time (first_time encodeFields (id : Word → Word))
    (polyTime_comp (second_time encodeFields id) takePointRecord_time)
  have harg : polyTime argWord argWord (id : Fields × (Word × Word) → _) :=
    reencode argWord (fun _ => rfl) (fun _ => rfl) id_time
  have hsel := withLeft_time harg
    (polyTime_comp (first_time encodeFields wb) (selectedWithTail_time hinsert))
  have hpp := first_time argWord wb
  have hsel' := second_time argWord wb
  have hfields := polyTime_comp hpp (first_time encodeFields wb)
  have hpoint := polyTime_comp (polyTime_comp hpp (second_time encodeFields wb))
    (first_time id id)
  have hrest := polyTime_comp (polyTime_comp hpp (second_time encodeFields wb))
    (second_time id id)
  have hsave := polyTime_comp (pair_time hfields hrest) (tagPhase_time [true, false, true])
  have hmask := polyTime_comp hsel' (second_time id id)
  have hask : polyTime preparedWord (productWord id separatePair)
      (fun p : (Fields × (Word × Word)) × (Word × Word) =>
        (p.2.2, p.1.2.1, tagFullness p.1.1 p.1.2.2)) :=
    pair_time hmask (pair_time hpoint hsave)
  have ht := sb_bind hp (sb_map hsel (polyTime_comp hask portAskSome_time))
  refine reencode (id : Fields × Word → Fields × Word) (fun _ => rfl) ?_ ht
  rintro ⟨fields, batch⟩
  cases hp : takePointRecord batch <;> cases hs : selectedWithTail insertSelected fields <;>
    simp [fullnessVisit, hp, hs, Function.comp_def]

theorem continueFullness_time {insertSelected seedRequest : Word → Option Word}
    (hinsert : polyTime id tagOption insertSelected)
    (hadvance : polyTime encodeFields portWord (advance insertSelected seedRequest)) :
    polyTime stateBatchWord portWord (continueFullness insertSelected seedRequest) :=
  polyTime_comp (orElse_time (fullnessVisit_time hinsert) (fullnessAccepted_time hinsert hadvance))
    sb_finishPort_time

private theorem readSeedPhase_time (phase : Bool) :
    polyTime id (resultWord stateBatchWord) (readSeedPhase phase) := by
  have hp := withLeft_time (first_time (id : Word → Word) (id : Word → Word))
    (polyTime_comp (second_time id id) (sb_strip [phase]))
  have ht := sb_bind sb_unpair
    (sb_bind hp (polyTime_comp FrameEncoding.RetainedPair.swapTime parsePhasePair_time))
  refine reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases hu : unpairWords w with
  | none => simp [readSeedPhase, hu]
  | some p =>
    rcases p with ⟨result, saved⟩
    cases hp : stripWirePrefix [phase] saved with
    | none => simp [readSeedPhase, hu, hp]
    | some header =>
      cases hs : ProjectionFields.splitState header <;>
        simp [readSeedPhase, hu, hp, hs, parsePhasePair]

private abbrev compressedArgsWord : Fields × (Word × Word) → Word :=
  productWord encodeFields wb

private theorem compressedArgs_time {projectHeader insertSelected : Word → Option Word}
    (hproject : polyTime id tagOption projectHeader)
    (hinsert : polyTime id tagOption insertSelected) :
    polyTime stateBatchWord (resultWord compressedArgsWord)
      (compressedArgs projectHeader insertSelected) := by
  have hid : polyTime stateBatchWord stateBatchWord (id : Fields × Word → Fields × Word) :=
    reencode stateBatchWord (fun _ => rfl) (fun _ => rfl) id_time
  have ha := withLeft_time hid
    (polyTime_comp (first_time encodeFields (id : Word → Word)) (selectedWithTail_time hinsert))
  let input := productWord stateBatchWord wb
  have hh := polyTime_comp (first_time encodeFields (id : Word → Word)) header_time
  have hfield := polyTime_comp (first_time stateBatchWord wb) hh
  have hforHeader : polyTime input wb
      (fun p : (Fields × Word) × (Word × Word) => (p.1.1.1, p.2.2)) :=
    pair_time hfield (polyTime_comp (second_time stateBatchWord wb) (second_time id id))
  have hheader := polyTime_comp (polyTime_comp hforHeader TopicsUA.CSP.pairWords_polyTime) hproject
  have hwith := withLeft_time (first_time stateBatchWord wb) hheader
  have hstate : polyTime (productWord stateBatchWord id) compressedArgsWord
      (fun p : (Fields × Word) × Word => (p.1.1, p.2, p.1.2)) :=
    pair_time (polyTime_comp (first_time stateBatchWord id) (first_time encodeFields id))
      (pair_time (second_time stateBatchWord id)
        (polyTime_comp (first_time stateBatchWord id) (second_time encodeFields id)))
  have ht := sb_bind ha (sb_map hwith hstate)
  refine reencode (id : Fields × Word → Fields × Word) (fun _ => rfl) ?_ ht
  rintro ⟨fields, result⟩
  cases hs : selectedWithTail insertSelected fields with
  | none => simp [compressedArgs, hs, Function.comp_def]
  | some p =>
    rcases p with ⟨pending, mask⟩
    cases hh : projectHeader (pairWords fields.1 mask) <;>
      simp [compressedArgs, hs, hh, Function.comp_def]

private theorem seedFullness_time {projectHeader insertSelected seedRequest : Word → Option Word}
    (hproject : polyTime id tagOption projectHeader)
    (hinsert : polyTime id tagOption insertSelected)
    (hfull : polyTime stateBatchWord portWord (continueFullness insertSelected seedRequest)) :
    polyTime id (resultWord portWord) (seedFullness projectHeader insertSelected seedRequest) := by
  have ha := sb_bind (readSeedPhase_time true) (compressedArgs_time hproject hinsert)
  have hr := second_time encodeFields wb
  have hi : polyTime compressedArgsWord wb
      (fun p : Fields × (Word × Word) => (unary (headerTally p.2.1), p.2.2)) :=
    pair_time (encode_value_time (polyTime_comp (polyTime_comp hr (first_time id id))
      headerTally_time)) (polyTime_comp hr (second_time id id))
  have hbatch := withLeft_time (first_time encodeFields wb) (polyTime_comp hi Entry.seedRecords_time)
  have ht := sb_bind ha (sb_map hbatch hfull)
  refine reencode (id : Word → Word) (fun _ => rfl) ?_ ht
  intro w
  cases hp : readSeedPhase true w with
  | none => simp [seedFullness, hp]
  | some args =>
    cases hc : compressedArgs projectHeader insertSelected args with
    | none => simp [seedFullness, hp, hc]
    | some p =>
      rcases p with ⟨fields, header, result⟩
      cases he : Entry.seedRecords (unary (headerTally header), result) <;>
        simp [seedFullness, hp, hc, he, Function.comp_def]

private theorem seedRecovery_time {projectHeader insertSelected seedRequest : Word → Option Word}
    {startLinked : Word → Port}
    (hproject : polyTime id tagOption projectHeader)
    (hinsert : polyTime id tagOption insertSelected)
    (hlinked : polyTime id portWord startLinked)
    (hcontinue : polyTime (productWord encodeFields portWord) portWord
      (continueRecovery insertSelected seedRequest)) :
    polyTime id (resultWord portWord)
      (seedRecovery projectHeader insertSelected seedRequest startLinked) := by
  have ha := sb_bind (readSeedPhase_time false) (compressedArgs_time hproject hinsert)
  have hr := second_time encodeFields wb
  have hi := polyTime_comp (polyTime_comp hr TopicsUA.CSP.pairWords_polyTime) hlinked
  have hargs := pair_time (first_time encodeFields wb) hi
  have hnext := polyTime_comp hargs hcontinue
  exact sb_map ha hnext

theorem resumeProjectedSeed_time {projectHeader insertSelected seedRequest : Word → Option Word}
    {startLinked : Word → Port}
    (hproject : polyTime id tagOption projectHeader)
    (hinsert : polyTime id tagOption insertSelected)
    (hlinked : polyTime id portWord startLinked)
    (hfull : polyTime stateBatchWord portWord (continueFullness insertSelected seedRequest))
    (hcontinue : polyTime (productWord encodeFields portWord) portWord
      (continueRecovery insertSelected seedRequest)) :
    polyTime id portWord (resumeProjectedSeed projectHeader insertSelected seedRequest startLinked) :=
  polyTime_comp (orElse_time (seedFullness_time hproject hinsert hfull)
    (seedRecovery_time hproject hinsert hlinked hcontinue))
    sb_finishPort_time

theorem resumeProjectedBool_time {insertSelected seedRequest : Word → Option Word}
    {resumeLinked : Word → Port}
    (hlinked : polyTime id portWord resumeLinked)
    (hadvance : polyTime encodeFields portWord (advance insertSelected seedRequest))
    (hfull : polyTime stateBatchWord portWord (continueFullness insertSelected seedRequest))
    (hseed : polyTime encodeFields portWord (fun p => seedPort insertSelected seedRequest p false))
    (hcontinue : polyTime (productWord encodeFields portWord) portWord
      (continueRecovery insertSelected seedRequest)) :
    polyTime id portWord (resumeProjectedBool insertSelected seedRequest resumeLinked) := by
  have hi : polyTime id (resultWord portWord) (boolInitial insertSelected seedRequest) :=
    sb_map (readPhase_time [true, true, false, false])
      (polyTime_comp (first_time encodeFields id) hadvance)
  have hy : polyTime id (resultWord portWord) (boolFullnessYes insertSelected seedRequest) :=
    sb_map (readPhase_time [true, true, false, true]) hfull
  have hn : polyTime id (resultWord portWord) (boolFullnessNo insertSelected seedRequest) :=
    sb_map (readPhase_time [false, true, false, true])
      (polyTime_comp (first_time encodeFields id) hseed)
  have hr (reply : Bool) : polyTime id (resultWord portWord)
      (boolRecovery insertSelected seedRequest resumeLinked reply) := by
    have hcall := polyTime_comp (polyTime_comp (second_time encodeFields (id : Word → Word))
      (prependTime [reply])) hlinked
    have hargs := pair_time (first_time encodeFields id) hcall
    have hnext := polyTime_comp hargs hcontinue
    exact sb_map (readPhase_time [reply, true, true, false]) hnext
  exact polyTime_comp
    (orElse_time hi (orElse_time hy (orElse_time hn (orElse_time (hr true) (hr false)))))
    sb_finishPort_time

end ProjectionReplies

open AffineRecoveryProjectedWordsSpec (ProjectedWords)

theorem projectedWords : ProjectedWords := by
  obtain ⟨projectHeader, insertSelected, seedRequest, _, startProjected,
    hproject, hinsert, hseed, _, hinit⟩ := projectionLayoutWords
  intro startLinked resumeLinkedBool resumeLinkedScalar hstart hbool hscalar
  have hadvance := advance_time insertSelected seedRequest hinsert.1.1 hseed.1.1
  have hfull := continueFullness_time hinsert.1.1 hadvance
  have hcontinue := continueRecovery_time hinsert.1.1 hseed.1.1
  refine ⟨advance insertSelected seedRequest, continueFullness insertSelected seedRequest,
    continueRecovery insertSelected seedRequest, startProjected,
    startProjectedFromWord insertSelected seedRequest,
    resumeProjectedSeed projectHeader insertSelected seedRequest startLinked,
    resumeProjectedBool insertSelected seedRequest resumeLinkedBool,
    resumeProjectedScalar insertSelected seedRequest resumeLinkedScalar, hinit, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact startProjectedFromWord_time insertSelected seedRequest hinsert.1.1 hseed.1.1
  · exact resumeProjectedSeed_time hproject.1.1 hinsert.1.1 hstart hfull hcontinue
  · exact resumeProjectedBool_time hbool hadvance hfull
      (seedPort_time insertSelected seedRequest hinsert.1.1 hseed.1.1 false) hcontinue
  · exact resumeProjectedScalar_time hinsert.1.1 hseed.1.1 hscalar
  · exact ⟨advance_nil insertSelected seedRequest, advance_cons insertSelected seedRequest hinsert hseed⟩
  · exact continuesFullness hinsert
  · exact continueRecovery_equations hinsert
  · exact startProjectedFromWord_encode insertSelected seedRequest
  · exact seedEquations hproject hinsert startLinked
  · exact boolEquations hinsert hseed resumeLinkedBool
  · exact resumeProjectedScalar_equation insertSelected seedRequest resumeLinkedScalar

end TopicsUA.CSP.Runtime.AffineRecoveryWords.ProjectedRecovery
