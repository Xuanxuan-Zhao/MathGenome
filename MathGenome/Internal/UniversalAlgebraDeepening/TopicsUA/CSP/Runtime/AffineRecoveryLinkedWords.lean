import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.OracleDriver
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineRecoveryMoveWords
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryMoveWords
/-! The linked affine recovery controller replays the supplied membership
and scalar replies by occurrence. Every scan is a checked word routine. -/

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

open Affine
open AffineRecoveryWordsSpec (Port AuditSchedule)
open TimeModelSpec (Word unary readUnary readList pairWords unpairWords)
open FieldArithmeticSpec (Request FieldOp encodeList encodeVector)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

theorem readScalarResult_request (p : Nat) (hp : p.Prime)
    (op : FieldOp) (a b : ZMod p) :
    letI : Fact p.Prime := ⟨hp⟩
    readScalarResult p (Request.field p hp op a b).result = some (op.eval a b) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have h : readUnary (unary (op.eval a b).val) = some ((op.eval a b).val, []) := by
    simpa only [List.append_nil] using readUnary_encode (op.eval a b).val []
  simp [Request.result, readScalarResult, h, ZMod.val_lt (op.eval a b)]

theorem followLinkedAudit_append (schedule : AuditSchedule) (left right : List LinkedReply) :
    followLinkedAudit schedule (left ++ right) =
      (followLinkedAudit schedule left).bind (fun stage => followLinkedAudit stage right) := by
  induction left generalizing schedule with
  | nil => simp [followLinkedAudit]
  | cons first rest ih =>
    cases schedule <;> cases first <;> simp only [List.cons_append, followLinkedAudit]
    · rfl
    · rfl
    · rfl
    · rfl
    · exact ih _
    · rfl
    · rfl
    · split
      · exact ih _
      · rfl

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.ReplyStorage

open TimeModelSpec (Word separatePair polyTime)
open FieldArithmeticSpec (encodeList)
open FrameWordScansSpec
open Turing
open Function (update)
open Polynomial (C X)

set_option backward.isDefEq.respectTransparency false

/-- Read the initial membership replies in occurrence order. The first field
record, including its tag, is left for the scalar phase. -/
def splitMemberPrefix : Word → Word × Word
  | false :: b :: rest =>
    let (replies, tail) := splitMemberPrefix rest
    (b :: replies, tail)
  | rest => ([], rest)

theorem splitMemberPrefix_encode (replies : Word) (fields : List Word) :
    splitMemberPrefix
      ((replies.map Recovery.LinkedReply.member).flatMap Recovery.encodeLinkedReply ++
        (fields.map Recovery.LinkedReply.field).flatMap Recovery.encodeLinkedReply) =
      (replies, (fields.map Recovery.LinkedReply.field).flatMap Recovery.encodeLinkedReply) := by
  induction replies with
  | nil => cases fields <;> rfl
  | cons b tail ih =>
    simp only [List.map_cons, List.flatMap_cons, Recovery.encodeLinkedReply, List.cons_append,
      List.nil_append, splitMemberPrefix, ih]

private inductive PrefixStack
  | input | reverse | buffer | output
  deriving DecidableEq, Fintype

private inductive PrefixPhase
  | tag | read | putTag (bit : Bool) | putBit (bit : Bool)
  | restore (bit : Bool) | saveTail | emitTail | separator | emitPrefix | halt
  deriving Fintype

private def prefixCode : PrefixPhase → Instruction PrefixStack PrefixPhase
  | .tag => .pop .input (fun b => b.elim .saveTail (fun b => if b then .restore true else .read))
  | .read => .pop .input (fun b => b.elim (.restore false) .putTag)
  | .putTag b => .push .reverse true (.putBit b)
  | .putBit b => .push .reverse b .tag
  | .restore b => .push .input b .saveTail
  | .saveTail => .transfer .input .buffer (by decide) .emitTail
  | .emitTail => .transfer .buffer .output (by decide) .separator
  | .separator => .push .output false .emitPrefix
  | .emitPrefix => .transfer .reverse .output (by decide) .halt
  | .halt => .stop

private def prefixStock (input reverse buffer output : Word) : PrefixStack → Word
  | .input => input
  | .reverse => reverse
  | .buffer => buffer
  | .output => output

@[local simp] private theorem setPrefixInput (input reverse buffer output w : Word) :
    update (prefixStock input reverse buffer output) .input w =
      prefixStock w reverse buffer output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem setPrefixReverse (input reverse buffer output w : Word) :
    update (prefixStock input reverse buffer output) .reverse w =
      prefixStock input w buffer output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem setPrefixBuffer (input reverse buffer output w : Word) :
    update (prefixStock input reverse buffer output) .buffer w =
      prefixStock input reverse w output := by
  funext k
  cases k <;> rfl

@[local simp] private theorem setPrefixOutput (input reverse buffer output w : Word) :
    update (prefixStock input reverse buffer output) .output w =
      prefixStock input reverse buffer w := by
  funext k
  cases k <;> rfl

private abbrev prefixAt (phase : PrefixPhase) (reg : Option Bool) (input reverse : Word) :
    Config PrefixStack PrefixPhase := ⟨some phase, reg, prefixStock input reverse [] []⟩

private abbrev prefixEnd (out : Word) : Config PrefixStack PrefixPhase :=
  ⟨none, none, prefixStock [] [] [] out⟩

private theorem finishPrefix (input rev : Word) (reg : Option Bool) :
    Runs prefixCode (prefixAt .saveTail reg input rev) (prefixEnd (rev.reverse ++ false :: input))
      (2 * input.length + rev.length + 5) := by
  have move : ExactRuns prefixCode (prefixAt .saveTail reg input rev)
      ⟨some .emitTail, none, prefixStock [] rev input.reverse []⟩ (input.length + 1) := by
    simpa only [prefixStock, setPrefixInput, setPrefixBuffer, List.append_nil] using
      transfer_runs prefixCode .saveTail .emitTail .input .buffer (by decide) rfl
        (prefixStock input rev [] []) reg
  have emit : ExactRuns prefixCode ⟨some .emitTail, none, prefixStock [] rev input.reverse []⟩
      ⟨some .separator, none, prefixStock [] rev [] input⟩ (input.length + 1) := by
    simpa only [prefixStock, setPrefixBuffer, setPrefixOutput, List.length_reverse,
      List.reverse_reverse, List.append_nil] using
      transfer_runs prefixCode .emitTail .separator .buffer .output (by decide) rfl
        (prefixStock [] rev input.reverse []) none
  have sep : ExactRuns prefixCode ⟨some .separator, none, prefixStock [] rev [] input⟩
      ⟨some .emitPrefix, none, prefixStock [] rev [] (false :: input)⟩ 1 := ExactRuns.one
    (by simp [compile, prefixCode, prefixStock])
  have copiedPrefix : ExactRuns prefixCode ⟨some .emitPrefix, none, prefixStock [] rev [] (false :: input)⟩
      ⟨some .halt, none, prefixStock [] [] [] (rev.reverse ++ false :: input)⟩ (rev.length + 1) := by
    simpa only [prefixStock, setPrefixReverse, setPrefixOutput] using
      transfer_runs prefixCode .emitPrefix .halt .reverse .output (by decide) rfl
        (prefixStock [] rev [] (false :: input)) none
  have halt : ExactRuns prefixCode ⟨some .halt, none, prefixStock [] [] [] (rev.reverse ++ false :: input)⟩
      (prefixEnd (rev.reverse ++ false :: input)) 1 := ExactRuns.one rfl
  exact ((((move.append emit).append sep).append copiedPrefix).append halt).bounded (by omega)

private theorem scanPrefix (input rev : Word) (reg : Option Bool) :
    Runs prefixCode (prefixAt .tag reg input rev)
      (prefixEnd (rev.reverse ++ separatePair (splitMemberPrefix input)))
      (4 * input.length + rev.length + 8) := by
  match input with
  | [] =>
    have first : Runs prefixCode (prefixAt .tag reg [] rev) (prefixAt .saveTail none [] rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    simpa [splitMemberPrefix, separatePair] using
      (first.append (finishPrefix [] rev none)).mono (by simp; omega)
  | true :: tail =>
    have first : Runs prefixCode (prefixAt .tag reg (true :: tail) rev)
        (prefixAt (.restore true) (some true) tail rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    have restore : Runs prefixCode (prefixAt (.restore true) (some true) tail rev)
        (prefixAt .saveTail (some true) (true :: tail) rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    simpa [splitMemberPrefix, separatePair] using
      ((first.append restore).append (finishPrefix (true :: tail) rev (some true))).mono (by simp; omega)
  | [false] =>
    have first : Runs prefixCode (prefixAt .tag reg [false] rev) (prefixAt .read (some false) [] rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    have missing : Runs prefixCode (prefixAt .read (some false) [] rev)
        (prefixAt (.restore false) none [] rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    have restore : Runs prefixCode (prefixAt (.restore false) none [] rev)
        (prefixAt .saveTail none [false] rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    simpa [splitMemberPrefix, separatePair] using
      (((first.append missing).append restore).append (finishPrefix [false] rev none)).mono (by simp; omega)
  | false :: b :: tail =>
    have first : Runs prefixCode (prefixAt .tag reg (false :: b :: tail) rev)
        (prefixAt .read (some false) (b :: tail) rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    have read : Runs prefixCode (prefixAt .read (some false) (b :: tail) rev)
        (prefixAt (.putTag b) (some b) tail rev) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    have putTag : Runs prefixCode (prefixAt (.putTag b) (some b) tail rev)
        (prefixAt (.putBit b) (some b) tail (true :: rev)) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    have putBit : Runs prefixCode (prefixAt (.putBit b) (some b) tail (true :: rev))
        (prefixAt .tag (some b) tail (b :: true :: rev)) 1 :=
      Runs.one (by simp [compile, prefixCode, prefixStock])
    have run := (((first.append read).append putTag).append putBit).append
      (scanPrefix tail (b :: true :: rev) (some b))
    have out : (b :: true :: rev).reverse ++ separatePair (splitMemberPrefix tail) =
        rev.reverse ++ separatePair (splitMemberPrefix (false :: b :: tail)) := by
      cases h : splitMemberPrefix tail with
      | mk replies rest => simp [splitMemberPrefix, separatePair, h, List.append_assoc]
    rw [out] at run
    exact run.mono (by simp; omega)

theorem splitMemberPrefix_time : polyTime id separatePair splitMemberPrefix := by
  let tm := machine prefixCode .input .output .tag
  apply FrameWordScans.programMachineTime tm (fun _ => Bool.fintype)
    (Equiv.refl Bool) (Equiv.refl Bool) (C 4 * X + C 8)
  intro input
  change Runs prefixCode (initList tm (input.map id))
    (haltList tm ((separatePair (splitMemberPrefix input)).map id))
    ((C 4 * X + C 8 : Polynomial Nat).eval input.length)
  simp only [List.map_id_fun, id_eq, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]
  have hi : initList tm input = prefixAt .tag none input [] := by
    unfold initList
    congr 1
    funext k
    change PrefixStack at k
    cases k <;> rfl
  have ho (out : Word) : haltList tm out = prefixEnd out := by
    unfold haltList
    congr 1
    funext k
    change PrefixStack at k
    cases k <;> rfl
  rw [hi, ho]
  simpa using scanPrefix input [] none

end TopicsUA.CSP.Runtime.AffineRecoveryWords.ReplyStorage

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.ReplyStorage

open TimeModelSpec (Word unary readUnary splitPrefix pairWords unpairWords separatePair optionalPair polyTime)
open FieldArithmeticSpec (encodeList)
open AffineRecoveryWordsSpec (tagOption)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private ProjectionFields.productWord ProjectionFields.resultWord
  ProjectionFields.resultPair_eq ProjectionFields.first_time ProjectionFields.second_time
  ProjectionFields.pair_time ProjectionFields.append_time ProjectionFields.composeOption_time
  ProjectionFields.withLeft_time ProjectionFields.unaryRead_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

set_option backward.isDefEq.respectTransparency false

private def readTaggedPair (tag : Bool) (w : Word) : Option (Word × Word) :=
  (stripWirePrefix [tag] w).bind unpairWords

private theorem readTaggedPair_time (tag : Bool) :
    polyTime id optionalPair (readTaggedPair tag) := by
  rw [← ProjectionFields.resultPair_eq]
  exact polyTime_comp (stripWirePrefix_time [tag])
    (ProjectionFields.composeOption_time
      (by rw [ProjectionFields.resultPair_eq]; exact TopicsUA.CSP.unpairWords_polyTime))

private theorem readTaggedPair_encode (tag : Bool) (x tail : Word) :
    readTaggedPair tag (tag :: pairWords x tail) = some (x, tail) := by
  have ht := (stripWirePrefix_exact [tag] (tag :: pairWords x tail) (pairWords x tail)).mpr rfl
  simp [readTaggedPair, ht, TopicsUA.CSP.unpairWords_pair]

/-- Read the actual field word in the next saved scalar record and retain its suffix. -/
def readFieldReply : Word → Option (Word × Word) := readTaggedPair true

theorem readFieldReply_time : polyTime id optionalPair readFieldReply :=
  readTaggedPair_time true

theorem readFieldReply_encode (reply rest : Word) :
    readFieldReply (Recovery.encodeLinkedReply (.field reply) ++ rest) = some (reply, rest) := by
  change readTaggedPair true (true :: (pairWords reply [] ++ rest)) = _
  have h : pairWords reply [] ++ rest = pairWords reply rest := by
    simp [TimeModelSpec.pairWords]
  rw [h, readTaggedPair_encode]

private def fieldArgument (p : Word × Word) : Option (Word × (Word × Word)) :=
  (readTaggedPair false p.2).map (Prod.mk p.1)

private theorem fieldArgument_time :
    polyTime separatePair (ProjectionFields.resultWord
      (ProjectionFields.productWord id separatePair)) fieldArgument := by
  apply ProjectionFields.withLeft_time (ProjectionFields.first_time id id)
  have hread : polyTime id (ProjectionFields.resultWord separatePair) (readTaggedPair false) := by
    exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun o => by
      simp only [id_eq]
      cases readTaggedPair false o <;> rfl) (readTaggedPair_time false)
  exact polyTime_comp RetainedPair.secondTime hread

private def addFieldRecord (p : Word × (Word × Word)) : Word × Word :=
  (p.2.1, true :: (p.2.2 ++ Recovery.encodeLinkedReply (.field p.1)))

private theorem addFieldRecord_time :
    polyTime (ProjectionFields.productWord id separatePair) separatePair addFieldRecord := by
  have hin := ProjectionFields.second_time id separatePair
  have hentry := polyTime_comp hin (ProjectionFields.first_time id id)
  have hhistory := polyTime_comp hin RetainedPair.secondTime
  have hfield := polyTime_comp (ProjectionFields.first_time id separatePair)
    (polyTime_comp RetainedPair.frameReportTime (TableReplyParts.prependTime [true]))
  have hnew := polyTime_comp (ProjectionFields.append_time hhistory hfield)
    (TableReplyParts.prependTime [true])
  exact RetainedPair.fanout (eb := id) (ec := id) hentry hnew

/-- The scalar result stays unchanged in the occurrence-indexed history. -/
def appendFieldPair (input : Word) : Option (Word × Word) :=
  ((unpairWords input).bind fieldArgument).map addFieldRecord

theorem appendFieldPair_time : polyTime id optionalPair appendFieldPair := by
  have hunpair : polyTime id (ProjectionFields.resultWord separatePair) unpairWords :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun w => by
      simp only [id_eq]
      cases unpairWords w <;> rfl) TopicsUA.CSP.unpairWords_polyTime
  have harg := polyTime_comp hunpair (ProjectionFields.composeOption_time fieldArgument_time)
  have hout := RetainedPair.mapOptionalTime addFieldRecord_time
  have h := polyTime_comp harg hout
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun i => by
    simp only [appendFieldPair, Function.comp_apply, id_eq]
    cases (unpairWords i).bind fieldArgument <;> rfl) h

theorem appendFieldPair_encode (reply entry : Word) (history : List Recovery.LinkedReply) :
    appendFieldPair (pairWords reply (Recovery.linkedAuditSaved entry history)) =
      some (entry, encodeList Recovery.encodeLinkedReply (history ++ [.field reply])) := by
  simp only [appendFieldPair, Recovery.linkedAuditSaved, TopicsUA.CSP.unpairWords_pair,
    Option.bind_some, fieldArgument, readTaggedPair_encode, Option.map_some, addFieldRecord]
  simp [encodeList, unary, List.replicate_succ, List.append_assoc, List.cons_append]

/-- Drop the leading history count before scanning the mixed reply records. -/
def readHistoryParts (input : Word) : Option (Word × Word) :=
  (readUnary input).map (splitMemberPrefix ∘ Prod.snd)

theorem readHistoryParts_time : polyTime id optionalPair readHistoryParts := by
  have h := polyTime_comp ProjectionFields.unaryRead_time
    (RetainedPair.mapOptionalTime
      (polyTime_comp (ProjectionFields.second_time unary id) splitMemberPrefix_time))
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun input => by
    simp only [readHistoryParts, Function.comp_apply, id_eq]
    cases readUnary input <;> rfl) h

theorem readHistoryParts_encode (replies : Word) (fields : List Word) :
    readHistoryParts (encodeList Recovery.encodeLinkedReply
      (replies.map Recovery.LinkedReply.member ++ fields.map Recovery.LinkedReply.field)) =
    some (replies, (fields.map Recovery.LinkedReply.field).flatMap Recovery.encodeLinkedReply) := by
  simp [readHistoryParts, encodeList, readUnary_encode, splitMemberPrefix_encode]

/-- Split a raw reply prefix at a count supplied in unary. -/
def splitAt (p : Nat × Word) : Option (Word × Word) := splitPrefix p.1 p.2

theorem splitAt_time :
    polyTime (fun p : Nat × Word => separatePair (unary p.1, p.2)) optionalPair splitAt := by
  have hx : polyTime (ProjectionFields.productWord unary id) id
      (fun p : Nat × Word => unary p.1) :=
    RetainedPair.reencode (id : Nat × Word → Nat × Word)
      (fun _ => rfl) (fun _ => rfl) (ProjectionFields.first_time unary id)
  have h := polyTime_comp (ProjectionFields.append_time hx (ProjectionFields.second_time unary id))
    TopicsUA.CSP.unpairWords_polyTime
  exact RetainedPair.reencode (id : Nat × Word → Nat × Word) (fun _ => rfl) (fun i => by
    simp [splitAt, TimeModelSpec.unpairWords, readUnary_encode]) h

theorem splitAt_append (front back : Word) :
    splitAt (front.length, front ++ back) = some (front, back) :=
  splitPrefix_exact.mpr ⟨rfl, rfl⟩

end TopicsUA.CSP.Runtime.AffineRecoveryWords.ReplyStorage

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

open Affine AffineRecoveryWordsSpec
open MembershipQuerySpec (Program collect moves)
open FieldArithmeticSpec (encodeVector)
open TimeModelSpec (Word)

/-- Keep the entries with the specified reply, paired by chronological
occurrence even when an identical point appears more than once. -/
def keptReplies {α : Type} (want : Bool) (replies : Word) (entries : List α) : List α :=
  ((replies.zip entries).filter (fun p => p.1 == want)).map Prod.snd

theorem follow_collect_of_append {P : PrimeSpace} {α β : Type}
    (point : α → P.Point) (want : Bool) (selected : Option Word)
    (finish : β → AuditSchedule) (replies : Word) (entries rest : List α)
    (next : List α → Program P β) (size : replies.length = entries.length) :
    followLinkedAudit
        (auditRecoveryProgram selected finish (collect point want (entries ++ rest) next))
        (replies.map LinkedReply.member) =
      some (auditRecoveryProgram selected finish
        (collect point want rest (fun tail => next (keptReplies want replies entries ++ tail)))) := by
  induction replies generalizing entries next with
  | nil => cases entries <;> simp_all [followLinkedAudit, keptReplies]
  | cons b bs ih =>
    cases entries with
    | nil => simp at size
    | cons x xs =>
      simp only [List.length_cons, Nat.succ.injEq] at size
      simp only [List.cons_append, collect, List.map_cons, auditRecoveryProgram, followLinkedAudit]
      rw [ih xs _ size]
      by_cases h : (b == want) = true
      · simp [keptReplies, h, List.cons_append]
      · have hf : (b == want) = false := Bool.eq_false_of_not_eq_true h
        simp [keptReplies, hf]

theorem follow_collect_of_length_eq {P : PrimeSpace} {α β : Type}
    (point : α → P.Point) (want : Bool) (selected : Option Word)
    (finish : β → AuditSchedule) (replies : Word) (entries : List α)
    (next : List α → Program P β) (size : replies.length = entries.length) :
    followLinkedAudit
        (auditRecoveryProgram selected finish (collect point want entries next))
        (replies.map LinkedReply.member) =
      some (auditRecoveryProgram selected finish (next (keptReplies want replies entries))) := by
  simpa only [List.append_nil, collect] using
    follow_collect_of_append point want selected finish replies entries [] next size

theorem keptReplies_find {α : Type} (want : Bool) (replies : Word) (entries : List α)
    (test : α → Bool) :
    (keptReplies want replies entries).find? test =
      ((replies.zip entries).find? (fun p => (p.1 == want) && test p.2)).map Prod.snd := by
  unfold keptReplies
  generalize replies.zip entries = together
  induction together with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : (p.1 == want) = true
    · cases ht : test p.2 <;> simp [h, ih, ht]
    · have hf : (p.1 == want) = false := Bool.eq_false_of_not_eq_true h
      simp [hf, ih]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

open Affine
open MembershipQuerySpec (Program collect moves)
open AffineRecoveryWordsSpec (AuditSchedule auditRecoveryProgram auditRecoveryFrom auditReadEquation auditVector encodeRecovery linkedAudit)
open TimeModelSpec (Word)
open FieldArithmeticSpec (encodeVector)

/-- A reached collective state is either its next membership occurrence
or the continuation after one Boolean reply per listed entry. -/
theorem follow_collect_inv {P : PrimeSpace} {α β : Type}
    (point : α → P.Point) (want : Bool) (selected : Option Word) (finish : β → AuditSchedule)
    (entries : List α) (next : List α → Program P β) (history : List LinkedReply)
    (stage : AuditSchedule)
    (reached : followLinkedAudit (auditRecoveryProgram selected finish (collect point want entries next))
        history = some stage) :
    (∃ (replies : Word) (x : α) (cont : Bool → AuditSchedule),
      history = replies.map LinkedReply.member ∧
      entries[replies.length]? = some x ∧ stage = .ask selected (encodeVector (point x)) cont) ∨
    (∃ (replies : Word) (rest : List LinkedReply),
      replies.length = entries.length ∧ history = replies.map LinkedReply.member ++ rest ∧
      followLinkedAudit
        (auditRecoveryProgram selected finish (next (keptReplies want replies entries))) rest =
      some stage) := by
  induction entries generalizing history next with
  | nil => exact Or.inr ⟨[], history, rfl, rfl, reached⟩
  | cons x xs ih =>
    cases history with
    | nil =>
      simp only [collect, auditRecoveryProgram, followLinkedAudit, Option.some.injEq] at reached
      exact Or.inl ⟨[], x, _, rfl, rfl, reached.symm⟩
    | cons reply history =>
      cases reply with
      | field => simp [collect, auditRecoveryProgram, followLinkedAudit] at reached
      | member b =>
        simp only [collect, auditRecoveryProgram, followLinkedAudit] at reached
        rcases ih _ _ reached with
          ⟨bits, y, cont, hist, hpoint, hstage⟩ |
          ⟨bits, rest, length, hist, hstage⟩
        · exact Or.inl ⟨b :: bits, y, cont, by simp [hist], by simpa using hpoint, hstage⟩
        · refine Or.inr ⟨b :: bits, rest, by simp [length], by simp [hist], ?_⟩
          by_cases hb : (b == want) = true
          · simpa [keptReplies, hb] using hstage
          · have hf : (b == want) = false := Bool.eq_false_of_not_eq_true hb
            simpa [keptReplies, hf] using hstage

/-- The final phase contains only scalar requests and completed results. -/
inductive FieldStage : AuditSchedule → Prop where
  | done (word : Word) : FieldStage (.done word)
  | scalar {p : Nat} {hp : p.Prime} {op : FieldArithmeticSpec.FieldOp} {a b : ZMod p}
      {next : ZMod p → AuditSchedule} (continuations : ∀ v, FieldStage (next v)) :
      FieldStage (.scalar p hp op a b next)

private theorem auditVector_fieldStage {K : Type} (n : Nat)
    (get : Fin n → (K → AuditSchedule) → AuditSchedule)
    (finish : (Fin n → K) → AuditSchedule)
    (hget : ∀ i next, (∀ value, FieldStage (next value)) → FieldStage (get i next))
    (hfinish : ∀ values, FieldStage (finish values)) :
    FieldStage (auditVector n get finish) := by
  induction n with
  | zero => exact hfinish _
  | succ n ih =>
    apply hget
    intro value
    apply ih
    · intro i
      exact hget i.succ
    · intro values
      exact hfinish (Fin.cons value values)

theorem auditReadEquation_fieldStage {P : PrimeSpace} (anchor : P.Point)
    (hits : List (P.Coordinate × P.Point)) :
    FieldStage (auditReadEquation anchor hits (fun e => .done (encodeRecovery e))) := by
  cases hits with
  | nil => exact .done _
  | cons hit hits =>
    simp only [auditReadEquation]
    apply auditVector_fieldStage
    · intro i next k
      split
      · exact k _
      · exact .scalar (fun _ => .scalar k)
    · intro values
      exact .done _

theorem follow_field_inv {initial stage : AuditSchedule} (fields : FieldStage initial)
    (history : List LinkedReply) (reached : followLinkedAudit initial history = some stage) :
    (∃ words : List Word, history = words.map LinkedReply.field) ∧ FieldStage stage := by
  induction history generalizing initial with
  | nil =>
    simp only [followLinkedAudit, Option.some.injEq] at reached
    subst stage
    exact ⟨⟨[], rfl⟩, fields⟩
  | cons reply history ih =>
    cases fields with
    | done output => cases reply <;> simp [followLinkedAudit] at reached
    | scalar tail =>
      cases reply with
      | member => simp [followLinkedAudit] at reached
      | field word =>
        simp only [followLinkedAudit] at reached
        split at reached
        · obtain ⟨⟨words, eq⟩, step⟩ := ih (tail _) reached
          exact ⟨⟨word :: words, by simp [eq]⟩, step⟩
        · contradiction

theorem follow_equation_inv {P : PrimeSpace} (anchor : P.Point)
    (hits : List (P.Coordinate × P.Point)) (history : List LinkedReply) (stage : AuditSchedule)
    (reached : followLinkedAudit (auditReadEquation anchor hits (fun e => .done (encodeRecovery e)))
      history = some stage) :
    (∃ words : List Word, history = words.map LinkedReply.field) ∧ FieldStage stage :=
  follow_field_inv (auditReadEquation_fieldStage anchor hits) history reached

/-- The shape and exact reference continuation of each reached linked phase. -/
inductive LinkedPhase {P : PrimeSpace} (points : List P.Point) :
    List LinkedReply → AuditSchedule → Prop where
  | seeds (replies : Word) (point : P.Point) (cont : Bool → AuditSchedule)
      (located : points[replies.length]? = some point) :
      LinkedPhase points (replies.map LinkedReply.member) (.ask none (encodeVector point) cont)
  | noAnchor (replies : Word) (complete : replies.length = points.length)
      (noneFailed : (keptReplies false replies points).head? = none) :
      LinkedPhase points (replies.map LinkedReply.member) (.done [false])
  | moves (seedReplies moveReplies : Word) (anchor : P.Point)
      (move : P.Coordinate × P.Point) (cont : Bool → AuditSchedule)
      (complete : seedReplies.length = points.length)
      (firstFailed : (keptReplies false seedReplies points).head? = some anchor)
      (located : (MembershipQuerySpec.moves anchor)[moveReplies.length]? = some move) :
      LinkedPhase points (seedReplies.map LinkedReply.member ++ moveReplies.map LinkedReply.member)
        (.ask none (encodeVector move.2) cont)
  | equation (seedReplies moveReplies : Word) (fields : List Word) (anchor : P.Point)
      {stage : AuditSchedule} (seedComplete : seedReplies.length = points.length)
      (firstFailed : (keptReplies false seedReplies points).head? = some anchor)
      (movesComplete : moveReplies.length = (MembershipQuerySpec.moves anchor).length)
      (reached : followLinkedAudit
        (auditReadEquation anchor (keptReplies true moveReplies (MembershipQuerySpec.moves anchor))
          (fun e => .done (encodeRecovery e))) (fields.map LinkedReply.field) = some stage)
      (fieldStage : FieldStage stage) :
      LinkedPhase points
        (seedReplies.map LinkedReply.member ++ moveReplies.map LinkedReply.member ++
          fields.map LinkedReply.field) stage

theorem linkedAudit_cases {P : PrimeSpace} (points : List P.Point)
    (history : List LinkedReply) (stage : AuditSchedule)
    (reached : followLinkedAudit (linkedAudit P points) history = some stage) :
    LinkedPhase points history stage := by
  let finish : MembershipQuerySpec.Result P → AuditSchedule := fun e => .done (encodeRecovery e)
  let decode (missing : List P.Point) :=
    match missing with
    | [] => finish none
    | anchor :: _ =>
      auditRecoveryProgram none (fun hits => auditReadEquation anchor hits finish)
        (collect Prod.snd true (moves anchor) Program.done)
  have h : followLinkedAudit
      (auditRecoveryProgram none decode (collect id false points Program.done)) history = some stage :=
    reached
  rcases follow_collect_inv id false none decode points Program.done history stage h with
    ⟨replies, point, cont, rfl, located, rfl⟩ |
    ⟨seedReplies, rest, seedComplete, rfl, tail⟩
  · exact .seeds replies point cont located
  · simp only [auditRecoveryProgram] at tail
    cases missing : keptReplies false seedReplies points with
    | nil =>
      have heq : followLinkedAudit (.done [false]) rest = some stage := by
        simpa only [decode, missing, finish, encodeRecovery] using tail
      cases rest with
      | nil =>
        simp only [followLinkedAudit, Option.some.injEq] at heq
        subst stage
        simpa using (LinkedPhase.noAnchor seedReplies seedComplete (by simp [missing]))
      | cons reply rest => cases reply <;> simp [followLinkedAudit] at heq
    | cons anchor other =>
      let decodeMoves hits := auditReadEquation anchor hits finish
      have hmove : followLinkedAudit
          (auditRecoveryProgram none decodeMoves (collect Prod.snd true (moves anchor) Program.done))
          rest = some stage := by
        simpa only [decode, missing] using tail
      have failed : (keptReplies false seedReplies points).head? = some anchor := by simp [missing]
      rcases follow_collect_inv Prod.snd true none decodeMoves _ Program.done rest stage hmove with
        ⟨replies, move, cont, rfl, located, rfl⟩ |
        ⟨moveReplies, fields, movesComplete, rfl, endStage⟩
      · exact .moves seedReplies replies anchor move cont seedComplete failed located
      · simp only [auditRecoveryProgram, decodeMoves, finish] at endStage
        obtain ⟨⟨words, rfl⟩, hfield⟩ := follow_equation_inv anchor _ fields stage endStage
        rw [← List.append_assoc]
        exact .equation seedReplies moveReplies words anchor seedComplete failed movesComplete endStage hfield

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Entry

open AffineRecoveryWordsSpec (tagOption)
open TimeModelSpec (Word unary pairWords unpairWords separatePair optionalPair polyTime)
open FieldArithmeticSpec (encodeList)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open private productWord resultWord resultPair_eq first_time second_time pair_time
  append_time encode_value_time composeOption_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.constantTime TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def readMember (b : Bool) (input : Word) : Option (Word × Word) :=
  (stripWirePrefix [b, false] input).bind unpairWords

private theorem readMember_time (b : Bool) : polyTime id optionalPair (readMember b) := by
  have unpair : polyTime id (resultWord (productWord id id)) unpairWords := by
    rw [resultPair_eq]
    exact TopicsUA.CSP.unpairWords_polyTime
  rw [← resultPair_eq]
  exact polyTime_comp (stripWirePrefix_time [b, false]) (composeOption_time unpair)

private def recordMember (b : Bool) (p : Word × Word) : Word × Word :=
  (p.1, true :: (p.2 ++ [false, b]))

private theorem recordMember_time (b : Bool) : polyTime separatePair separatePair (recordMember b) := by
  have suffix : polyTime separatePair id (fun _ : Word × Word => [false, b]) :=
    reencode separatePair (fun _ => rfl) (fun _ => rfl)
      (TableReplyParts.constantTime [false, b])
  have new := polyTime_comp (append_time (second_time (id : Word → Word) id) suffix)
    (TableReplyParts.prependTime [true])
  exact pair_time (first_time id id) new

private def memberBranch (b : Bool) (input : Word) : Option (Word × Word) :=
  (readMember b input).map (recordMember b)

private theorem memberBranch_time (b : Bool) : polyTime id optionalPair (memberBranch b) := by
  have mapped : polyTime optionalPair optionalPair (Option.map (recordMember b)) :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun p => by cases p <;> rfl) (fun p => by cases p <;> rfl)
      (RetainedPair.mapOptionalTime (recordMember_time b))
  exact polyTime_comp (readMember_time b) mapped

private theorem readMember_disallowed (b : Bool) (input : Word)
    (h : stripWirePrefix [b, false] input = none) : memberBranch b input = none := by
  simp [memberBranch, readMember, h]

private theorem readMember_unique (input : Word) (low : Word × Word)
    (found : memberBranch false input = some low) :
    memberBranch true input = none := by
  unfold memberBranch readMember at found
  cases e : stripWirePrefix [false, false] input with
  | none => simp [e] at found
  | some suffix =>
    apply readMember_disallowed
    cases t : stripWirePrefix [true, false] input with
    | none => rfl
    | some tail =>
      have a := (stripWirePrefix_exact _ _ _).mp e
      have b := (stripWirePrefix_exact _ _ _).mp t
      rw [a] at b
      simp at b

/-- Consume the Boolean and false continuation tag, keeping the entry and
appending a tagged membership record to the counted history. -/
def appendMemberPair (input : Word) : Option (Word × Word) :=
  (memberBranch false input).orElse fun _ => memberBranch true input

theorem appendMemberPair_time : polyTime id optionalPair appendMemberPair := by
  have h := append_time (encode_value_time (memberBranch_time false))
    (encode_value_time (memberBranch_time true))
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  cases e : memberBranch false w with
  | none => simp [appendMemberPair, e, TimeModelSpec.optionalPair]
  | some low =>
    have other := readMember_unique w low e
    simp [appendMemberPair, e, other, TimeModelSpec.optionalPair]

theorem appendMemberPair_encode (b : Bool) (entry : Word) (history : List Recovery.LinkedReply) :
    appendMemberPair (b :: Recovery.linkedAuditSaved entry history) =
      some (entry, encodeList Recovery.encodeLinkedReply (history ++ [.member b])) := by
  let w := b :: Recovery.linkedAuditSaved entry history
  let bits := encodeList Recovery.encodeLinkedReply history
  have own : stripWirePrefix [b, false] w = some (pairWords entry bits) :=
    (stripWirePrefix_exact _ _ _).mpr rfl
  have other : stripWirePrefix [!b, false] w = none := by
    cases h : stripWirePrefix [!b,false] w with
    | none => rfl
    | some tail =>
      have impossible := (stripWirePrefix_exact _ _ _).mp h
      have he := congrArg (fun x : Word => x.head?) impossible
      simp [w] at he
  have step : memberBranch b w = some (entry, true :: (bits ++ [false,b])) := by
    simp [memberBranch, readMember, own, TopicsUA.CSP.unpairWords_pair, recordMember]
  have remainder : memberBranch (!b) w = none := readMember_disallowed _ _ other
  have encoded : true :: (bits ++ [false,b]) =
      encodeList Recovery.encodeLinkedReply (history ++ [.member b]) := by
    simp [bits, encodeList, unary, List.replicate_succ, List.append_assoc, Recovery.encodeLinkedReply]
  change appendMemberPair w = _
  cases b
  · simpa [appendMemberPair, step] using congrArg (some ∘ Prod.mk entry) encoded
  · simp only [Bool.not_true] at remainder
    simpa [appendMemberPair, step, remainder] using congrArg (some ∘ Prod.mk entry) encoded

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Entry

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords

namespace Recovery

section FirstReply

open Turing
open TimeModelSpec (Word unary)
open OracleDriver (WordRoutine)

/-- Search the seen replies in chronological order. The second component is
the ordinal of the first matching reply, or the number of replies if absent. -/
def firstReply (want : Bool) : List Bool → Bool × Nat
  | [] => (false, 0)
  | b :: bs =>
    if b = want then (true, 0)
    else let (found, i) := firstReply want bs; (found, i + 1)

def firstReplyWord (result : Bool × Nat) : Word :=
  result.1 :: unary result.2

theorem firstReply_pick {α : Type} (want : Bool) (replies : Word) (entries : List α)
    (h : replies.length = entries.length) :
    (if (firstReply want replies).1 then entries[(firstReply want replies).2]? else none) =
      ((replies.zip entries).find? fun pair => pair.1 == want).map Prod.snd := by
  induction replies generalizing entries with
  | nil => simp [firstReply]
  | cons b bs ih =>
    cases entries with
    | nil => simp at h
    | cons a as =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      by_cases e : b = want
      · simp [firstReply, e]
      · simpa [firstReply, e] using ih as h

namespace FirstReplyMachine

private inductive Phase where
  | start | scan | discard
  deriving DecidableEq

private instance : Fintype Phase :=
  ⟨{.start, .scan, .discard}, by intro phase; cases phase <;> simp⟩

private abbrev Stmt := TM2.Stmt (fun _ : Bool => Bool) Phase (Option Bool)
private abbrev Cfg := TM2.Cfg (fun _ : Bool => Bool) Phase (Option Bool)

private def pop (hit endOfInput : Stmt) : Stmt :=
  .pop false (fun _ reply => reply) (.branch Option.isSome hit endOfInput)

private abbrev emit (b : Bool) : Stmt → Stmt :=
  .push true (fun _ => b)

private abbrev jump (p : Phase) : Stmt := .goto (fun _ => p)
private abbrev stop : Stmt := .load (fun _ => none) .halt

private def control (want : Bool) : Phase → Stmt
  | .start => emit false (jump .scan)
  | .scan => pop (.branch (fun b => b == some want)
      (emit true (jump .discard)) (emit true (jump .scan))) (emit false stop)
  | .discard => pop (jump .discard) stop

private abbrev machine (want : Bool) : FinTM2 where
  K := Bool
  k₀ := false
  k₁ := true
  Γ _ := Bool
  Λ := Phase
  main := .start
  σ := Option Bool
  initialState := none
  m := control want

private def stackContents (input output : Word) : Bool → Word
  | false => input
  | true => output

private def cfg (p : Option Phase) (r : Option Bool) (input output : Word) : Cfg :=
  ⟨p, r, stackContents input output⟩

private abbrev run (p : Phase) := cfg (some p)
private abbrev halt (out : Word) := cfg none none [] out

@[simp] private theorem update_input (input output xs : Word) :
    Function.update (stackContents input output) false xs = stackContents xs output := by
  funext j
  cases j <;> rfl

@[simp] private theorem update_output (input output xs : Word) :
    Function.update (stackContents input output) true xs = stackContents input xs := by
  funext j
  cases j <;> rfl

private abbrev step (want : Bool) := TM2.step (control want)

private abbrev Runs (want : Bool) (a b : Cfg) (n : Nat) :=
  StateTransition.EvalsToInTime (step want) a (some b) n

private def one {want : Bool} {a b : Cfg} (h : step want a = some b) : Runs want a b 1 :=
  ⟨⟨1, h⟩, le_rfl⟩

private def prepend {want : Bool} {a b c : Cfg} {n limit : Nat} (hab : step want a = some b)
    (hbc : Runs want b c n) (hlimit : n + 1 ≤ limit) : Runs want a c limit :=
  let out := StateTransition.EvalsToInTime.trans (step want) _ _ _ _ _ (one hab) hbc
  ⟨out.toEvalsTo, out.steps_le_m.trans hlimit⟩

local macro "reply_step" : tactic =>
  `(tactic| simp [step, cfg, control, pop, stackContents, firstReply, unary, *])

private def clearRun (want : Bool) (input output : Word) (r : Option Bool) :
    Runs want (run .discard r input output) (halt output) (input.length + 1) := by
  induction input generalizing r with
  | nil =>
    apply one
    reply_step
  | cons b bs ih =>
    refine prepend (b := run .discard (some b) bs output) ?_ (ih _) (by simp)
    reply_step

private def scanRun (want : Bool) (input : Word) (r : Option Bool) (k : Nat) :
    Runs want (run .scan r input (unary k))
      (halt ((firstReply want input).1 :: unary ((firstReply want input).2 + k)))
      (input.length + 1) := by
  induction input generalizing r k with
  | nil =>
    apply one
    reply_step
  | cons b bs ih =>
    by_cases e : b = want
    · subst b
      refine prepend (b := run .discard (some want) bs (true :: unary k))
        ?_ (by simpa [firstReply] using clearRun want bs (true :: unary k) (some want))
        (by simp)
      reply_step
    · have hshift : unary (k + 1) = true :: unary k := by
        simp [unary, List.replicate_succ]
      refine prepend (n := bs.length + 1) (b := run .scan (some b) bs (true :: unary k))
        ?_ ?_ (by simp)
      · reply_step
      · simpa only [firstReply, ite_eq_right e, Nat.add_right_comm _ 1 k, ← Nat.add_assoc, hshift]
          using ih (some b) (k + 1)

private theorem init_eq (want : Bool) (input : Word) :
    initList (machine want) input = run .start none input [] := by
  unfold initList run cfg
  congr 1
  funext stack
  cases stack <;> rfl

private theorem halt_eq (want : Bool) (output : Word) :
    haltList (machine want) output = halt output := by
  unfold haltList halt cfg
  congr 1
  funext stack
  cases stack <;> rfl

/-- Sequential first-reply lookup, with a unary ordinal and a presence bit.
The routine traverses the input once and empties any suffix after a match. -/
noncomputable def routine (want : Bool) : WordRoutine id firstReplyWord (firstReply want) where
  code := {
    tm := machine want
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.X + 2
    outputsFun input := by
      change StateTransition.EvalsToInTime (step want) (initList (machine want) (input.map id))
        (some (haltList (machine want) ((firstReplyWord (firstReply want input)).map id))) _
      simp only [List.map_id, init_eq, halt_eq, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_ofNat, id_eq]
      refine prepend (n := input.length + 1) (b := run .scan none input (unary 0)) ?_ ?_ (by omega)
      · reply_step
      · simpa [firstReplyWord] using scanRun want input none 0 }
  finiteAlphabet _ := (inferInstance : Fintype Bool)

end FirstReplyMachine
end FirstReply

end Recovery

namespace Entry

open Affine
open AffineRecoveryWordsSpec
open FieldArithmeticSpec (encodeVector)
open TimeModelSpec (Word unary readUnary separatePair optionalPair pairWords polyTime)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode fanout)
open FrameWordScans (polyTime_comp)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private TableReplyParts.prependTime TableReplyParts.constantTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Access one supplied linked seed by unary ordinal, preserving order and the
success bit even if the point has no scalar coordinates. -/
def linkedSeedAt (m : Nat) (p : Word × Word) : Word :=
  FrameWordScansSpec.access (DomainHeader.unaryPrefix p.1 ++ (linkedSeedRecords m p.2).getD [])

theorem linkedSeedAt_time {m : Nat} (hm : 3 ≤ m) :
    polyTime separatePair id (linkedSeedAt m) := by
  have copy : polyTime id id (id : Word → Word) :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have hr := polyTime_comp (linkedSeedRecords_time hm) (RetainedPair.runOptional copy)
  have hs : polyTime id id (fun w : Word => (linkedSeedRecords m w).getD []) :=
    reencode (id : Word → Word) (fun _ => rfl)
      (fun w => by cases h : linkedSeedRecords m w <;> simp [h]) hr
  have hc := polyTime_comp (RetainedPair.mapPair DomainHeader.unaryPrefixTime hs)
    RetainedPair.concatTime
  exact polyTime_comp hc (RetainedPair.forget FrameWordScans.accessTime)

theorem linkedSeedAt_encode {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m)
    (points : List P.Point) (i : Nat) :
    linkedSeedAt m (unary i, linkedBatchInput P points) =
      FrameWordScansSpec.reply (points[i]?.map (fun x => encodeVector x)) := by
  let records := points.map (fun x => encodeVector x)
  have hs : readUnary (unary i) = some (i, []) := by
    simpa only [List.append_nil] using (readUnary_encode i [])
  have hp := FrameWordScans.codec.1 records []
  simp only [List.append_nil] at hp
  simp only [linkedSeedAt, linkedSeedRecords_encode valid points, Option.getD_some,
    DomainHeader.unaryPrefix, hs, Option.map_some, Function.comp_apply,
    FrameWordScansSpec.access, readUnary_encode, FrameWordScansSpec.readWhole,
    show FrameWordScansSpec.readCounted (FrameWordScansSpec.writeCounted
      (List.map (fun x : P.Point => encodeVector x) points)) = some (records, []) from hp,
    Option.bind_eq_bind, Option.bind_some, records]
  change FrameWordScansSpec.reply (records[i]?) = _
  simp only [records, List.getElem?_map]
/-- An exhausted seed batch returns no ask, handing control to the move phase. -/
private def nextSeedFromHistory (m : Nat) (p : Word × Word) : Option Port :=
  (RetainedPair.nextArgument true (linkedSeedAt m (p.2, p.1))).map fun point =>
    .ask none point (false :: pairWords p.1 p.2)

def optionalPort (port : Option Port) : Word := (port.map portWord).getD []

private theorem pointTag (input : Word) :
    FrameWordScansSpec.reply (RetainedPair.nextArgument true (FrameWordScansSpec.access input)) =
      FrameWordScansSpec.access input := by
  have h (o : Option Word) :
      FrameWordScansSpec.reply (RetainedPair.nextArgument true (FrameWordScansSpec.reply o)) =
        FrameWordScansSpec.reply o := by cases o <;> rfl
  apply h


/-- Assemble a linked membership port from a saved word and an optional query. -/
def askIfFound (p : Word × Option Word) : Option Port :=
  p.2.map fun point => .ask none point p.1

def askIfFoundInput (p : Word × Option Word) : Word :=
  separatePair (p.1, tagOption p.2)

theorem askIfFound_time : polyTime askIfFoundInput optionalPort askIfFound := by
  have hpair : polyTime askIfFoundInput optionalPair
      (fun p : Word × Option Word => p.2.map fun w => (p.1, w)) := by
    apply reencode (id : Word × Option Word → Word × Option Word) ?_ (fun _ => rfl)
      (RetainedPair.promoteEncodedTime (id : Word → Word))
    rintro ⟨w, (_ | _)⟩ <;> rfl
  have hpack := polyTime_comp (polyTime_comp RetainedPair.swapTime
      TopicsUA.CSP.pairWords_polyTime)
    (TableReplyParts.prependTime [true, true, true, false, false])
  have houtput : polyTime optionalPair id
      (fun o : Option (Word × Word) => (o.map fun p => portWord (.ask none p.2 p.1)).getD []) := by
    have ht := RetainedPair.runOptional hpack
    exact reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun o => by cases o <;> rfl) (fun _ => rfl) ht
  apply reencode (id : Word × Option Word → Word × Option Word) (fun _ => rfl) ?_
    (polyTime_comp hpair houtput)
  rintro ⟨w, (_ | _)⟩ <;> rfl

private theorem nextSeedFromHistory_time {m : Nat} (hm : 3 ≤ m) :
    polyTime separatePair optionalPort (nextSeedFromHistory m) := by
  let point (p : Word × Word) := RetainedPair.nextArgument true (linkedSeedAt m (p.2, p.1))
  let saved (p : Word × Word) := false :: pairWords p.1 p.2
  have hpoint : polyTime separatePair tagOption point := by
    apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
      (polyTime_comp RetainedPair.swapTime (linkedSeedAt_time hm))
    intro p
    have he (o : Option Word) : tagOption o = FrameWordScansSpec.reply o := by cases o <;> rfl
    exact (he _).trans (pointTag _)
  have hs : polyTime separatePair id saved :=
    polyTime_comp TopicsUA.CSP.pairWords_polyTime (TableReplyParts.prependTime [false])
  have harg : polyTime separatePair askIfFoundInput (fun p => (saved p, point p)) :=
    reencode (eb := separatePair) (id : Word × Word → Word × Word)
      (fun _ => rfl) (fun _ => rfl) (fanout hs hpoint)
  exact polyTime_comp harg askIfFound_time

/-- Start on the first occurrence in the actual supplied seed batch. -/
def startLinked (m : Nat) (entry : Word) : Port :=
  (nextSeedFromHistory m (entry, unary 0)).getD (.done [false])

theorem startLinked_time {m : Nat} (hm : 3 ≤ m) :
    polyTime id portWord (startLinked m) := by
  have copy : polyTime id id (id : Word → Word) :=
    polyTime_comp RetainedPair.duplicateTime RetainedPair.secondTime
  have pack : polyTime id separatePair (fun w : Word => (w, unary 0)) :=
    fanout (eb := id) (ec := id) copy (TableReplyParts.constantTime (unary 0))
  have h := polyTime_comp pack (nextSeedFromHistory_time hm)

  have fallback : polyTime optionalPort id
      (fun o => ControlSummary.replyOr [false, false] (optionalPort o)) :=
    reencode optionalPort (fun _ => rfl) (fun _ => rfl)
      (ControlSummary.replyOr_polyTime [false, false])
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ (polyTime_comp h fallback)
  intro w
  cases hs : nextSeedFromHistory m (w, unary 0) with
  | none => simp [hs, startLinked, optionalPort, ControlSummary.replyOr, portWord]
  | some p => cases p <;> simp [hs, startLinked, optionalPort, ControlSummary.replyOr, portWord]

theorem startLinked_cons {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m)
    (x : P.Point) (xs : List P.Point) :
    startLinked m (linkedBatchInput P (x :: xs)) =
      .ask none (encodeVector x) (false :: pairWords (linkedBatchInput P (x :: xs)) (unary 0)) := by
  rw [startLinked, nextSeedFromHistory, linkedSeedAt_encode valid]
  rfl

theorem startLinked_nil {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m) :
    startLinked m (linkedBatchInput P []) = .done [false] := by
  rw [startLinked, nextSeedFromHistory, linkedSeedAt_encode valid]
  rfl

end Entry

namespace Entry

open Affine
open AffineRecoveryWordsSpec (linkedBatchInput)
open FieldArithmeticSpec (encodeVector)
open TimeModelSpec (Word unary separatePair polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)

/-- Read the first seed that received a negative answer from the supplied
batch. The first field contains the seed replies in occurrence order. -/
def anchorWord (m : Nat) (p : Word × Word) : Word :=
  let r := Recovery.firstReply false p.1
  if r.1 then linkedSeedAt m (unary r.2, p.2) else []

private def findPresence : Word → Option Word
  | [true] => some []
  | _ => none

theorem anchorWord_time {m : Nat} (hm : 3 ≤ m) :
    polyTime separatePair id (anchorWord m) := by
  let first := Recovery.FirstReplyMachine.routine false
  have firstTime : polyTime id Recovery.firstReplyWord (Recovery.firstReply false) :=
    ⟨first.code, ⟨first.finiteAlphabet⟩⟩
  have keepFirst := ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)
  have scan := polyTime_comp keepFirst firstTime
  have index := polyTime_comp scan
    (RetainedPair.reencode Recovery.firstReplyWord (fun _ => rfl) (fun _ => rfl)
      ScalarClosure.tail_time)
  have fromEntry := polyTime_comp (RetainedPair.fanout index RetainedPair.secondTime)
    (linkedSeedAt_time hm)
  have present : polyTime id id (BoundedPrefix.reply 1 findPresence) := by
    apply BoundedPrefix.time
    intro seen answer hs h
    unfold findPresence at h
    split at h
    · cases h
      rfl
    · contradiction
  have marker := polyTime_comp scan
    (RetainedPair.reencode Recovery.firstReplyWord (fun _ => rfl) (fun _ => rfl) present)
  have h := polyTime_comp (RetainedPair.fanout fromEntry marker) RetainedPair.selectPayloadTime
  apply RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨replies, entry⟩
  cases eq : (Recovery.firstReply false replies).1 <;>
    simp [anchorWord, Recovery.firstReplyWord, RetainedPair.selectPayload, eq,
      BoundedPrefix.reply, BoundedPrefix.read, BoundedPrefix.readFrom, findPresence]

theorem anchorWord_encode {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m)
    (points : List P.Point) (replies : Word) (size : replies.length = points.length) :
    anchorWord m (replies, linkedBatchInput P points) =
      FrameWordScansSpec.reply (((replies.zip points).find? (fun p => p.1 == false)).map
        (fun p => encodeVector p.2)) := by
  rw [show ((replies.zip points).find? (fun p => p.1 == false)).map
      (fun p => encodeVector p.2) =
      (((replies.zip points).find? (fun p => p.1 == false)).map Prod.snd).map
        (fun x => encodeVector x) by simp [Option.map_map, Function.comp_def]]
  rw [← Recovery.firstReply_pick false replies points size]
  unfold anchorWord
  cases found : (Recovery.firstReply false replies).1 with
  | false => simp [found, FrameWordScansSpec.reply]
  | true =>
    simp only [found, ite_true]
    exact linkedSeedAt_encode valid points _

end Entry

namespace Entry

open TimeModelSpec (Word polyTime separatePair optionalPair pairWords unpairWords unary)
open FieldArithmeticSpec (encodeList)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open AffineRecoveryWordsSpec (Port)

open Affine AffineRecoveryWordsSpec
open FieldArithmeticSpec (encodeVector)
open TimeModelSpec (readUnary)
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel


/-- Resume the linked seed phase using the freshly appended membership reply.
The continuation always retains the exact history and original seed result. -/
def tryNextLinkedSeed (m : Nat) (input : Word) : Option Port :=
  (appendMemberPair input).bind (nextSeedFromHistory m)

theorem tryNextLinkedSeed_time {m : Nat} (hm : 3 ≤ m) :
    polyTime id optionalPort (tryNextLinkedSeed m) := by
  let run (p : Option (Word × Word)) :=
    (p.map (optionalPort ∘ nextSeedFromHistory m)).getD []
  have h : polyTime optionalPair id run :=
    reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun o => by cases o <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (nextSeedFromHistory_time hm))
  refine reencode (id : Word → Word) (fun _ => rfl) ?_ (polyTime_comp appendMemberPair_time h)
  intro w
  cases hw : appendMemberPair w <;> simp [tryNextLinkedSeed, run, optionalPort, hw]

theorem tryNextLinkedSeed_encode {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m)
    (points : List P.Point) (history : List Recovery.LinkedReply) (b : Bool) :
    let entry := linkedBatchInput P points
    let next := history ++ [.member b]
    tryNextLinkedSeed m (b :: Recovery.linkedAuditSaved entry history) =
      points[next.length]?.map fun x =>
        .ask none (encodeVector x) (Recovery.linkedAuditSaved entry next) := by
  intro entry next
  rw [tryNextLinkedSeed, appendMemberPair_encode]
  let code := encodeList Recovery.encodeLinkedReply next
  have ht : DomainHeader.unaryPrefix code = unary next.length := by
    change DomainHeader.unaryPrefix (unary next.length ++ next.flatMap Recovery.encodeLinkedReply) =
      unary next.length
    rw [DomainHeader.unaryPrefix, readUnary_encode]
    rfl
  have hu : DomainHeader.unaryPrefix (unary next.length) = unary next.length := by
    have hp : readUnary (unary next.length) = some (next.length, []) := by
      simpa only [List.append_nil] using (readUnary_encode next.length [])
    rw [DomainHeader.unaryPrefix, hp]
    rfl
  have hlook : linkedSeedAt m (code, entry) = linkedSeedAt m (unary next.length, entry) := by
    simp only [linkedSeedAt, ht, hu]
  change nextSeedFromHistory m (entry, code) = _
  unfold nextSeedFromHistory
  rw [hlook, linkedSeedAt_encode valid points next.length]
  cases e : points[next.length]? <;> rfl

private theorem followCollect {P : PrimeSpace} {α β : Type}
    (point : α → P.Point) (want : Bool) (selected : Option Word)
    (finish : β → AuditSchedule) (replies : List Bool)
    (entries : List α) (next : List α → MembershipQuerySpec.Program P β)
    (x : α) (hx : entries[replies.length]? = some x) :
    ∃ cont : Bool → AuditSchedule,
      Recovery.followLinkedAudit
          (auditRecoveryProgram selected finish (MembershipQuerySpec.collect point want entries next))
          (replies.map Recovery.LinkedReply.member) =
        some (.ask selected (encodeVector (point x)) cont) := by
  induction replies generalizing entries next with
  | nil =>
    cases entries with
    | nil => simp at hx
    | cons a entries =>
      simp only [List.length_nil, List.getElem?_cons_zero, Option.some.injEq] at hx
      subst x
      exact ⟨_, rfl⟩
  | cons b replies ih =>
    cases entries with
    | nil => simp at hx
    | cons a entries =>
      simp only [List.length_cons, List.getElem?_cons_succ] at hx
      simp only [List.map_cons, MembershipQuerySpec.collect, auditRecoveryProgram,
        Recovery.followLinkedAudit]
      exact ih entries _ hx

private theorem followLinkedSeeds {P : PrimeSpace} (points : List P.Point)
    (replies : List Bool) (x : P.Point) (hx : points[replies.length]? = some x) :
    ∃ next : Bool → AuditSchedule,
      Recovery.followLinkedAudit (linkedAudit P points) (replies.map Recovery.LinkedReply.member) =
        some (.ask none (encodeVector x) next) :=
  followCollect id false none _ replies points MembershipQuerySpec.Program.done x hx

/-- After appending a reply that leaves another seed pending, the checked
entry and the reference replay produce the same port by occurrence. -/
theorem tryNextLinkedSeed_agrees {m : Nat} {P : PrimeSpace}
    (valid : BasicSpec.validArity P m) (points : List P.Point) (history : List Bool) (b : Bool)
    (waiting : history.length + 1 < points.length) :
    let entry := linkedBatchInput P points
    let replies := (history ++ [b]).map Recovery.LinkedReply.member
    ∃ next : Bool → AuditSchedule, ∃ x : P.Point,
      Recovery.followLinkedAudit (linkedAudit P points) replies =
        some (.ask none (encodeVector x) next) ∧
      tryNextLinkedSeed m (b :: Recovery.linkedAuditSaved entry
          (history.map Recovery.LinkedReply.member)) =
        some (Recovery.linkedAuditPort entry replies (.ask none (encodeVector x) next)) := by
  intro entry replies
  let x := points[history.length + 1]'waiting
  have hx : points[(history ++ [b]).length]? = some x := by
    simpa only [List.length_append, List.length_singleton] using
      (show points[history.length + 1]? = some x from List.getElem?_eq_getElem waiting)
  obtain ⟨next, reached⟩ := followLinkedSeeds points (history ++ [b]) x hx
  refine ⟨next, x, reached, ?_⟩
  rw [tryNextLinkedSeed_encode valid]
  have hs : ((history.map Recovery.LinkedReply.member) ++ [Recovery.LinkedReply.member b]).length =
    (history ++ [b]).length := by simp
  rw [hs, hx]
  simp [Recovery.linkedAuditPort, replies, entry]

end Entry

end TopicsUA.CSP.Runtime.AffineRecoveryWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Entry

open Affine AffineRecoveryWordsSpec
open FieldArithmeticSpec (encodeVector)
open TimeModelSpec (Word)

/-- The timed starter issues the first reference membership query, or finishes
immediately if the actual batch has no occurrences. -/
theorem startLinked_agrees {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m)
    (points : List P.Point) :
    let entry := linkedBatchInput P points
    startLinked m entry = Recovery.linkedAuditPort entry [] (linkedAudit P points) := by
  dsimp only
  cases points with
  | nil => rw [startLinked_nil valid]; rfl
  | cons x xs => rw [startLinked_cons valid]; rfl

theorem anchorWord_keptReplies {m : Nat} {P : PrimeSpace} (valid : BasicSpec.validArity P m)
    (points : List P.Point) (replies : Word) (size : replies.length = points.length) :
    anchorWord m (replies, linkedBatchInput P points) =
      FrameWordScansSpec.reply ((Recovery.keptReplies false replies points).head?.map
        (fun p => encodeVector p)) := by
  rw [anchorWord_encode valid points replies size]
  simp [Recovery.keptReplies, List.head?_map, List.head?_filter, Option.map_map, Function.comp_def]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Entry

namespace TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords.MoveHits

open Affine
open AffineRecoveryWordsSpec (encodeSelection tagOption)
open AffineRecoveryWords
open TimeModelSpec (Word unary readUnary pairWords unpairWords separatePair optionalPair polyTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode fanout)
open private productWord
  resultWord
  resultPair_eq
  first_time
  second_time
  pair_time
  append_time
  encode_value_time
  composeOption_time
  promote_time
  withLeft_time
  id_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime TableReplyParts.constantTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open AffineRecoveryWords.ProjectionFields

/-- Split off the two consecutive unary fields of a move address or its two
scalar operands, without changing the remaining word. -/
def splitFields (word : Word) : Option (Word × Word) := UnaryFields.split 2 word

theorem splitFields_time : polyTime id optionalPair splitFields := by
  have h := polyTime_comp (TableReplyParts.prependTime (unary 2)) Entry.splitTime
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro word
  simp [splitFields, Function.comp_def, AffineRecoveryWordsSpec.UnaryFields.splitInput,
    readUnary_encode]

theorem splitFields_exact (a b : Nat) (tail : Word) :
    splitFields (unary a ++ (unary b ++ tail)) = some (unary a ++ unary b, tail) := by
  simpa [splitFields, List.append_assoc] using Entry.split_fields [a,b] tail

/-- Return the full query point of one move record. -/
def recordPoint (word : Word) : Option Word :=
  (splitFields word).bind fun p => (splitFields p.2).map Prod.snd

theorem recordPoint_time : polyTime id tagOption recordPoint := by
  have hh := polyTime_comp (second_time id id) splitFields_time
  rw [← resultPair_eq] at hh
  have hh := polyTime_comp hh (RetainedPair.mapOptionalTime (second_time id id))
  have hh := composeOption_time hh
  rw [resultPair_eq] at hh
  exact polyTime_comp splitFields_time hh

/-- Return the old and replacement values as two unchanged unary fields. -/
def recordScalars (word : Word) : Option Word :=
  (splitFields word).bind fun p => (splitFields p.2).map Prod.fst

theorem recordScalars_time : polyTime id tagOption recordScalars := by
  have hh := polyTime_comp (second_time id id) splitFields_time
  rw [← resultPair_eq] at hh
  have hh := polyTime_comp hh (RetainedPair.mapOptionalTime (first_time id id))
  have hh := composeOption_time hh
  rw [resultPair_eq] at hh
  exact polyTime_comp splitFields_time hh

/-- Return the address as two unchanged unary fields. -/
def recordAddress (word : Word) : Option Word := (splitFields word).map Prod.fst

theorem recordAddress_time : polyTime id tagOption recordAddress := by
  have hh := RetainedPair.mapOptionalTime (first_time (id : Word → Word) (id : Word → Word))
  change polyTime (resultWord (productWord id id)) tagOption _ at hh
  rw [resultPair_eq] at hh
  exact polyTime_comp splitFields_time hh

open AffineRecoveryMoveWordsSpec (encodeRecord)

@[simp] theorem recordPoint_encode (p i a b : Nat) (w : Word) :
    recordPoint (encodeRecord p i a b w) = some w := by
  simp [recordPoint, encodeRecord, splitFields_exact, List.append_assoc]

@[simp] theorem recordScalars_encode (p i a b : Nat) (w : Word) :
    recordScalars (encodeRecord p i a b w) = some (unary a ++ unary b) := by
  simp [recordScalars, encodeRecord, splitFields_exact, List.append_assoc]

@[simp] theorem recordAddress_encode (p i a b : Nat) (w : Word) :
    recordAddress (encodeRecord p i a b w) = some (unary p ++ unary i) := by
  simp [recordAddress, encodeRecord, splitFields_exact, List.append_assoc]


/-- A match is selected by occurrence in the two streams. An omitted key
accepts every address, and a supplied key is the complete address word. -/
def matchesAddress (key : Option Word) (record : Word) : Bool :=
  match key with
  | none => true
  | some label => recordAddress record == some label


section SelectionTime

open TimeModelSpec (decisionBit)

private def headTrue (w : Word) : Bool := w.head?.getD false

namespace HeadBit

open FrameWordScansSpec
open Turing
open Function (update)

private inductive Label where
  | read | emit (b : Bool) | discard | done
  deriving Fintype

private def code : Label → Instruction Bool Label
  | .read => .pop false (fun b => .emit (b.getD false))
  | .emit b => .push true b .discard
  | .discard => .discard false .done
  | .done => .stop

private def memory (input output : Word) : Bool → Word
  | false => input
  | true => output

private theorem changeInput (input output word : Word) :
    update (memory input output) false word = memory word output := by
  funext k
  cases k <;> rfl

private theorem changeOutput (input output word : Word) :
    update (memory input output) true word = memory input word := by
  funext k
  cases k <;> rfl

private abbrev cfg (label : Option Label) (reg : Option Bool) (input output : Word) :
    Config Bool Label := ⟨label, reg, memory input output⟩

theorem run_time : polyTime id decisionBit headTrue := by
  let tm := machine code false true .read
  have hr : polyTime id id (decisionBit ∘ headTrue) := by
    apply words_polyTime_of_runs code false true .read (Polynomial.X + 4)
    intro w
    have hi : initList tm w = cfg (some .read) none w [] := by
      unfold initList
      congr 1
      funext k
      cases k <;> rfl
    have ho : haltList tm [headTrue w] = cfg none none [] [headTrue w] := by
      unfold haltList
      congr 1
      funext k
      cases k <;> rfl
    change Runs code (initList tm w) (haltList tm [headTrue w])
      ((Polynomial.X + 4 : Polynomial Nat).eval w.length)
    rw [hi, ho]
    have h₀ : Runs code (cfg (some .read) none w [])
        (cfg (some (.emit (headTrue w))) w.head? w.tail []) 1 := by
      apply Runs.one
      cases w <;> simp [TM2.step, TM2.stepAux, compile, code, cfg, memory, headTrue, changeInput]
    have h₁ : Runs code (cfg (some (.emit (headTrue w))) w.head? w.tail [])
        (cfg (some .discard) w.head? w.tail [headTrue w]) 1 := by
      exact Runs.one (by simp [TM2.step, TM2.stepAux, compile, code, cfg, changeOutput, memory])
    have h₂ : ExactRuns code (cfg (some .discard) w.head? w.tail [headTrue w])
        (cfg (some .done) none [] [headTrue w]) (w.tail.length + 1) := by
      simpa [cfg, memory, changeInput] using discard_runs code .discard .done false rfl
        (memory w.tail [headTrue w]) w.head?
    have h₃ : Runs code (cfg (some .done) none [] [headTrue w])
        (cfg none none [] [headTrue w]) 1 := Runs.one rfl
    refine (((h₀.append h₁).append (h₂.bounded le_rfl)).append h₃).mono ?_
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]
    cases w <;> simp <;> omega
  exact reencode (f := decisionBit ∘ headTrue) id (fun _ => rfl) (fun _ => rfl) hr

end HeadBit

/-- Form a bounded Boolean branch in the common encoding. -/
theorem choose_time {A B : Type} {ea : A → Word} {eb : B → Word}
    {flag : A → Bool} {yes no : A → B}
    (hc : polyTime ea decisionBit flag) (ht : polyTime ea eb yes)
    (hf : polyTime ea eb no) :
    polyTime ea eb (fun a => if flag a then yes a else no a) := by
  have hflag := encode_value_time hc
  have hleft : polyTime ea id (fun a => false :: eb (yes a)) :=
    polyTime_comp (encode_value_time ht) (TableReplyParts.prependTime [false])
  have hright : polyTime ea id (fun a => flag a :: eb (no a)) :=
    append_time hflag (encode_value_time hf)
  have h := polyTime_comp (fanout hleft hright) RetainedPair.selectPayloadTime
  have h := polyTime_comp h ScalarClosure.tail_time
  apply reencode (id : A → A) (fun _ => rfl) ?_ h
  intro a
  cases hflag : flag a <;>
    simp [Function.comp_def, RetainedPair.selectPayload, hflag]

private theorem constant_time {A B : Type} (ea : A → Word) (eb : B → Word) (b : B) :
    polyTime ea eb (fun _ : A => b) :=
  reencode ea (fun _ => rfl) (fun _ => rfl) (TableReplyParts.constantTime (eb b))

private def equalityCode (w : Word) : Word := decisionBit (w == [true, false, true])

private theorem equalityCode_time : polyTime id id equalityCode := by
  apply ControlSummary.boundedLookup 3 _ [false]
  · intro w hw
    have h : w ≠ [true, false, true] := by
      intro he
      simp [he] at hw
    simp [equalityCode, TimeModelSpec.decisionBit, show (w == [true, false, true]) = false from
      Bool.eq_false_iff.mpr (by simpa using h)]
  · intro w
    simp [equalityCode, TimeModelSpec.decisionBit]

/-- Equality of arbitrary words, implemented by the checked comparison. -/
theorem wordEq_time : polyTime separatePair decisionBit (fun p : Word × Word => p.1 == p.2) := by
  have hc := polyTime_comp TopicsUA.CSP.pairWords_polyTime
    (RetainedPair.forget FrameWordScans.compareWordsTime)
  have h := polyTime_comp hc equalityCode_time
  apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨w, v⟩
  simp only [Function.comp_def, id_eq, FrameWordScansSpec.compareWords,
    TopicsUA.CSP.unpairWords_pair, Option.bind_some, Option.pure_def, FrameWordScansSpec.reply]
  let cmp := @compare Word (@List.instOrd Bool instOrdBool)
  change decisionBit (w == v) = equalityCode (true :: FrameWordScansSpec.orderCode (cmp w v))
  by_cases e : w = v
  · have h : cmp w v = .eq := Std.LawfulEqCmp.compare_eq_iff_eq.mpr e
    rw [h]
    simp [e, equalityCode, FrameWordScansSpec.orderCode]
  · have hcmp : cmp w v ≠ .eq := fun hc => e (Std.LawfulEqCmp.compare_eq_iff_eq.mp hc)
    have hbeq : (w == v) = false := Bool.eq_false_iff.mpr (by simpa using e)
    cases hc : cmp w v with
    | eq => contradiction
    | lt => simp [equalityCode, FrameWordScansSpec.orderCode, hbeq]
    | gt => simp [equalityCode, FrameWordScansSpec.orderCode, hbeq]

private theorem missesKey_time : polyTime tagOption decisionBit (Option.isSome : Option Word → Bool) := by
  apply reencode (fun w : Option Word => tagOption w) (fun _ => rfl) ?_ HeadBit.run_time
  rintro (_ | _) <;> rfl

private theorem matchesAddress_time : polyTime (productWord tagOption id) decisionBit
    (fun p : Option Word × Word => matchesAddress p.1 p.2) := by
  have hkey := first_time tagOption (id : Word → Word)
  have hflag := polyTime_comp hkey missesKey_time
  have haddr := polyTime_comp (second_time tagOption (id : Word → Word)) recordAddress_time
  have hpair := fanout haddr hkey
  have heq := polyTime_comp hpair wordEq_time
  have hsame : polyTime (productWord tagOption id) decisionBit
      (fun p : Option Word × Word => recordAddress p.2 == p.1) := by
    apply reencode (id : Option Word × Word → Option Word × Word) (fun _ => rfl) ?_ heq
    rintro ⟨key, word⟩
    cases key <;> cases he : recordAddress word <;> simp [Function.comp_def, tagOption, he]
  have h := choose_time hflag hsame (constant_time (productWord tagOption id) decisionBit true)
  apply reencode (id : Option Word × Word → Option Word × Word) (fun _ => rfl) ?_ h
  rintro ⟨key, word⟩
  cases key <;> simp [matchesAddress]

end SelectionTime

private abbrev Scan := Option ((Option Word × Option Word) × Word × Word)

private def scanStep : Scan → Scan
  | none => none
  | some ((key, found), words, replies) =>
    (unpairWords words).map fun (record, rest) =>
      let result := found.or (if headTrue replies && matchesAddress key record then some record else none)
      ((key, result), rest, replies.tail)

/-- Scan a counted sequence of move records together with its Boolean replies. -/
def find (key : Option Word) (moves replies : Word) : Option Word :=
  (readUnary moves).bind fun (n, words) =>
    (scanStep^[n] (some ((key, none), words, replies))).bind (fun s => s.1.2)


section ScanTime

open TimeModelSpec (decisionBit)

private abbrev AddressState := Option Word × Option Word
private abbrev ScanData := AddressState × Word × Word
private abbrev Parsed := AddressState × Word × (Word × Word)

private def addressWord : AddressState → Word := productWord tagOption tagOption
private def dataWord : ScanData → Word := productWord addressWord (productWord id id)
private def scanWord : Scan → Word := resultWord dataWord
private def parsedWord : Parsed → Word :=
  productWord addressWord (productWord id (productWord id id))

private def afterParse (s : Parsed) : ScanData :=
  let (key, found) := s.1
  let (replies, record, rest) := s.2
  let result := found.or (if headTrue replies && matchesAddress key record then some record else none)
  ((key, result), rest, replies.tail)

private def parse (s : ScanData) : Option Parsed :=
  (unpairWords s.2.1).map fun r => (s.1, s.2.2, r)

private theorem parse_time : polyTime dataWord (resultWord parsedWord) parse := by
  have hleft : polyTime dataWord addressWord (Prod.fst : ScanData → AddressState) :=
    first_time addressWord (productWord id id)
  have hright : polyTime dataWord (productWord id id) (Prod.snd : ScanData → Word × Word) :=
    second_time addressWord (productWord id id)
  have hreplies := polyTime_comp hright (second_time (id : Word → Word) id)
  have hwords := polyTime_comp hright (first_time (id : Word → Word) id)
  have hread := polyTime_comp hwords TopicsUA.CSP.unpairWords_polyTime
  rw [← resultPair_eq] at hread
  have h := withLeft_time hreplies hread
  have h' := withLeft_time hleft h
  apply reencode (id : ScanData → ScanData) (fun _ => rfl) ?_ h'
  intro x
  simp [parse, parsedWord, Function.comp_def, Option.map_map]

private theorem afterParse_time : polyTime parsedWord dataWord afterParse := by
  have had : polyTime parsedWord addressWord (Prod.fst : Parsed → AddressState) :=
    first_time addressWord (productWord id (productWord id id))
  have hdata : polyTime parsedWord (productWord id (productWord id id))
      (Prod.snd : Parsed → Word × (Word × Word)) :=
    second_time addressWord (productWord id (productWord id id))
  have hkey := polyTime_comp had (first_time tagOption tagOption)
  have hfound := polyTime_comp had (second_time tagOption tagOption)
  have hreplies := polyTime_comp hdata (first_time (id : Word → Word) (productWord id id))
  have hrecordRest := polyTime_comp hdata (second_time (id : Word → Word) (productWord id id))
  have hrecord := polyTime_comp hrecordRest (first_time (id : Word → Word) id)
  have hrest := polyTime_comp hrecordRest (second_time (id : Word → Word) id)
  have htail := polyTime_comp hreplies ScalarClosure.tail_time
  have hhead := polyTime_comp hreplies HeadBit.run_time
  have hmatch := polyTime_comp (pair_time hkey hrecord) matchesAddress_time
  have htest : polyTime parsedWord decisionBit
      (fun s : Parsed => headTrue s.2.1 && matchesAddress s.1.1 s.2.2.1) := by
    apply reencode (id : Parsed → Parsed) (fun _ => rfl) ?_
      (choose_time hhead hmatch (constant_time parsedWord decisionBit false))
    rintro ⟨q, b, r⟩
    cases h : headTrue b <;> simp [Function.comp_def, h]
  have hsome : polyTime (id : Word → Word) tagOption (@some Word) :=
    reencode (f := fun w => [true] ++ w) id (fun _ => rfl) (fun _ => rfl)
      (TableReplyParts.prependTime [true])
  have hcan := choose_time htest (polyTime_comp hrecord hsome)
    (constant_time parsedWord tagOption none)
  have hsave := choose_time (polyTime_comp hfound missesKey_time) hfound hcan
  have hresult := pair_time (pair_time hkey hsave) (pair_time hrest htail)
  apply reencode (id : Parsed → Parsed) (fun _ => rfl) ?_ hresult
  rintro ⟨⟨key, found⟩, replies, record, rest⟩
  cases found <;> rfl

private theorem scanStep_time : polyTime scanWord scanWord scanStep := by
  have hparse := polyTime_comp parse_time (RetainedPair.mapOptionalTime afterParse_time)
  have h := composeOption_time hparse
  apply reencode (id : Scan → Scan) (fun _ => rfl) ?_ h
  rintro (_ | ⟨⟨k,f⟩, w,r⟩)
  · rfl
  · cases hw : unpairWords w with
    | none => simp [scanWord, scanStep, parse, Function.comp_def, hw]
    | some p =>
      cases p
      simp [scanWord, scanStep, parse, afterParse, hw]

private theorem scanStep_size (s : Scan) :
    (scanWord (scanStep s)).length ≤ (scanWord s).length := by
  rcases s with _ | ⟨⟨key, found⟩, words, replies⟩
  · simp [scanStep]
  cases hu : unpairWords words with
  | none => simp [scanWord, scanStep, hu, resultWord]
  | some p =>
    obtain ⟨record, rest⟩ := p
    have hw := congrArg List.length ((TopicsUA.CSP.unpairWords_exact _ _ _).mp hu)
    rw [TopicsUA.CSP.pairWords_length] at hw
    cases hfound : found with
    | none =>
      cases hm : headTrue replies && matchesAddress key record <;>
        simp only [scanStep, hu, hm, scanWord, resultWord, Option.map_some, Option.getD_some,
          List.length_cons, Option.or, dataWord, addressWord, productWord,
          TopicsUA.CSP.separatePair_length, Bool.false_eq_true, ite_false, ite_true]
      all_goals
        have htail : replies.tail.length ≤ replies.length := by cases replies <;> simp
        simp [tagOption]
        omega
    | some word =>
      have htail : replies.tail.length ≤ replies.length := by cases replies <;> simp
      simp [scanStep, hu, scanWord, resultWord, dataWord, addressWord, productWord,
        TopicsUA.CSP.separatePair_length]
      omega

private theorem scanLoop_time : polyTime (CountedWordLoop.encodeWith scanWord) scanWord
    (fun p : Nat × Scan => scanStep^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime scanStep_time Polynomial.X
  intro n s i _hi
  clear _hi
  have hiter : (scanWord (scanStep^[i] s)).length ≤ (scanWord s).length := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      exact (scanStep_size _).trans ih
  exact hiter.trans (by simp [CountedWordLoop.encodeWith])

private theorem scanAnswer_time : polyTime scanWord tagOption (fun s : Scan => s.bind (fun d => d.1.2)) := by
  have h := RetainedPair.runOptional
    (polyTime_comp (first_time addressWord (productWord id id)) (second_time tagOption tagOption))
  apply reencode (id : Scan → Scan) (fun _ => rfl) ?_ h
  rintro (_ | ⟨⟨k,f⟩, w,r⟩)
  · rfl
  · cases f <;> rfl

def findInput : Option Word × Word × Word → Word :=
  productWord tagOption (productWord id id)

private abbrev PrepView := (Option Word × Word) × (Nat × Word)
private def prepWord : PrepView → Word :=
  productWord (productWord tagOption id) (productWord unary id)

private def prepare (input : Option Word × Word × Word) : Option PrepView :=
  (readUnary input.2.1).map fun q => ((input.1, input.2.2), q)

private theorem prepare_time : polyTime findInput (resultWord prepWord) prepare := by
  have hk := first_time tagOption (productWord id id)
  have data := second_time tagOption (productWord id id)
  have hw := polyTime_comp data (first_time (id : Word → Word) id)
  have hr := polyTime_comp data (second_time (id : Word → Word) id)
  have hn := polyTime_comp hw ScalarClosure.readUnary_time
  have htag : ScalarClosure.unarySplitWord = resultWord (productWord unary id) := by
    funext o
    rcases o with _ | ⟨n, w⟩ <;> rfl
  rw [htag] at hn
  exact withLeft_time (pair_time hk hr) hn

private def launch (p : PrepView) : Nat × Scan :=
  (p.2.1, some ((p.1.1, none), p.2.2, p.1.2))

private theorem launch_time :
    polyTime prepWord (CountedWordLoop.encodeWith scanWord) launch := by
  have hfirst := first_time (productWord tagOption (id : Word → Word)) (productWord unary id)
  have hsecond := second_time (productWord tagOption (id : Word → Word)) (productWord unary id)
  have hkey := polyTime_comp hfirst (first_time tagOption (id : Word → Word))
  have hnone := constant_time prepWord tagOption none
  have hreplies := polyTime_comp hfirst (second_time tagOption (id : Word → Word))
  have hcount := polyTime_comp hsecond (first_time unary (id : Word → Word))
  have hwords := polyTime_comp hsecond (second_time unary (id : Word → Word))
  have hdata := pair_time (pair_time hkey hnone) (pair_time hwords hreplies)
  have hstate := polyTime_comp (encode_value_time hdata) (TableReplyParts.prependTime [true])
  have h := append_time (encode_value_time hcount) hstate
  exact reencode (id : PrepView → PrepView) (eb := (id : Word → Word)) (fun _ => rfl)
    (fun _ => rfl) h

theorem find_time :
    polyTime findInput tagOption (fun p : Option Word × Word × Word => find p.1 p.2.1 p.2.2) := by
  have h := polyTime_comp prepare_time
    (RetainedPair.runOptional (polyTime_comp (polyTime_comp launch_time scanLoop_time) scanAnswer_time))
  apply reencode (id : Option Word × Word × Word → Option Word × Word × Word)
    (fun _ => rfl) ?_ h
  rintro ⟨key, words, replies⟩
  cases h : readUnary words <;> simp [find, prepare, launch, Function.comp_def, h, tagOption]

end ScanTime

private theorem unpair_frame (record tail : Word) :
    unpairWords (pairWords record [] ++ tail) = some (record, tail) := by
  apply (TopicsUA.CSP.unpairWords_exact _ _ _).mpr
  simp [TimeModelSpec.pairWords, List.append_assoc]

private theorem scan_encoded (key found : Option Word) (records : List Word) (replies : Word)
    (hlen : records.length = replies.length) :
    (scanStep^[records.length]
      (some ((key, found), records.flatMap (fun r => pairWords r []), replies))).bind
      (fun s => s.1.2) =
    found.or ((records.zip replies).findSome? fun (r, b) =>
      if b && matchesAddress key r then some r else none) := by
  induction records generalizing found replies with
  | nil => simp
  | cons record records ih =>
    cases replies with
    | nil => simp at hlen
    | cons b replies =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.length_cons, Function.iterate_succ_apply]
      simp only [List.flatMap_cons, scanStep, unpair_frame, List.zip_cons_cons,
        List.findSome?_cons, Option.map_some, headTrue, List.head?_cons, Option.getD_some,
        List.tail_cons]
      rw [ih _ replies hlen]
      by_cases hc : b = true ∧ matchesAddress key record = true
      · cases found <;> simp [hc]
      · cases found <;> simp [hc]

theorem find_encode (key : Option Word) (records : List Word) (replies : Word)
    (hlen : records.length = replies.length) :
    find key (FrameWordScansSpec.writeCounted records) replies =
      (records.zip replies).findSome? (fun (r, b) =>
        if b && matchesAddress key r then some r else none) := by
  simp only [find, FrameWordScansSpec.writeCounted, readUnary_encode, Option.bind_some]
  simpa using scan_encoded key none records replies hlen

open AffineRecoveryMoveWordsSpec (alternatives encodeMove encodeMoves)

def hits {A : Type} : List A → Word → List A
  | a :: as, b :: bs => if b then a :: hits as bs else hits as bs
  | _, _ => []

private theorem find_hits {A : Type} (encode : A → Word) (key : Option Word)
    (objects : List A) (replies : Word) :
    ((objects.map encode).zip replies).findSome? (fun (r, b) =>
        if b && matchesAddress key r then some r else none) =
      (hits objects replies).findSome? (fun a =>
        if matchesAddress key (encode a) then some (encode a) else none) := by
  induction objects generalizing replies with
  | nil => simp [hits]
  | cons a as ih =>
    cases replies with
    | nil => simp [hits]
    | cons b bs =>
      cases b with
      | false =>
        change ((as.map encode).zip bs).findSome? (fun (r, b) =>
          if b && matchesAddress key r then some r else none) = _
        exact ih bs
      | true =>
        rw [List.map_cons, List.zip_cons_cons, List.findSome?_cons, hits, if_pos rfl,
          List.findSome?_cons]
        simp only [Bool.true_and]
        rw [ih bs]

theorem find_hits_encode {P : PrimeSpace} (anchor : P.Point) (key : Option Word)
    (replies : Word) (hlen : (alternatives anchor).length = replies.length) :
    find key (encodeMoves anchor) replies =
      (hits (alternatives anchor) replies).findSome? (fun a =>
        if matchesAddress key (encodeMove anchor a.1 a.2) then some (encodeMove anchor a.1 a.2)
          else none) := by
  unfold encodeMoves AffineRecoveryMoveWordsSpec.records
  rw [find_encode _ _ _ (by simpa using hlen)]
  exact find_hits _ _ _ _

theorem hits_map {A B : Type} (f : A → B) (objects : List A) (replies : Word) :
    hits (objects.map f) replies = (hits objects replies).map f := by
  induction objects generalizing replies with
  | nil => rfl
  | cons a as ih =>
    cases replies with
    | nil => rfl
    | cons b bs => cases b <;> simp [hits, ih]

theorem find_first_encode {P : PrimeSpace} (anchor : P.Point)
    (replies : Word) (hlen : (alternatives anchor).length = replies.length) :
    find none (encodeMoves anchor) replies =
      ((hits (alternatives anchor) replies).head?).map (fun a => encodeMove anchor a.1 a.2) := by
  rw [find_hits_encode _ _ _ hlen]
  cases hits (alternatives anchor) replies <;> rfl

theorem find_coordinate_encode {P : PrimeSpace} (anchor : P.Point) (c : P.Coordinate)
    (replies : Word) (hlen : (alternatives anchor).length = replies.length) :
    find (some (unary c.1.val ++ unary c.2.val)) (encodeMoves anchor) replies =
      ((hits (alternatives anchor) replies).find? (fun a => decide (a.1 = c))).map
        (fun a => encodeMove anchor a.1 a.2) := by
  rw [find_hits_encode _ _ _ hlen]
  generalize hits (alternatives anchor) replies = successes
  induction successes with
  | nil => rfl
  | cons a as ih =>
    have hkey : matchesAddress (some (unary c.1.val ++ unary c.2.val)) (encodeMove anchor a.1 a.2) =
        decide (a.1 = c) := by
      apply Bool.eq_iff_iff.mpr
      simp only [matchesAddress, encodeMove, recordAddress_encode, beq_iff_eq, Option.some.injEq,
        decide_eq_true_eq]
      constructor
      · intro h
        have hu := congrArg readUnary h
        rw [readUnary_encode, readUnary_encode] at hu
        have h1 := congrArg Prod.fst (Option.some.inj hu)
        have h2word := congrArg Prod.snd (Option.some.inj hu)
        have hv := congrArg (fun w => (readUnary w).map Prod.fst) h2word
        have hu₁ : readUnary (unary a.1.2.val) = some (a.1.2.val, []) := by
          simpa using readUnary_encode a.1.2.val []
        have hu₂ : readUnary (unary c.2.val) = some (c.2.val, []) := by
          simpa using readUnary_encode c.2.val []
        rw [hu₁, hu₂] at hv
        have hprime : a.1.1 = c.1 := Subtype.ext h1
        obtain ⟨⟨p, i⟩, x⟩ := a
        obtain ⟨q, j⟩ := c
        change p = q at hprime
        subst q
        have hi : i = j := Fin.ext (Option.some.inj hv)
        subst j
        rfl
      · rintro rfl
        rfl
    by_cases hc : a.1 = c <;>
      simp [List.findSome?_cons, List.find?_cons, hkey, hc, ih]

end TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords.MoveHits

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Entry

open Affine AffineRecoveryWordsSpec
open TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords
open AffineRecoveryMoveWordsSpec (encodeMoves records indexRecord IndexWords)
open TimeModelSpec (Word unary separatePair polyTime)
open FieldArithmeticSpec (encodeVector)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode fanout)
open FrameWordScans (polyTime_comp)

/-- Retrieve the point of a counted move record by its unary occurrence index. -/
def movePointAt (p : Word × Word) : Option Word :=
  (RetainedPair.nextArgument true (indexRecord (p.1 ++ p.2))).bind MoveHits.recordPoint

theorem movePointAt_time : polyTime separatePair tagOption movePointAt := by
  have scan := polyTime_comp RetainedPair.concatTime (RetainedPair.forget FrameWordScans.accessTime)
  let selected (p : Word × Word) :=
    RetainedPair.nextArgument true (indexRecord (p.1 ++ p.2))
  have view : polyTime separatePair tagOption selected := by
    apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ scan
    intro p
    have he (o : Option Word) :
        tagOption (RetainedPair.nextArgument true (FrameWordScansSpec.reply o)) =
          FrameWordScansSpec.reply o := by cases o <;> rfl
    unfold selected indexRecord FrameWordScansSpec.access
    apply he
  have consume := RetainedPair.runOptional MoveHits.recordPoint_time
  apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp view consume)
  intro p
  change tagOption ((selected p).bind MoveHits.recordPoint) =
    ((selected p).map (tagOption ∘ MoveHits.recordPoint)).getD []
  cases selected p <;> rfl

theorem movePointAt_encode (indexed : IndexWords) {P : PrimeSpace} (t : P.Point) (i : Nat) :
    movePointAt (unary i, encodeMoves t) =
      ((AffineRecoveryMoveWordsSpec.alternatives t)[i]?).map
        (fun a => encodeVector (MembershipQuerySpec.replace t a.1 a.2)) := by
  unfold movePointAt
  simp only [indexed.2]
  unfold records
  rw [List.getElem?_map]
  cases h : (AffineRecoveryMoveWordsSpec.alternatives t)[i]? with
  | none => rfl
  | some a =>
    simp [FrameWordScansSpec.reply, RetainedPair.nextArgument, AffineRecoveryMoveWordsSpec.encodeMove]

def moveAskInput (p : Word × (Word × Word)) : Word :=
  separatePair (p.1, separatePair p.2)

/-- Keep the caller's linked continuation and ask for the indexed move point. -/
def tryMoveAsk (p : Word × (Word × Word)) : Option Port :=
  askIfFound (p.1, movePointAt p.2)

theorem tryMoveAsk_time : polyTime moveAskInput optionalPort tryMoveAsk := by
  have first : polyTime moveAskInput id (Prod.fst : Word × (Word × Word) → Word) :=
    ScopeMask.pairFirst id separatePair
  have second : polyTime moveAskInput separatePair (Prod.snd : Word × (Word × Word) → Word × Word) :=
    reencode (ed := separatePair) (fun p : Word × (Word × Word) => (p.1, separatePair p.2))
      (fun _ => rfl) (fun _ => rfl) RetainedPair.secondTime
  have both : polyTime moveAskInput askIfFoundInput
      (fun p : Word × (Word × Word) => (p.1, movePointAt p.2)) :=
    reencode (eb := separatePair) (id : Word × (Word × Word) → Word × (Word × Word))
      (fun _ => rfl) (fun _ => rfl) (fanout first (polyTime_comp second movePointAt_time))
  exact polyTime_comp both askIfFound_time

theorem tryMoveAsk_encode (indexed : IndexWords) (agrees : AffineRecoveryMoveWordsSpec.MovesAgreement)
    {P : PrimeSpace} (t : P.Point) (i : Nat) (saved : Word) :
    tryMoveAsk (saved, (unary i, encodeMoves t)) =
      ((MembershipQuerySpec.moves t)[i]?).map (fun a => Port.ask none (encodeVector a.2) saved) := by
  rw [tryMoveAsk, movePointAt_encode indexed, ← agrees t]
  simp only [List.getElem?_map, askIfFound, Option.map_map]
  rfl

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Entry

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.AnchorBlock

open Affine AffineRecoveryWordsSpec
open FieldArithmeticSpec (encodeList encodeSpace encodeVector)
open TimeModelSpec (Word unary readUnary polyTime separatePair optionalPair decisionBit)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode fanout)
open Polynomial (X)
open private TableReplyParts.prependTime TableReplyParts.constantTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
open private splitPoint_supply
  productWord resultWord resultPair_eq
  first_time second_time pair_time
  append_time encode_value_time
  composeOption_time withLeft_time
  id_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords

open ProjectionFields

private def splitField (w : Word) : Option (Word × Word) := UnaryFields.split 1 w

private theorem splitField_time : polyTime id optionalPair splitField := by
  have timed := polyTime_comp (TableReplyParts.prependTime (unary 1)) Entry.splitTime
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ timed
  intro w
  simp [splitField, AffineRecoveryWordsSpec.UnaryFields.splitInput, readUnary_encode]

@[simp] private theorem splitField_encode (n : Nat) (tail : Word) :
    splitField (unary n ++ tail) = some (unary n, tail) := by
  simpa [splitField] using Entry.split_fields [n] tail

private abbrev HeaderFields := Word × Word × Word

private def hdrEnc : HeaderFields → Word := productWord id (productWord id id)

private def splitHeader (header : Word) : Option HeaderFields :=
  (splitField header).bind fun p => (splitField p.2).map (Prod.mk p.1)

private theorem splitHeader_time : polyTime id (resultWord hdrEnc) splitHeader := by
  have inner : polyTime (productWord id id) (resultWord hdrEnc)
      (fun p : Word × Word => (splitField p.2).map (Prod.mk p.1)) := by
    have h := splitField_time
    rw [← resultPair_eq] at h
    exact withLeft_time (first_time id id) (polyTime_comp (second_time id id) h)
  have bind := composeOption_time inner
  rw [resultPair_eq] at bind
  exact polyTime_comp splitField_time bind

private abbrev CutFields := (Word × Word) × Word × (Word × Word)

private def cutEnc : CutFields → Word :=
  productWord (productWord id id) (productWord id (productWord id id))

/-- Split off one header block and the corresponding number of scalar fields,
returning the block's prime and dimension, its bytes, and the two suffixes. -/
private def cut (p : Word × Word) : Option CutFields := do
  let (prime, dim, header) ← splitHeader p.1
  let (block, tail) ← Entry.splitPoint dim p.2
  pure ((prime, dim), block, (header, tail))

private theorem cut_time : polyTime separatePair (resultWord cutEnc) cut := by
  have hd : polyTime hdrEnc id (fun p : HeaderFields => p.2.1) := by
    have hr : polyTime hdrEnc (productWord id id) (Prod.snd : HeaderFields → Word × Word) :=
      second_time (id : Word → Word) (productWord id id)
    exact polyTime_comp hr (first_time (id : Word → Word) (id : Word → Word))
  have hh : polyTime hdrEnc id (fun p : HeaderFields => p.2.2) := by
    have hr : polyTime hdrEnc (productWord id id) (Prod.snd : HeaderFields → Word × Word) :=
      second_time (id : Word → Word) (productWord id id)
    exact polyTime_comp hr (second_time (id : Word → Word) (id : Word → Word))
  let saved := productWord hdrEnc id
  let cutPoint (p : HeaderFields × Word) := Entry.splitPoint p.1.2.1 p.2
  have src : polyTime separatePair (resultWord saved)
      (fun p : Word × Word => (splitHeader p.1).map fun h => (h, p.2)) := by
    have ha := withLeft_time (second_time id id)
      (polyTime_comp (first_time id id) splitHeader_time)
    have swap : polyTime (productWord id hdrEnc) saved (fun p : Word × HeaderFields => p.swap) :=
      pair_time (second_time id hdrEnc) (first_time id hdrEnc)
    have hs := RetainedPair.mapOptionalTime swap
    refine reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ (polyTime_comp ha hs)
    intro p
    cases h : splitHeader p.1 <;> simp [h, resultWord]
  have hdim : polyTime saved id (fun p : HeaderFields × Word => p.1.2.1) := by
    have hh' : polyTime saved hdrEnc (Prod.fst : HeaderFields × Word → HeaderFields) :=
      first_time hdrEnc (id : Word → Word)
    exact polyTime_comp (g := fun p : HeaderFields => p.2.1) hh' hd
  have hpt := polyTime_comp (pair_time hdim (second_time hdrEnc id)) Entry.splitPoint_time
  have hpt' : polyTime saved (resultWord (productWord id id)) cutPoint := by
    rw [resultPair_eq]
    exact hpt
  have holder := withLeft_time (first_time hdrEnc id) hpt'
  let pairEnc := productWord hdrEnc (productWord id id)
  have hleft := first_time hdrEnc (productWord id id)
  have hright := second_time hdrEnc (productWord id id)
  have hprime : polyTime pairEnc id (fun p : HeaderFields × (Word × Word) => p.1.1) :=
    polyTime_comp hleft (first_time id (productWord id id))
  have hdim : polyTime pairEnc id (fun p : HeaderFields × (Word × Word) => p.1.2.1) :=
    polyTime_comp (g := fun p : HeaderFields => p.2.1) hleft hd
  have hheader : polyTime pairEnc id (fun p : HeaderFields × (Word × Word) => p.1.2.2) :=
    polyTime_comp (g := fun p : HeaderFields => p.2.2) hleft hh
  have hblock : polyTime pairEnc id (fun p : HeaderFields × (Word × Word) => p.2.1) :=
    polyTime_comp hright (first_time id id)
  have htail : polyTime pairEnc id (fun p : HeaderFields × (Word × Word) => p.2.2) :=
    polyTime_comp hright (second_time id id)
  have pack : polyTime pairEnc cutEnc
      (fun p : HeaderFields × (Word × Word) => ((p.1.1, p.1.2.1), p.2.1, (p.1.2.2, p.2.2))) :=
    pair_time (pair_time hprime hdim) (pair_time hblock (pair_time hheader htail))
  have result := polyTime_comp holder (RetainedPair.mapOptionalTime pack)
  refine reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp src (composeOption_time result))
  intro p
  obtain ⟨header, vector⟩ := p
  cases h : splitHeader header with
  | none => simp [cut, h, Function.comp_def]
  | some q =>
    obtain ⟨prime, dim, rest⟩ := q
    cases hv : Entry.splitPoint dim vector <;>
      simp [cut, h, hv, cutPoint, Function.comp_def]

private theorem cut_shrinks {header vector prime dim block hdr tail : Word}
    (h : cut (header, vector) = some ((prime, dim), block, (hdr, tail))) :
    dim.length ≤ header.length ∧ hdr.length ≤ header.length ∧
    block.length ≤ vector.length ∧ tail.length ≤ vector.length := by
  unfold cut splitHeader at h
  cases e₁ : splitField header with
  | none => simp [e₁] at h
  | some q =>
    obtain ⟨p, rest⟩ := q
    cases e₂ : splitField rest with
    | none => simp [e₁, e₂] at h
    | some q =>
      obtain ⟨d, hdr'⟩ := q
      cases e₃ : Entry.splitPoint d vector with
      | none => simp [e₁, e₂, e₃] at h
      | some q =>
        obtain ⟨b,t⟩ := q
        simp [e₁, e₂, e₃] at h
        rcases h with ⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩
        have e₁ := UnaryFields.split_preserves e₁
        have e₂ := UnaryFields.split_preserves e₂
        have hb := splitPoint_supply e₃
        simp only [e₁,e₂,List.length_append]
        omega


open TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords

private abbrev ScanValue := Bool × Word × Word × Word

private def valueEnc : ScanValue → Word :=
  productWord decisionBit (productWord id (productWord id id))

private def scanEnc : Option ScanValue → Word := resultWord valueEnc

private def advance (p : ScanValue) : Option ScanValue :=
  if p.1 then some p else
    (cut p.2.2).map fun q =>
      if q.1.1 == p.2.1 then (true, p.2.1, q.1.2, q.2.1)
      else (false, p.2.1, q.2.2)

private def advanceOpt (p : Option ScanValue) : Option ScanValue := p.bind advance

private theorem constant_time {A B : Type} (ea : A → Word) (eb : B → Word) (b : B) :
    polyTime ea eb (fun _ : A => b) :=
  reencode ea (fun _ => rfl) (fun _ => rfl) (TableReplyParts.constantTime (eb b))

private theorem some_time {A B : Type} {ea : A → Word} {eb : B → Word} {f : A → B}
    (h : polyTime ea eb f) : polyTime ea (resultWord eb) (fun x => some (f x)) := by
  have ht := polyTime_comp (encode_value_time h) (TableReplyParts.prependTime [true])
  exact reencode (id : A → A) (fun _ => rfl) (fun _ => rfl) ht

private theorem advance_time : polyTime valueEnc scanEnc advance := by
  let memoryEnc := productWord id (productWord id id)
  have flagTime : polyTime valueEnc decisionBit (Prod.fst : ScanValue → Bool) :=
    first_time decisionBit memoryEnc
  have memTime : polyTime valueEnc memoryEnc (Prod.snd : ScanValue → Word × Word × Word) :=
    second_time decisionBit memoryEnc
  have tw := polyTime_comp memTime (first_time (id : Word → Word) (productWord id id))
  have tc := polyTime_comp
    (polyTime_comp memTime (second_time (id : Word → Word) (productWord id id))) cut_time
  have incoming := withLeft_time tw tc
  let cutData := productWord id cutEnc
  have wantTime := first_time (id : Word → Word) cutEnc
  have cutTime := second_time (id : Word → Word) cutEnc
  let addressEnc := productWord id id
  let tailsEnc := productWord id addressEnc
  have ta := polyTime_comp cutTime (first_time addressEnc tailsEnc)
  have tt := polyTime_comp cutTime (second_time addressEnc tailsEnc)
  have tp := polyTime_comp ta (first_time (id : Word → Word) (id : Word → Word))
  have td := polyTime_comp ta (second_time (id : Word → Word) (id : Word → Word))
  have tb := polyTime_comp tt (first_time (id : Word → Word) addressEnc)
  have tr := polyTime_comp tt (second_time (id : Word → Word) addressEnc)
  have cmp := polyTime_comp (pair_time tp wantTime) MoveHits.wordEq_time
  have select := MoveHits.choose_time cmp
    (pair_time (constant_time cutData decisionBit true) (pair_time wantTime (pair_time td tb)))
    (pair_time (constant_time cutData decisionBit false) (pair_time wantTime tr))
  have hstep := polyTime_comp incoming (RetainedPair.mapOptionalTime select)
  have hstep' : polyTime valueEnc scanEnc
      (fun p : ScanValue => (cut p.2.2).map fun q =>
        if q.1.1 == p.2.1 then (true, p.2.1, q.1.2, q.2.1)
        else (false, p.2.1, q.2.2)) := by
    apply reencode (id : ScanValue → ScanValue) (fun _ => rfl) ?_ hstep
    intro p
    cases h : cut p.2.2 <;> simp [resultWord, scanEnc, valueEnc, Function.comp_def, h]
  have hkeep : polyTime valueEnc scanEnc (fun p : ScanValue => some p) := by
    exact some_time (reencode valueEnc (fun _ => rfl) (fun _ => rfl) id_time)
  exact MoveHits.choose_time flagTime hkeep hstep'

private theorem advance_length (state : Option ScanValue) :
    (scanEnc (advanceOpt state)).length ≤ (scanEnc state).length := by
  cases state with
  | none => rfl
  | some state =>
    rcases state with ⟨found, wanted, header, vector⟩
    cases found with
    | true => rfl
    | false =>
      cases h : cut (header, vector) with
      | none => simp [advanceOpt, advance, h, scanEnc, resultWord]
      | some cut =>
        obtain ⟨⟨p,d⟩,b,r,t⟩ := cut
        obtain ⟨hd,hr,hb,ht⟩ := cut_shrinks h
        have flagLen (k : Bool) : (decisionBit k).length = 1 := rfl
        by_cases e : p = wanted <;>
          simp only [advanceOpt, advance, Option.bind_some, Bool.false_eq_true, ite_false,
            h, beq_iff_eq, e, ite_true, Option.map_some, scanEnc,
            resultWord, Option.getD_some, List.length_cons, valueEnc, productWord,
            TopicsUA.CSP.separatePair_length, id_eq, flagLen] <;> omega

private theorem iterate_time :
    polyTime (CountedWordLoop.encodeWith scanEnc) scanEnc
      (fun p : Nat × Option ScanValue => advanceOpt^[p.1] p.2) := by
  apply CountedWordLoop.iterateEncodedTime (f := advanceOpt) (size := X)
  · exact composeOption_time advance_time
  · intro n st i hi
    have iter : ∀ i state, (scanEnc (advanceOpt^[i] state)).length ≤ (scanEnc state).length := by
      intro i
      induction i with
      | zero => intro s; simp
      | succ i ih =>
        intro s
        rw [Function.iterate_succ_apply]
        exact (ih (advanceOpt s)).trans (advance_length s)
    refine (iter i st).trans ?_
    simp [CountedWordLoop.encodeWith]

/-- The requested unary prime, then the separately framed header and vector. -/
def inputWord (p : Word × Word × Word) : Word := productWord id (productWord id id) p

private def prepare (p : Word × Word × Word) : Nat × Option ScanValue :=
  match readUnary p.2.1 with
  | none => (0, none)
  | some (n, header) => (n, some (false, p.1, header, p.2.2))

private theorem prepare_time : polyTime inputWord (CountedWordLoop.encodeWith scanEnc) prepare := by
  let args := productWord id id
  let left := productWord id id
  let readEnc := productWord unary id
  have hread : polyTime id (resultWord readEnc) readUnary := by
    refine reencode (id : Word → Word) (fun _ => rfl) ?_ ScalarClosure.readUnary_time
    intro w
    change resultWord readEnc (readUnary w) = ScalarClosure.unarySplitWord (readUnary w)
    cases he : readUnary w with
    | none => rfl
    | some p => rcases p with ⟨n, rest⟩; rfl
  have hm := second_time (id : Word → Word) args
  have header := polyTime_comp hm (first_time (id : Word → Word) (id : Word → Word))
  have vector := polyTime_comp hm (second_time (id : Word → Word) (id : Word → Word))
  have kernel := withLeft_time (pair_time (first_time (id : Word → Word) args) vector)
    (polyTime_comp header hread)
  let prepEnc := productWord left readEnc
  have row := first_time left readEnc
  have cell := second_time left readEnc
  have hd := polyTime_comp cell (second_time (unary : Nat → Word) (id : Word → Word))
  have hn := polyTime_comp cell (first_time (unary : Nat → Word) (id : Word → Word))
  have hp := polyTime_comp row (first_time (id : Word → Word) (id : Word → Word))
  have hx := polyTime_comp row (second_time (id : Word → Word) (id : Word → Word))
  have st := pair_time (constant_time prepEnc decisionBit false)
    (pair_time hp (pair_time hd hx))
  have body : polyTime prepEnc id
      (fun p : (Word × Word) × (Nat × Word) =>
        unary p.2.1 ++ scanEnc (some (false, p.1.1, p.2.2, p.1.2))) :=
    append_time (encode_value_time hn) (encode_value_time (some_time st))
  have halted := polyTime_comp (polyTime_comp kernel (RetainedPair.runOptional body))
    (ControlSummary.replyOr_polyTime (unary 0))
  apply reencode (id : Word × Word × Word → Word × Word × Word) (fun _ => rfl) ?_ halted
  intro p
  cases h : readUnary p.2.1 <;>
    simp [prepare, CountedWordLoop.encodeWith, ControlSummary.replyOr, h, Function.comp_def,
      scanEnc, resultWord, valueEnc, productWord]

private def finish (s : Option ScanValue) : Option (Word × Word) :=
  s.bind fun r => if r.1 then some r.2.2 else none

private theorem finish_time : polyTime scanEnc optionalPair finish := by
  let memoryEnc := productWord id (productWord id id)
  have terminal : polyTime valueEnc decisionBit (Prod.fst : ScanValue → Bool) :=
    first_time decisionBit memoryEnc
  have pair : polyTime valueEnc (productWord id id) (fun p : ScanValue => p.2.2) :=
    polyTime_comp (second_time decisionBit memoryEnc) (second_time (id : Word → Word) (productWord id id))
  have h := composeOption_time (MoveHits.choose_time terminal (some_time pair)
    (constant_time valueEnc (resultWord (productWord id id)) none))
  rw [resultPair_eq] at h
  exact h

/-- Recover the dimension and contiguous encoded scalar block for the selected
prime by traversing the supplied header and anchor together. -/
def get (p : Word × Word × Word) : Option (Word × Word) :=
  let (n, state) := prepare p
  finish (advanceOpt^[n] state)

theorem get_time : polyTime inputWord optionalPair get := by
  exact polyTime_comp (polyTime_comp prepare_time iterate_time) finish_time


/-- A single prime block in the ordinary vector codec. -/
def vectorBlock {P : PrimeSpace} (v : P.Point) (p : P.primes) : Word :=
  (List.finRange (P.dimension p)).flatMap fun i => unary (v p i).val

private def headerBlock {P : PrimeSpace} (p : P.primes) : Word :=
  unary p.val ++ unary (P.dimension p)

private theorem splitVectorBlock {P : PrimeSpace} (v : P.Point) (p : P.primes) (tail : Word) :
    Entry.splitPoint (unary (P.dimension p)) (vectorBlock v p ++ tail) =
      some (vectorBlock v p, tail) := by
  let ns := (List.finRange (P.dimension p)).map (fun i => (v p i).val)
  have size : ns.length = P.dimension p := by simp [ns]
  have block : ns.flatMap unary = vectorBlock v p := by
    simp [ns, vectorBlock, List.flatMap_map]
  have hn : readUnary (unary (P.dimension p)) = some (P.dimension p, []) := by
    simpa only [List.append_nil] using readUnary_encode (P.dimension p) []
  have base := Entry.split_fields ns tail
  rw [size, block] at base
  simpa [Entry.splitPoint, DomainHeader.unaryPrefix, hn, UnaryFields.splitInput,
    AffineRecoveryWordsSpec.UnaryFields.splitInput, readUnary_encode] using base

private theorem cut_encode {P : PrimeSpace} (v : P.Point) (p : P.primes) (ps : List P.primes) :
    cut (headerBlock p ++ ps.flatMap headerBlock, vectorBlock v p ++ ps.flatMap (vectorBlock v)) =
      some ((unary p.val, unary (P.dimension p)),
        vectorBlock v p,
        (ps.flatMap headerBlock, ps.flatMap (vectorBlock v))) := by
  simp [cut, splitHeader, headerBlock, List.append_assoc, splitVectorBlock]

private theorem advance_encode {P : PrimeSpace} (v : P.Point) (p key : P.primes)
    (ps : List P.primes) :
    advanceOpt (some (false, unary key.val, (p :: ps).flatMap headerBlock,
      (p :: ps).flatMap (vectorBlock v))) =
      if p = key then some (true, unary key.val, unary (P.dimension p), vectorBlock v p)
      else some (false, unary key.val, ps.flatMap headerBlock, ps.flatMap (vectorBlock v)) := by
  have huv : (unary p.val == unary key.val) = decide (p = key) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have hn := congrArg List.length h
      exact Subtype.ext (by simpa [unary] using hn)
    · rintro rfl
      rfl
  simp only [advanceOpt, advance, Option.bind_some, List.flatMap_cons, Bool.false_eq_true,
    ite_false, cut_encode, Option.map_some, huv, decide_eq_true_eq]
  split <;> rfl

private theorem scan_encode {P : PrimeSpace} (v : P.Point) (key : P.primes)
    (ps : List P.primes) (mem : key ∈ ps) :
    finish (advanceOpt^[ps.length]
      (some (false, unary key.val, ps.flatMap headerBlock, ps.flatMap (vectorBlock v)))) =
      some (unary (P.dimension key), vectorBlock v key) := by
  induction ps with
  | nil => simp at mem
  | cons p ps ih =>
    rw [List.length_cons, Function.iterate_succ_apply, advance_encode]
    by_cases eq : p = key
    · subst p
      simp only [ite_true]
      let saved : Option ScanValue := some (true, unary key.val, unary (P.dimension key), vectorBlock v key)
      have stable : advanceOpt saved = saved := rfl
      rw [show some (true, unary key.val, unary (P.dimension key), vectorBlock v key) = saved from rfl,
        Function.iterate_fixed stable]
      rfl
    · have remain : key ∈ ps := by simpa [Ne.symm eq] using mem
      simpa [eq] using ih remain

theorem get_encode {P : PrimeSpace} (v : P.Point) (p : P.primes) :
    get (unary p.val, encodeSpace P, encodeVector v) =
      some (unary (P.dimension p), vectorBlock v p) := by
  let ps := (Finset.univ : Finset P.primes).sort
  have mem : p ∈ ps := by simp [ps]
  change (let (n, s) := prepare (unary p.val, unary ps.length ++ ps.flatMap headerBlock,
        ps.flatMap (vectorBlock v)); finish (advanceOpt^[n] s)) = _
  simp only [prepare, readUnary_encode]
  exact scan_encode v p ps mem

end TopicsUA.CSP.Runtime.AffineRecoveryWords.AnchorBlock

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

open Affine AffineRecoveryWordsSpec
open FieldArithmeticSpec (encodeList encodeSpace encodeVector)
open TimeModelSpec (Word pairWords)
open AffineRecoveryMoveWordsSpec (RecordWidths)
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

private theorem encoded_mem_le {α : Type} (enc : α → Word) (xs : List α) (x : α)
    (mem : x ∈ xs) : (enc x).length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    rw [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.mp mem with h | h
    · rw [h]
      omega
    · have hh := ih h
      omega

/-- Replaying moves may allocate the complete counted record list. Its width
and the individual record sizes are polynomial in the original linked input,
since the selected anchor is an occurrence of a supplied seed. -/
theorem transientMoves_bound (widths : RecordWidths) (m : Nat) (hm : 3 ≤ m) :
    ∃ bound : Polynomial Nat,
      ∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ points : List P.Point,
      ∀ t ∈ points,
        (AffineRecoveryMoveWordsSpec.records t).length ≤ bound.eval (linkedBatchInput P points).length ∧
        (∀ w ∈ AffineRecoveryMoveWordsSpec.records t,
          w.length ≤ bound.eval (linkedBatchInput P points).length) ∧
        (AffineRecoveryMoveWordsSpec.encodeMoves t).length ≤
          bound.eval (linkedBatchInput P points).length := by
  obtain ⟨bound, hbound⟩ := widths m hm
  refine ⟨bound, ?_⟩
  intro P valid points t mem
  have pointsLen := encoded_mem_le (fun x : P.Point => encodeVector x) points t mem
  have hinput : (AffineRecoveryMoveWordsSpec.input t).length ≤ (linkedBatchInput P points).length := by
    simp only [AffineRecoveryMoveWordsSpec.input, linkedBatchInput, encodeSeedBatch,
      encodeList, TopicsUA.CSP.pairWords_length, List.length_append, List.length_cons]
    omega
  have hmono := FrameWordScans.polynomial_eval_mono bound hinput
  exact ⟨(hbound P valid t).1.trans hmono,
    fun w hw => ((hbound P valid t).2.1 w hw).trans hmono,
    (hbound P valid t).2.2.trans hmono⟩

theorem anchor_mem_points {P : PrimeSpace} (points : List P.Point) (replies : Word) (t : P.Point)
    (found : (keptReplies false replies points).head? = some t) : t ∈ points := by
  have chosen : t ∈ keptReplies false replies points := List.mem_of_head? found
  unfold keptReplies at chosen
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp chosen
  have pair := List.mem_of_mem_filter hx
  cases x with
  | mk bit pt => exact (List.of_mem_zip pair).2

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords
namespace LinkedField

open AffineRecoveryWordsSpec (Port portWord tagOption)
open FieldArithmeticSpec (FieldOp Request)
open TimeModelSpec (Word unary readUnary separatePair pairWords polyTime optionalPair)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private TableReplyParts.prependTime TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- The request uses the new scalar as its first operand and the anchor
scalar as its second operand. The three supplied fields are unary. -/
def subRequest (fields : Word × Word × Word) : Word :=
  unary 0 ++ fields.1 ++ unary (FieldOp.sub.code) ++ fields.2.2 ++ fields.2.1

/-- Construct the inverse request using the actual subtraction payload. -/
def invRequest (fields : Word × Word) : Word :=
  unary 0 ++ fields.1 ++ unary (FieldOp.inv.code) ++ fields.2 ++ unary 0

def subInput (fields : Word × Word × Word) : Word :=
  separatePair (fields.1, separatePair fields.2)

private theorem id_time : polyTime (id : Word → Word) id id :=
  ⟨Turing.idComputableInPolyTime id, ⟨fun _ => Bool.fintype⟩⟩

private theorem append_time {α : Type} {encode : α → Word} {f g : α → Word}
    (hf : polyTime encode id f) (hg : polyTime encode id g) :
    polyTime encode id (fun x => f x ++ g x) :=
  polyTime_comp (RetainedPair.fanout hf hg) RetainedPair.concatTime

private theorem prepend_time {α : Type} {encode : α → Word} {f : α → Word}
    (hf : polyTime encode id f) (pre : Word) :
    polyTime encode id (fun x => pre ++ f x) :=
  polyTime_comp hf (TableReplyParts.prependTime pre)

theorem subRequest_time : polyTime subInput id subRequest := by
  have first : polyTime subInput id (fun p => p.1) :=
    ScopeMask.pairFirst id separatePair
  have rest : polyTime subInput separatePair (fun p => p.2) :=
    ScopeMask.pairSecond id separatePair
  have old : polyTime subInput id (fun p => p.2.1) :=
    polyTime_comp rest (ScopeMask.pairFirst id id)
  have new : polyTime subInput id (fun p => p.2.2) :=
    polyTime_comp rest RetainedPair.secondTime
  refine RetainedPair.reencode (id : Word × Word × Word → Word × Word × Word) (fun _ => rfl) ?_
    (prepend_time (append_time first (prepend_time (append_time new old)
      (unary FieldOp.sub.code))) (unary 0))
  intro x
  simp [subRequest, List.append_assoc]

theorem invRequest_time : polyTime separatePair id invRequest := by
  have first := ScopeMask.pairFirst (id : Word → Word) (id : Word → Word)
  have last : polyTime (id : Word → Word) id (fun w => w ++ unary 0) := by
    have hconstant : polyTime (id : Word → Word) id (fun _ => unary 0) :=
      TableReplyParts.constantTime _
    exact append_time id_time hconstant
  have right := polyTime_comp RetainedPair.secondTime last
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (prepend_time (append_time first (prepend_time right (unary FieldOp.inv.code))) (unary 0))
  intro x
  simp [invRequest, List.append_assoc]

@[simp] theorem subRequest_encode (p : Nat) (hp : p.Prime) (a t : ZMod p) :
    subRequest (unary p, unary t.val, unary a.val) =
      (Request.field p hp .sub a t).encode := rfl

@[simp] theorem invRequest_encode (p : Nat) (hp : p.Prime) (a : ZMod p) :
    invRequest (unary p, unary a.val) = (Request.field p hp .inv a 0).encode := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  simp [invRequest, Request.encode]

private def successfulPayloads (m : Nat) : List (Word × Word) :=
  (List.range m).flatMap fun p =>
    (List.range p).map fun a => (unary p ++ true :: unary a, unary a)

/-- Validate the exact success tag and in-range unary payload for the
selected prime. Empty output denotes a malformed scalar reply. -/
def resultPayload (m : Nat) (fields : Word × Word) : Word :=
  FieldArithmetic.lookupWord (successfulPayloads m) (fields.1 ++ fields.2)

theorem resultPayload_time (m : Nat) : polyTime separatePair id (resultPayload m) :=
  polyTime_comp RetainedPair.concatTime (FieldArithmetic.lookupWord_polyTime _)

private theorem payload_key_injective {p q a b : Nat}
    (h : unary p ++ true :: unary a = unary q ++ true :: unary b) : p = q ∧ a = b := by
  have hn := congrArg readUnary h
  rw [readUnary_encode, readUnary_encode] at hn
  have hpair := Option.some.inj hn
  have ha := congrArg (fun w : Nat × Word => w.2.length) hpair
  simp [unary] at ha
  exact ⟨congrArg Prod.fst hpair, ha⟩

theorem resultPayload_encode {m p a : Nat} (hp : p < m) (ha : a < p) :
    resultPayload m (unary p, true :: unary a) = unary a := by
  let rows := successfulPayloads m
  let key := unary p ++ true :: unary a
  have hmem : (key, unary a) ∈ rows := by
    apply List.mem_flatMap.mpr
    refine ⟨p, List.mem_range.mpr hp, List.mem_map.mpr ?_⟩
    exact ⟨a, List.mem_range.mpr ha, rfl⟩
  change FieldArithmetic.lookupWord rows key = unary a
  unfold FieldArithmetic.lookupWord
  cases found : rows.find? (fun row => row.1 == key) with
  | none =>
    exact False.elim (List.find?_eq_none.mp found _ hmem (beq_self_eq_true _))
  | some row =>
    have present := List.mem_of_find?_eq_some found
    change row ∈ successfulPayloads m at present
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp present
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hq
    have same := beq_iff_eq.mp
      (List.find?_some (p := fun (row : Word × Word) => row.1 == key) found)
    exact congrArg unary (payload_key_injective same).2

private theorem parseResult_shape {p : Nat} {reply : Word} {value : ZMod p}
    (parsed : Recovery.readScalarResult p reply = some value) :
    ∃ a : Nat, a < p ∧ reply = true :: unary a ∧ value = (a : ZMod p) := by
  cases reply with
  | nil => simp [Recovery.readScalarResult] at parsed
  | cons bit bits =>
    cases bit with
    | false => simp [Recovery.readScalarResult] at parsed
    | true =>
      cases h : readUnary bits with
      | none => simp [Recovery.readScalarResult, h] at parsed
      | some pair =>
        rcases pair with ⟨a, tail⟩
        cases tail with
        | cons c cs => simp [Recovery.readScalarResult, h] at parsed
        | nil =>
          by_cases ha : a < p
          · refine ⟨a, ha, ?_, ?_⟩
            · simp only [List.cons.injEq, true_and]
              simpa using readUnary_exact.mp h
            · simpa [Recovery.readScalarResult, h, ha] using parsed.symm
          · simp [Recovery.readScalarResult, h, ha] at parsed

theorem resultPayload_of_parsed {m p : Nat} (hp : p.Prime) (limit : p < m)
    {word : Word} {value : ZMod p} (h : Recovery.readScalarResult p word = some value) :
    resultPayload m (unary p, word) = unary value.val := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨a, ha, rfl, rfl⟩ := parseResult_shape h
  rw [resultPayload_encode limit ha, ZMod.val_natCast, Nat.mod_eq_of_lt ha]

theorem resultWidth_of_parsed {m p : Nat} (limit : p < m)
    {word : Word} {value : ZMod p} (h : Recovery.readScalarResult p word = some value) :
    word.length ≤ m + 1 := by
  obtain ⟨a, ha, rfl, _⟩ := parseResult_shape h
  simp [unary]
  omega

theorem resultPayload_length (m : Nat) (fields : Word × Word) :
    (resultPayload m fields).length ≤ m := by
  unfold resultPayload FieldArithmetic.lookupWord
  cases present : (successfulPayloads m).find? (fun r => r.1 == fields.1 ++ fields.2) with
  | none => simp
  | some row =>
    simp only [Option.elim_some]
    have h := List.mem_of_find?_eq_some present
    change row ∈ successfulPayloads m at h
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp h
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    rw [List.mem_range] at hp ha
    simp [unary]
    omega

end LinkedField
end TopicsUA.CSP.Runtime.AffineRecoveryWords

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

open AffineRecoveryWordsSpec (tagOption)
open TimeModelSpec (Word unary readUnary separatePair pairWords polyTime optionalPair)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private ProjectionFields.productWord ProjectionFields.resultWord
  ProjectionFields.resultPair_eq ProjectionFields.first_time ProjectionFields.second_time
  ProjectionFields.pair_time ProjectionFields.append_time ProjectionFields.id_time
  ProjectionFields.composeOption_time ProjectionFields.withLeft_time ProjectionFields.unaryRead_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open ProjectionFields
open private TableReplyParts.prependTime TableReplyParts.constantTime from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem emptyMarker_time :
    polyTime (id : Word → Word) id (fun w => if w = [] then [true] else []) := by
  refine RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_
    (FieldArithmetic.lookupWord_polyTime [([], [true])])
  intro w
  cases w <;> simp [FieldArithmetic.lookupWord]

private theorem emptyAt_time {α : Type} {ea : α → Word} {w : α → Word}
    (h : polyTime ea id w) :
    polyTime ea id (fun x => if w x = [] then [true] else []) :=
  polyTime_comp h emptyMarker_time

/-- Select paths using a checked test that emits one success bit or the empty word. -/
theorem branch_time {α β : Type} {ea : α → Word} {eb : β → Word}
    {test : α → Prop} [DecidablePred test] {f g : α → β}
    (ht : polyTime ea id (fun x => if test x then [true] else []))
    (hf : polyTime ea eb f) (hg : polyTime ea eb g) :
    polyTime ea eb (fun x => if test x then f x else g x) := by
  have first := polyTime_comp (RetainedPair.fanout hf ht) RetainedPair.selectPayloadTime
  have second := polyTime_comp (RetainedPair.fanout hg (polyTime_comp ht emptyMarker_time))
    RetainedPair.selectPayloadTime
  refine RetainedPair.reencode (id : α → α) (fun _ => rfl) ?_ (ProjectionFields.append_time first second)
  intro x
  by_cases h : test x <;> simp [RetainedPair.selectPayload, h]

private theorem optionalSome_time {α β : Type} {ea : α → Word} {eb : β → Word}
    {f : α → β} (h : polyTime ea eb f) :
    polyTime ea (ProjectionFields.resultWord eb) (fun x => some (f x)) := by
  have prefixOne : polyTime eb (fun b => true :: eb b) (id : β → β) :=
    RetainedPair.reencode eb (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true])
  exact RetainedPair.reencode (id : α → α) (fun _ => rfl) (fun _ => rfl)
    (polyTime_comp h prefixOne)

private theorem constant_time {α β : Type} (ea : α → Word) (eb : β → Word) (b : β) :
    polyTime ea eb (fun _ => b) :=
  RetainedPair.reencode ea (fun _ => rfl) (fun _ => rfl) (TableReplyParts.constantTime (eb b))

private theorem readField_time :
    polyTime id (ProjectionFields.resultWord (ProjectionFields.productWord id id)) ReplyStorage.readFieldReply := by
  rw [ProjectionFields.resultPair_eq]
  exact ReplyStorage.readFieldReply_time

/-- Consume one saved field reply and retain the normalized successful payload
and the rest of the mixed history. -/
def takeResult (m : Nat) (fields : Word × Word) : Option (Word × Word) := do
  let (reply, rest) ← ReplyStorage.readFieldReply fields.2
  let result := resultPayload m (fields.1, reply)
  if result = [] then none else some (result, rest)

private def resultRecord (m : Nat) (raw : Word × (Word × Word)) :
    Option (Word × Word) :=
  let value := resultPayload m (raw.1, raw.2.1)
  if value = [] then none else some (value, raw.2.2)

private theorem resultRecord_time (m : Nat) :
    polyTime (ProjectionFields.productWord id (ProjectionFields.productWord id id)) (ProjectionFields.resultWord (ProjectionFields.productWord id id))
      (resultRecord m) := by
  have hrest := ProjectionFields.second_time (id : Word → Word) (ProjectionFields.productWord id id)
  have hval := polyTime_comp (ProjectionFields.pair_time (ProjectionFields.first_time id (ProjectionFields.productWord id id))
    (polyTime_comp hrest (ProjectionFields.first_time id id))) (resultPayload_time m)
  exact branch_time (emptyAt_time hval) (constant_time _ _ none)
    (optionalSome_time (ProjectionFields.pair_time hval (polyTime_comp hrest (ProjectionFields.second_time id id))))

theorem takeResult_time (m : Nat) :
    polyTime separatePair optionalPair (takeResult m) := by
  rw [← ProjectionFields.resultPair_eq]
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp (ProjectionFields.withLeft_time (ProjectionFields.first_time id id)
      (polyTime_comp (ProjectionFields.second_time id id) readField_time))
      (ProjectionFields.composeOption_time (resultRecord_time m)))
  intro p
  cases h : ReplyStorage.readFieldReply p.2 <;> simp [takeResult, resultRecord, h]

private def request (w : Word) : Option (Word × Word) := some (false :: w, [])

private def advance (p : Word × Word) : Option (Word × Word) := some (true :: p.1, p.2)

private theorem request_time : polyTime id (ProjectionFields.resultWord (ProjectionFields.productWord id id)) request :=
  optionalSome_time (ProjectionFields.pair_time (TableReplyParts.prependTime [false]) (constant_time id id []))

private theorem advance_time : polyTime separatePair (ProjectionFields.resultWord (ProjectionFields.productWord id id)) advance :=
  optionalSome_time (ProjectionFields.pair_time (polyTime_comp (ProjectionFields.first_time id id) (TableReplyParts.prependTime [true]))
    (ProjectionFields.second_time id id))

private def inverseCell (m : Nat) (p : Word × (Word × Word)) : Option (Word × Word) :=
  if p.2.2 = [] then request (invRequest (p.1, p.2.1))
  else (takeResult m (p.1, p.2.2)).bind advance

private theorem inverseCell_time (m : Nat) :
    polyTime (ProjectionFields.productWord id (ProjectionFields.productWord id id)) (ProjectionFields.resultWord (ProjectionFields.productWord id id))
      (inverseCell m) := by
  have hprime := ProjectionFields.first_time id (ProjectionFields.productWord id id)
  have hrest := ProjectionFields.second_time (id : Word → Word) (ProjectionFields.productWord id id)
  have hfields := polyTime_comp hrest (ProjectionFields.second_time id id)
  have hinv := polyTime_comp (ProjectionFields.pair_time hprime (polyTime_comp hrest (ProjectionFields.first_time id id)))
    invRequest_time
  have hval := polyTime_comp (ProjectionFields.pair_time hprime hfields) (takeResult_time m)
  rw [← ProjectionFields.resultPair_eq] at hval
  have hrequest := polyTime_comp hinv request_time
  have hcontinue := polyTime_comp hval (ProjectionFields.composeOption_time advance_time)
  exact branch_time (emptyAt_time hfields) hrequest hcontinue

private def subtraction (p : Word × Word) : Option Word :=
  (readUnary p.2).map fun (old, new) => subRequest (p.1, unary old, new)

private theorem subtraction_time :
    polyTime separatePair tagOption subtraction := by
  have hparse := ProjectionFields.withLeft_time (ProjectionFields.first_time id id)
    (polyTime_comp (ProjectionFields.second_time id id) ProjectionFields.unaryRead_time)
  have enc : polyTime (ProjectionFields.productWord (id : Word → Word) (ProjectionFields.productWord unary id)) id
      (fun p : Word × (Nat × Word) => subRequest (p.1, unary p.2.1, p.2.2)) :=
    RetainedPair.reencode (fun p : Word × (Nat × Word) => (p.1, unary p.2.1, p.2.2))
      (fun _ => rfl) (fun _ => rfl) subRequest_time
  refine RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_
    (polyTime_comp hparse (RetainedPair.mapOptionalTime enc))
  intro p
  cases h : readUnary p.2 <;> simp [subtraction, tagOption, h]

/-- A cell yields a request tagged false or an accepted coefficient tagged
true. The empty move operands represent a coordinate with no hit. -/
def replayCell (m : Nat) (p : Word × Word × Word) : Option (Word × Word) :=
  if p.2.1 = [] then advance (unary 0, p.2.2)
  else if p.2.2 = [] then (subtraction (p.1, p.2.1)).bind request
  else ((takeResult m (p.1, p.2.2)).map (Prod.mk p.1)).bind (inverseCell m)

theorem replayCell_time (m : Nat) : polyTime subInput optionalPair (replayCell m) := by
  have hprime := ProjectionFields.first_time id (ProjectionFields.productWord id id)
  have hrest := ProjectionFields.second_time (id : Word → Word) (ProjectionFields.productWord id id)
  have hhit := polyTime_comp hrest (ProjectionFields.first_time id id)
  have hfields := polyTime_comp hrest (ProjectionFields.second_time id id)
  have hrequested := polyTime_comp (polyTime_comp (ProjectionFields.pair_time hprime hhit) subtraction_time)
    (ProjectionFields.composeOption_time request_time)
  have hresult := polyTime_comp (ProjectionFields.pair_time hprime hfields) (takeResult_time m)
  rw [← ProjectionFields.resultPair_eq] at hresult
  have hresume := polyTime_comp (ProjectionFields.withLeft_time hprime hresult)
    (ProjectionFields.composeOption_time (inverseCell_time m))
  have hzero := polyTime_comp (ProjectionFields.pair_time (constant_time _ id (unary 0)) hfields) advance_time
  rw [← ProjectionFields.resultPair_eq]
  exact branch_time (emptyAt_time hhit) hzero
    (branch_time (emptyAt_time hfields) hrequested hresume)

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

open Affine AffineRecoveryWordsSpec
open TimeModelSpec (Word unary)
open FieldArithmeticSpec (FieldOp)
open Recovery (LinkedReply encodeLinkedReply readScalarResult followLinkedAudit linkedAuditSaved
  linkedAuditPort)

/-- Replay one coefficient's observed field results. A pending action carries
its exact request; a completed coefficient carries its unary value and the
unread suffix of field replies. -/
def fieldCoordinate (m : Nat) (prime : Word) (operands : Option (Word × Word))
    (fields : Word) : Option (Sum Word (Word × Word)) :=
  match operands with
  | none => some (.inr (unary 0, fields))
  | some (old, new) =>
    if fields.isEmpty then some (.inl (subRequest (prime, old, new))) else do
      let (word, rest) ← ReplyStorage.readFieldReply fields
      let payload := resultPayload m (prime, word)
      if payload.isEmpty then none
      else if rest.isEmpty then some (.inl (invRequest (prime, payload))) else do
        let (word, rest) ← ReplyStorage.readFieldReply rest
        let payload := resultPayload m (prime, word)
        if payload.isEmpty then none else some (.inr (payload, rest))

/-- Pure word model for the field phase. The left branch requests a scalar
operation; the right branch contains the finished coefficient block. -/
def replayCoefficients (m : Nat) (prime : Word) :
    List (Option (Word × Word)) → Word → Word → Option (Sum Word Word)
  | [], fields, acc => if fields.isEmpty then some (.inr acc) else none
  | operands :: slots, fields, acc => do
    let action ← fieldCoordinate m prime operands fields
    match action with
    | .inl request => some (.inl request)
    | .inr (coefficient, rest) => replayCoefficients m prime slots rest (acc ++ coefficient)

def coefficientAudit {p : Nat} (hp : p.Prime) (operands : Option (ZMod p × ZMod p))
    (next : ZMod p → AuditSchedule) : AuditSchedule :=
  match operands with
  | none => next 0
  | some (old, new) =>
    .scalar p hp .sub new old (fun difference => .scalar p hp .inv difference 0 next)

def coefficientBlock {p n : Nat} (cs : Fin n → ZMod p) : Word :=
  (List.finRange n).flatMap (fun i => unary (cs i).val)

def coefficientOperands {p n : Nat} (operands : Fin n → Option (ZMod p × ZMod p)) :
    List (Option (Word × Word)) :=
  (List.finRange n).map fun i =>
    (operands i).map fun (a, b) => (unary a.val, unary b.val)

def fieldHistory (fields : List Word) : Word :=
  (fields.map LinkedReply.field).flatMap encodeLinkedReply

@[local simp] private theorem fieldHistory_cons (word : Word) (fields : List Word) :
    fieldHistory (word :: fields) = encodeLinkedReply (.field word) ++ fieldHistory fields := rfl

@[local simp] private theorem fieldHistory_cons_notEmpty (word : Word) (fields : List Word) :
    (fieldHistory (word :: fields)).isEmpty = false := rfl

@[local simp] private theorem coefficientBlock_cons {p n : Nat} (v : ZMod p)
    (rest : Fin n → ZMod p) :
    coefficientBlock (Fin.cons v rest) = unary v.val ++ coefficientBlock rest := by
  simp [coefficientBlock, List.finRange_succ, List.flatMap_map]

private theorem coefficientOperands_cons {p n : Nat}
    (operands : Fin (n + 1) → Option (ZMod p × ZMod p)) :
    coefficientOperands operands = ((operands 0).map (fun (a, b) => (unary a.val, unary b.val))) ::
      coefficientOperands (fun i => operands i.succ) := by
  simp [coefficientOperands, List.finRange_succ]

def fieldPort (finish : Word → Word) (saved : Word) : Sum Word Word → Port
  | .inl request => .scalar request saved
  | .inr coefficients => .done (finish coefficients)

theorem replayCoefficients_agrees {m p : Nat} (hp : p.Prime) (limit : p < m) (n : Nat)
    (operands : Fin n → Option (ZMod p × ZMod p)) (finish : Word → Word) (acc : Word)
    (fields : List Word) (entry : Word) (history : List LinkedReply) (stage : AuditSchedule)
    (reached : followLinkedAudit
      (auditVector n (fun i => coefficientAudit hp (operands i))
        (fun cs => .done (finish (acc ++ coefficientBlock cs))))
      (fields.map LinkedReply.field) = some stage) :
    (replayCoefficients m (unary p) (coefficientOperands operands) (fieldHistory fields) acc).map
        (fieldPort finish (linkedAuditSaved entry history)) =
      some (linkedAuditPort entry history stage) := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  induction n generalizing fields acc with
  | zero =>
    cases fields with
    | nil =>
      simp only [auditVector, List.map_nil, followLinkedAudit, Option.some.injEq] at reached
      rw [← reached]
      simp [coefficientOperands, fieldHistory, replayCoefficients, coefficientBlock, fieldPort,
        linkedAuditPort]
    | cons reply rest => simp [auditVector, followLinkedAudit] at reached
  | succ n ih =>
    rw [coefficientOperands_cons]
    simp only [auditVector] at reached
    cases op : operands 0 with
    | none =>
      simp only [coefficientAudit, op, coefficientBlock_cons, ZMod.val_zero,
        ← List.append_assoc] at reached
      simp only [Option.map_none, replayCoefficients, fieldCoordinate]
      exact ih (fun i => operands i.succ) (acc ++ unary 0) fields reached
    | some operands₀ =>
      obtain ⟨old, new⟩ := operands₀
      simp only [coefficientAudit, op] at reached
      simp only [Option.map_some, replayCoefficients]
      cases fields with
      | nil =>
        simp only [List.map_nil, followLinkedAudit, Option.some.injEq] at reached
        rw [← reached]
        simp [fieldHistory, fieldCoordinate, fieldPort, linkedAuditPort, subRequest_encode p hp]
      | cons diff fields =>
        simp only [List.map_cons, followLinkedAudit] at reached
        cases parsed : readScalarResult p diff with
        | none => simp [parsed] at reached
        | some v =>
          simp only [parsed] at reached
          have payload := resultPayload_of_parsed hp limit parsed
          have hd := ReplyStorage.readFieldReply_encode diff (fieldHistory fields)
          have whole (x : ZMod p) : (unary x.val).isEmpty = false := by simp [unary]
          have de : (encodeLinkedReply (.field diff) ++ fieldHistory fields).isEmpty = false := rfl
          simp only [fieldCoordinate, fieldHistory_cons, de, Bool.false_eq_true, ite_false, hd,
            Option.bind_eq_bind, Option.bind_some, payload, whole]
          cases fields with
          | nil =>
            simp only [List.map_nil, followLinkedAudit, Option.some.injEq] at reached
            rw [← reached]
            simp [fieldHistory, fieldPort, linkedAuditPort, invRequest_encode p hp v]
          | cons inverse fields =>
            simp only [List.map_cons, followLinkedAudit] at reached
            cases parsedInv : readScalarResult p inverse with
            | none => simp [parsedInv] at reached
            | some coefficient =>
              simp only [parsedInv, coefficientBlock_cons, ← List.append_assoc] at reached
              have value := resultPayload_of_parsed hp limit parsedInv
              have hi := ReplyStorage.readFieldReply_encode inverse (fieldHistory fields)
              have ie : (encodeLinkedReply (.field inverse) ++ fieldHistory fields).isEmpty = false := rfl
              simp only [fieldHistory_cons, ie, Bool.false_eq_true, ite_false, hi,
                Option.bind_some, value, whole]
              exact ih (fun i => operands i.succ) (acc ++ unary coefficient.val) fields reached

theorem auditReadEquation_cons {P : PrimeSpace} (anchor : P.Point)
    (hit : P.Coordinate × P.Point) (rest : List (P.Coordinate × P.Point))
    (finish : MembershipQuerySpec.Result P → AuditSchedule) :
    let p := hit.1.1
    auditReadEquation anchor (hit :: rest) finish =
      auditVector (P.dimension p) (fun i =>
        coefficientAudit (P.isPrime p.val p.property)
          (((hit :: rest).find? (fun entry => decide (entry.1 = ⟨p, i⟩))).map fun entry =>
            (anchor p i, entry.2 p i)))
        (fun cs => finish (some ⟨p, cs, anchor p⟩)) := by
  dsimp only
  simp only [auditReadEquation]
  congr 1
  funext i next
  unfold coefficientAudit
  generalize ((hit :: rest).find? (fun entry => decide (entry.1 = ⟨hit.1.1, i⟩))) = selected
  cases selected <;> rfl

/-- Replay a nonempty successful move list with the block and anchor chosen
by the reference first-hit rule. -/
theorem replayAuditReadEquation_agrees {m : Nat} {P : PrimeSpace}
    (hm : 3 ≤ m) (valid : BasicSpec.validArity P m) (anchor : P.Point)
    (hit : P.Coordinate × P.Point) (hits : List (P.Coordinate × P.Point))
    (fields : List Word) (entry : Word) (history : List LinkedReply) (stage : AuditSchedule)
    (reached : followLinkedAudit
      (auditReadEquation anchor (hit :: hits) (fun e => .done (encodeRecovery e)))
      (fields.map LinkedReply.field) = some stage) :
    let p := hit.1.1
    let operands (i : Fin (P.dimension p)) :=
      ((hit :: hits).find? (fun entry => decide (entry.1 = ⟨p, i⟩))).map fun entry =>
        (anchor p i, entry.2 p i)
    let finish (coefficients : Word) :=
      true :: (unary p.val ++ coefficients ++ coefficientBlock (anchor p))
    (replayCoefficients m (unary p.val) (coefficientOperands operands) (fieldHistory fields) []).map
        (fieldPort finish (linkedAuditSaved entry history)) =
      some (linkedAuditPort entry history stage) := by
  intro p operands finish
  have hpos : 0 < P.dimension p := Nat.zero_lt_of_lt hit.1.2.isLt
  have hdiv := valid.2 p (Nat.ne_of_gt hpos)
  have hlt : p.val < m := by
    have hle := Nat.le_of_dvd (by omega : 0 < m - 1) hdiv
    omega
  rw [auditReadEquation_cons] at reached
  apply replayCoefficients_agrees (P.isPrime p.val p.property) hlt
  exact reached

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.ReplyStorage

open TimeModelSpec (Word)

theorem readFieldReply_length {input reply tail : Word}
    (h : readFieldReply input = some (reply, tail)) : tail.length ≤ input.length := by
  obtain ⟨parsed, hprefix, hpair⟩ :=
    Option.bind_eq_some_iff.mp (show readTaggedPair true input = some (reply, tail) from h)
  rw [(stripWirePrefix_exact [true] input parsed).mp hprefix,
    ((TopicsUA.CSP.unpairWords_exact parsed reply tail).mp hpair).symm]
  simp only [List.singleton_append, List.length_cons, TopicsUA.CSP.pairWords_length]
  omega

end TopicsUA.CSP.Runtime.AffineRecoveryWords.ReplyStorage

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

open TimeModelSpec (Word unary readUnary)
open private readUnary_encode readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private def encodeAction : Sum Word (Word × Word) → Word × Word
  | .inl req => (false :: req, [])
  | .inr (coefficient, tail) => (true :: coefficient, tail)

theorem replayCell_eq_fieldCoordinate (m : Nat) (prime : Word)
    (operands : Option (Nat × Word)) (fields : Word) :
    replayCell m (prime, (operands.map (fun (old, new) => unary old ++ new)).getD [], fields) =
      (fieldCoordinate m prime (operands.map (fun (old, new) => (unary old, new))) fields).map
        encodeAction := by
  cases operands with
  | none => simp [replayCell, fieldCoordinate, advance, encodeAction]
  | some args =>
    obtain ⟨old, new⟩ := args
    have nonempty : unary old ++ new ≠ [] := by simp [unary]
    cases fields with
    | nil =>
      simp [replayCell, fieldCoordinate, nonempty, subtraction, readUnary_encode, request, encodeAction]
    | cons b fields =>
      simp only [Option.map_some, Option.getD_some, replayCell, fieldCoordinate, nonempty, ite_false,
        List.isEmpty_cons, Bool.false_eq_true, List.cons_ne_nil]
      cases h : ReplyStorage.readFieldReply (b :: fields) with
      | none => simp [takeResult, h]
      | some value =>
        obtain ⟨reply, tail⟩ := value
        by_cases he : resultPayload m (prime, reply) = []
        · simp [takeResult, h, he]
        · cases tail with
          | nil =>
            simp [takeResult, h, he, inverseCell, request, encodeAction, List.isEmpty_iff]
          | cons t tail =>
            cases hnext : ReplyStorage.readFieldReply (t :: tail) with
            | none =>
              simp [takeResult, h, he, inverseCell, hnext, List.isEmpty_iff]
            | some result =>
              obtain ⟨reply', rest⟩ := result
              by_cases hgood : resultPayload m (prime, reply') = [] <;>
                simp [takeResult, h, he, inverseCell, hnext, hgood, advance, encodeAction, List.isEmpty_iff]

theorem takeResult_bound {m : Nat} {prime fields value rest : Word}
    (h : takeResult m (prime, fields) = some (value, rest)) :
    value.length ≤ m ∧ rest.length ≤ fields.length := by
  cases parsed : ReplyStorage.readFieldReply fields with
  | none => simp [takeResult, parsed] at h
  | some result =>
    obtain ⟨reply, tail⟩ := result
    by_cases hr : resultPayload m (prime, reply) = []
    · simp [takeResult, parsed, hr] at h
    · simp only [takeResult, parsed, Option.bind_eq_bind, Option.bind_some, hr, ite_false,
        Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨resultPayload_length m _, ReplyStorage.readFieldReply_length parsed⟩

theorem replayCell_advance_bound {m : Nat} {prime operands fields value rest : Word}
    (h : replayCell m (prime, operands, fields) = some (true :: value, rest)) :
    value.length ≤ m + 1 ∧ rest.length ≤ fields.length := by
  by_cases hno : operands = []
  · simp only [replayCell, hno, ite_true, advance, Option.some.injEq, Prod.mk.injEq,
      List.cons.injEq, true_and] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [unary]
  · by_cases hfirst : fields = []
    · simp only [replayCell, hno, hfirst, ite_false, ite_true] at h
      obtain ⟨requestWord, _, he⟩ := Option.bind_eq_some_iff.mp h
      simp [request] at he
    · simp only [replayCell, hno, hfirst, ite_false] at h
      cases htake : takeResult m (prime, fields) with
      | none => simp [htake] at h
      | some taken =>
        obtain ⟨diff, tail⟩ := taken
        have hsmall := (takeResult_bound htake).2
        simp only [htake, Option.map_some, Option.bind_some] at h
        by_cases hi : tail = []
        · simp [inverseCell, hi, request] at h
        · simp only [inverseCell, hi, ite_false] at h
          obtain ⟨p, hresult, he⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨ivalue, irest⟩ := p
          simp only [advance, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, true_and] at he
          obtain ⟨rfl, rfl⟩ := he
          have w := takeResult_bound hresult
          exact ⟨by omega, w.2.trans hsmall⟩

theorem replayCell_request_bound {m : Nat} {prime operands fields requestWord rest : Word}
    (h : replayCell m (prime, operands, fields) = some (false :: requestWord, rest)) :
    requestWord.length ≤ prime.length + operands.length + m + 10 ∧ rest = [] := by
  by_cases hno : operands = []
  · simp [replayCell, hno, advance] at h
  · by_cases hfirst : fields = []
    · simp only [replayCell, hno, hfirst, ite_false, ite_true, subtraction] at h
      cases hr : readUnary operands with
      | none => simp [hr] at h
      | some pair =>
        obtain ⟨old, new⟩ := pair
        simp only [hr, Option.map_some, Option.bind_some, request, Option.some.injEq,
          Prod.mk.injEq, List.cons.injEq, true_and] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨?_, rfl⟩
        rw [readUnary_exact.mp hr]
        simp [subRequest, FieldArithmeticSpec.FieldOp.code, unary]
        omega
    · simp only [replayCell, hno, hfirst, ite_false] at h
      cases htake : takeResult m (prime, fields) with
      | none => simp [htake] at h
      | some taken =>
        obtain ⟨diff, tail⟩ := taken
        have hsmall := (takeResult_bound htake).1
        simp only [htake, Option.map_some, Option.bind_some] at h
        by_cases hi : tail = []
        · simp only [inverseCell, hi, ite_true, request, Option.some.injEq, Prod.mk.injEq,
            List.cons.injEq, true_and] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨?_, rfl⟩
          simp [invRequest, FieldArithmeticSpec.FieldOp.code, unary]
          omega
        · simp only [inverseCell, hi, ite_false] at h
          obtain ⟨⟨ivalue, irest⟩, _, he⟩ := Option.bind_eq_some_iff.mp h
          simp [advance] at he

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField
namespace Replay

open AffineRecoveryWordsSpec (tagOption)
open TimeModelSpec (Word unary readUnary unpairWords separatePair pairWords polyTime optionalPair)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open Polynomial (X C)
open private ProjectionFields.productWord ProjectionFields.resultWord
  ProjectionFields.resultPair_eq ProjectionFields.first_time ProjectionFields.second_time
  ProjectionFields.pair_time ProjectionFields.append_time ProjectionFields.id_time
  ProjectionFields.composeOption_time ProjectionFields.withLeft_time ProjectionFields.encode_value_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime TableReplyParts.constantTime from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

abbrev Work := Word × Word × Word × Word

def workWord : Work → Word :=
  ProjectionFields.productWord id (ProjectionFields.productWord id (ProjectionFields.productWord id id))

inductive State where
  | working (rest : Work)
  | asking (request : Word)
  | invalid

def stateWord : State → Word
  | .working rest => true :: workWord rest
  | .asking request => false :: request
  | .invalid => []

private def finishCell (p : Work × (Word × (Word × Word))) : State :=
  if p.2.2.1.head? = some true then
    .working (p.1.1, p.2.1, p.2.2.2, p.1.2.2.2 ++ p.2.2.1.tail)
  else .asking p.2.2.1.tail

private theorem pairRead_time :
    polyTime id (ProjectionFields.resultWord (ProjectionFields.productWord id id)) unpairWords := by
  rw [ProjectionFields.resultPair_eq]
  exact TopicsUA.CSP.unpairWords_polyTime

private theorem constant_time {α β : Type} (ea : α → Word) (eb : β → Word) (b : β) :
    polyTime ea eb (fun _ => b) :=
  RetainedPair.reencode ea (fun _ => rfl) (fun _ => rfl) (TableReplyParts.constantTime (eb b))

private theorem isTrue_time :
    polyTime (id : Word → Word) id (fun w => if w.head? = some true then [true] else []) := by
  let mark (o : Option Word) :=
    ((o.map fun _ => [true]).getD [] : Word)
  have marked : polyTime tagOption id mark := by
    exact RetainedPair.reencode (id : Option Word → Option Word)
      (fun _ => rfl) (fun o => by cases o <;> rfl)
      (RetainedPair.runOptional (f := fun _ : Word => [true]) (eb := id)
        (TableReplyParts.constantTime [true]))
  refine RetainedPair.reencode id (fun _ => rfl) ?_
    (polyTime_comp (stripWirePrefix_time [true]) marked)
  intro w
  cases w with
  | nil => rfl
  | cons b w => cases b <;> rfl

private theorem finishCell_time :
    polyTime (ProjectionFields.productWord workWord
      (ProjectionFields.productWord id (ProjectionFields.productWord id id))) stateWord finishCell := by
  let R := ProjectionFields.productWord (id : Word → Word) id
  let S := ProjectionFields.productWord (id : Word → Word) R
  have hw := ProjectionFields.first_time workWord S
  have hp := polyTime_comp hw (ProjectionFields.first_time id
    (ProjectionFields.productWord (id : Word → Word) R))
  have hacc := polyTime_comp (polyTime_comp
    (polyTime_comp hw (ProjectionFields.second_time (id : Word → Word)
      (ProjectionFields.productWord (id : Word → Word) R)))
    (ProjectionFields.second_time (id : Word → Word) R)) (ProjectionFields.second_time id id)
  have hright := ProjectionFields.second_time workWord S
  have hcmd := polyTime_comp hright (ProjectionFields.first_time id R)
  have hresult := polyTime_comp hright (ProjectionFields.second_time (id : Word → Word) R)
  have htag := polyTime_comp hresult (ProjectionFields.first_time id id)
  have hvalue := polyTime_comp htag ScalarClosure.tail_time
  have hfield := polyTime_comp hresult (ProjectionFields.second_time id id)
  have hwhole := ProjectionFields.pair_time hp
    (ProjectionFields.pair_time hcmd (ProjectionFields.pair_time hfield
      (ProjectionFields.append_time hacc hvalue)))
  have hwork : polyTime (ProjectionFields.productWord workWord S) stateWord
      (fun p : Work × (Word × (Word × Word)) =>
        State.working (p.1.1, p.2.1, p.2.2.2, p.1.2.2.2 ++ p.2.2.1.tail)) := by
    exact polyTime_comp hwhole
      (RetainedPair.reencode workWord (fun _ => rfl) (fun _ => rfl)
        (TableReplyParts.prependTime [true]))
  have hrequest : polyTime (ProjectionFields.productWord workWord S) stateWord
      (fun p : Work × (Word × (Word × Word)) => State.asking p.2.2.1.tail) :=
    polyTime_comp hvalue (RetainedPair.reencode (eb := id) (id : Word → Word) (fun _ => rfl) (fun _ => rfl)
      (TableReplyParts.prependTime [false]))
  exact branch_time (polyTime_comp htag isTrue_time) hwork hrequest

private def stepCommand (m : Nat) (p : Work × (Word × Word)) : State :=
  ((replayCell m (p.1.1, p.2.1, p.1.2.2.1)).map
    (fun r => finishCell (p.1, p.2.2, r))).getD .invalid

private theorem skipEmpty_time {α : Type} {ea : α → Word} {f : α → State}
    (hf : polyTime ea stateWord f) :
    polyTime (ProjectionFields.resultWord ea) stateWord (fun o : Option α => (o.map f).getD .invalid) := by
  refine RetainedPair.reencode (id : Option α → Option α) (fun _ => rfl) ?_
    (RetainedPair.runOptional hf)
  intro o
  cases o <;> rfl

private theorem stepCommand_time (m : Nat) :
    polyTime (ProjectionFields.productWord workWord (ProjectionFields.productWord id id))
      stateWord (stepCommand m) := by
  let R := ProjectionFields.productWord (id : Word → Word) id
  have hw := ProjectionFields.first_time workWord R
  have hp := polyTime_comp hw (ProjectionFields.first_time id
    (ProjectionFields.productWord (id : Word → Word) R))
  have hf := polyTime_comp (polyTime_comp
    (polyTime_comp hw (ProjectionFields.second_time (id : Word → Word)
      (ProjectionFields.productWord (id : Word → Word) R)))
    (ProjectionFields.second_time (id : Word → Word) R)) (ProjectionFields.first_time id id)
  have hright := ProjectionFields.second_time workWord R
  have hcmd := polyTime_comp hright (ProjectionFields.first_time id id)
  have htail := polyTime_comp hright (ProjectionFields.second_time id id)
  have hcell := polyTime_comp (ProjectionFields.pair_time hp (ProjectionFields.pair_time hcmd hf))
    (replayCell_time m)
  rw [← ProjectionFields.resultPair_eq] at hcell
  have hwhole := ProjectionFields.withLeft_time hw (ProjectionFields.withLeft_time htail hcell)
  refine RetainedPair.reencode (id : Work × (Word × Word) → Work × (Word × Word))
    (fun _ => rfl) ?_ (polyTime_comp hwhole (skipEmpty_time finishCell_time))
  intro p
  cases h : replayCell m (p.1.1, p.2.1, p.1.2.2.1) <;> simp [stepCommand, h]

private def stepWork (m : Nat) (w : Work) : State :=
  ((unpairWords w.2.1).map (fun r => stepCommand m (w, r))).getD .invalid

private theorem stepWork_time (m : Nat) : polyTime workWord stateWord (stepWork m) := by
  let R := ProjectionFields.productWord (id : Word → Word) id
  have cmds := polyTime_comp (ProjectionFields.second_time (id : Word → Word)
    (ProjectionFields.productWord (id : Word → Word) R)) (ProjectionFields.first_time id R)
  have self : polyTime workWord workWord (id : Work → Work) :=
    RetainedPair.reencode workWord (fun _ => rfl) (fun _ => rfl) ProjectionFields.id_time
  refine RetainedPair.reencode (id : Work → Work) (fun _ => rfl) ?_
    (polyTime_comp (ProjectionFields.withLeft_time self (polyTime_comp cmds pairRead_time))
      (skipEmpty_time (stepCommand_time m)))
  intro w
  cases h : unpairWords w.2.1 <;> simp [stepWork, h]

/-- One coordinate of the field replay. A pending scalar request is retained
by all remaining iterations. -/
def step (m : Nat) : State → State
  | .working w => stepWork m w
  | s => s

theorem step_time (m : Nat) : polyTime stateWord stateWord (step m) := by
  let working : State → Option Work
    | .working w => some w
    | _ => none
  have hworking : polyTime stateWord (ProjectionFields.resultWord workWord) working := by
    apply RetainedPair.reencode stateWord (fun _ => rfl) ?_
      (polyTime_comp (stripWirePrefix_time [true])
        (RetainedPair.mapOptionalTime ProjectionFields.id_time))
    intro s
    cases s <;> rfl
  let waiting : State → State
    | .asking w => .asking w
    | _ => .invalid
  have hwaiting : polyTime stateWord stateWord waiting := by
    refine RetainedPair.reencode stateWord (fun _ => rfl) ?_
      (polyTime_comp (stripWirePrefix_time [false])
        (RetainedPair.runOptional (eb := id) (TableReplyParts.prependTime [false])))
    intro s
    cases s <;> rfl
  have hwork := ProjectionFields.encode_value_time
    (polyTime_comp hworking (skipEmpty_time (stepWork_time m)))
  refine RetainedPair.reencode (id : State → State) (fun _ => rfl) ?_
    (ProjectionFields.append_time hwork (ProjectionFields.encode_value_time hwaiting))
  intro s
  cases s <;> simp [working, waiting, step, stateWord]

end Replay
end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

open TimeModelSpec (Word unary unpairWords pairWords separatePair polyTime optionalPair)
open FrameEncoding
open Polynomial (C X)
open private ProjectionFields.productWord from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameWordScansSpec.Scoped.output_length_bound
  FrameWordScansSpec.Scoped.maxWrites from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

private theorem working_length (prime commands fields coefficients : Word) :
    (stateWord (.working (prime, commands, fields, coefficients))).length =
      2 * prime.length + 2 * commands.length + 2 * fields.length + coefficients.length + 4 := by
  simp [stateWord, workWord, ProjectionFields.productWord, TopicsUA.CSP.separatePair_length]
  omega

private theorem work_step_length (m : Nat) (w : Work) :
    (stateWord (step m (.working w))).length ≤ (stateWord (.working w)).length + (m + 11) := by
  obtain ⟨prime, commands, fields, coeff⟩ := w
  cases hu : unpairWords commands with
  | none => simp [step, stepWork, hu, stateWord]
  | some r =>
    obtain ⟨command, commandsLeft⟩ := r
    have len := congrArg List.length ((TopicsUA.CSP.unpairWords_exact _ _ _).mp hu)
    simp only [TopicsUA.CSP.pairWords_length] at len
    cases cell : replayCell m (prime, command, fields) with
    | none => simp [step, stepWork, hu, stepCommand, cell, stateWord]
    | some result =>
      obtain ⟨tagged, rest⟩ := result
      cases tagged with
      | nil => simp [step, stepWork, hu, stepCommand, cell, finishCell, stateWord]; omega
      | cons tag value =>
        cases tag with
        | false =>
          have vlen := (replayCell_request_bound cell).1
          have next : step m (.working (prime, commands, fields, coeff)) = .asking value := by
            simp [step, stepWork, hu, stepCommand, cell, finishCell]
          rw [next, working_length]
          simp only [stateWord, List.length_cons]
          omega
        | true =>
          obtain ⟨vlen, flen⟩ := replayCell_advance_bound cell
          have next : step m (.working (prime, commands, fields, coeff)) =
            .working (prime, commandsLeft, rest, coeff ++ value) := by
            simp [step, stepWork, hu, stepCommand, cell, finishCell]
          rw [next, working_length, working_length, List.length_append]
          omega

private theorem step_length (m : Nat) (s : State) :
    (stateWord (step m s)).length ≤ (stateWord s).length + (m + 11) := by
  cases s with
  | invalid => simp [step]
  | asking request => simp [step]
  | working w => exact work_step_length m w

/-- Each iteration removes one command, pauses at a request, or rejects a
malformed prefix. The computed request is retained until the end of the scan. -/
def run (m : Nat) (p : Nat × Work) : State :=
  (step m)^[p.1] (.working p.2)

def runInput (p : Nat × Work) : Word :=
  CountedWordLoop.encodeWith stateWord (p.1, .working p.2)

theorem run_time (m : Nat) : polyTime runInput stateWord (run m) := by
  let size : Polynomial Nat := C (m + 12) * X
  have iterBound (s : State) (i : Nat) :
      (stateWord ((step m)^[i] s)).length ≤ (stateWord s).length + i * (m + 11) := by
    induction i with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have h := step_length m ((step m)^[k] s)
      rw [Nat.succ_mul]
      omega
  have width (n : Nat) (s : State) (i : Nat) (hi : i ≤ n) :
      (stateWord ((step m)^[i] s)).length ≤
        size.eval (CountedWordLoop.encodeWith stateWord (n, s)).length := by
    refine (iterBound s i).trans ?_
    simp only [size, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      CountedWordLoop.encodeWith, List.length_append, unary, List.length_replicate,
      List.length_singleton]
    have hn : i * (m + 11) ≤ (m + 12) * n := by
      rw [Nat.mul_comm i]
      exact Nat.mul_le_mul (by omega) hi
    have hsize : (stateWord s).length ≤ (m + 12) * (stateWord s).length := by
      exact Nat.le_mul_of_pos_left _ (by omega)
    rw [show (m + 12) * (n + 1 + (stateWord s).length) =
      (m + 12) * n + (m + 12) + (m + 12) * (stateWord s).length by
        simp only [Nat.mul_add, Nat.mul_one]]
    omega
  exact RetainedPair.reencode (fun p : Nat × Work => (p.1, State.working p.2))
    (fun _ => rfl) (fun _ => rfl)
    (CountedWordLoop.iterateEncodedTime (step_time m) size width)

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

namespace TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords.MoveHits

open TimeModelSpec (Word)

/-- Retain successful entries by occurrence in either orientation of the zip. -/
theorem hits_zip {A : Type} (objects : List A) (replies : Word) :
    hits objects replies = ((replies.zip objects).filter (fun p => p.1 == true)).map Prod.snd := by
  induction objects generalizing replies with
  | nil => simp [hits]
  | cons a objects ih =>
    cases replies with
    | nil => rfl
    | cons b rest =>
      cases b <;> simp [hits, ih]

end TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords.MoveHits

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

open Affine AffineRecoveryWordsSpec
open TimeModelSpec (Word unary pairWords unpairWords separatePair optionalPair polyTime)
open FrameWordScans (polyTime_comp)
open FrameEncoding
open FrameEncoding.RetainedPair (reencode)
open ScalarClosure.UnaryPolynomial (bits addDelimiter_time)
open TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords
open Polynomial (X C)
open private productWord resultWord first_time second_time pair_time append_time
  encode_value_time composeOption_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.constantTime TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private FrameWordScansSpec.Scoped.output_length_bound FrameWordScansSpec.Scoped.maxWrites
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans
open private FrameWordScans.polynomial_eval_mono from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameWordScans

private abbrev Settings := Nat × Word × Word
private abbrev Work := Settings × Nat × Word

private def settingsWord : Settings → Word :=
  productWord unary (productWord id id)

private def workWord : Work → Word :=
  productWord settingsWord (productWord bits id)

/-- One scalar coefficient's operands, in anchor-then-replacement order.
An empty command marks a coordinate with no successful move. -/
def coefficientCommand (prime ordinal : Nat) (moves replies : Word) : Word :=
  ((MoveHits.find (some (unary prime ++ unary ordinal)) moves replies).bind
    MoveHits.recordScalars).getD []

private def commandArg : Settings × Nat → Word := productWord settingsWord bits

private theorem command_time : polyTime commandArg id
    (fun p : Settings × Nat => coefficientCommand p.1.1 p.2 p.1.2.1 p.1.2.2) := by
  have hfixed := first_time settingsWord bits
  have hprime := polyTime_comp hfixed (first_time unary (productWord id id))
  have hwords := polyTime_comp hfixed (second_time unary (productWord id id))
  have hord := polyTime_comp (second_time settingsWord bits) addDelimiter_time
  have hkey := append_time (encode_value_time hprime) (encode_value_time hord)
  have hkeyOpt : polyTime commandArg tagOption (fun p : Settings × Nat =>
      some (unary p.1.1 ++ unary p.2)) :=
    polyTime_comp hkey (RetainedPair.reencode (f := fun w => [true] ++ w)
      (id : Word → Word) (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true]))
  have hx : polyTime commandArg MoveHits.findInput
      (fun p : Settings × Nat => (some (unary p.1.1 ++ unary p.2), p.1.2)) :=
    pair_time hkeyOpt hwords
  have ht := polyTime_comp (polyTime_comp hx MoveHits.find_time)
    (composeOption_time MoveHits.recordScalars_time)
  have htail : polyTime (resultWord (id : Word → Word)) id
      (fun o : Option Word => o.getD []) :=
    reencode (resultWord (id : Word → Word)) (fun _ => rfl)
      (fun o => by cases o <;> rfl) ScalarClosure.tail_time
  exact polyTime_comp ht htail

private theorem counter_time : polyTime bits bits Nat.pred := by
  have h := ScalarClosure.tail_time
  apply reencode bits (fun _ => rfl) ?_ h
  intro n
  cases n <;> simp [bits, List.replicate_succ]

private def step (s : Work) : Work :=
  let ordinal := s.2.1.pred
  (s.1, ordinal, pairWords (coefficientCommand s.1.1 ordinal s.1.2.1 s.1.2.2) s.2.2)

private theorem step_time : polyTime workWord workWord step := by
  have hf := first_time settingsWord (productWord bits (id : Word → Word))
  have hrest := second_time settingsWord (productWord bits (id : Word → Word))
  have hn := polyTime_comp (polyTime_comp hrest (first_time bits (id : Word → Word))) counter_time
  have hout := polyTime_comp hrest (second_time bits (id : Word → Word))
  have hcmd := polyTime_comp (pair_time hf hn) command_time
  have hnext := polyTime_comp (pair_time hcmd hout) TopicsUA.CSP.pairWords_polyTime
  exact pair_time hf (pair_time hn hnext)

private theorem commandBound :
    ∃ q : Polynomial Nat, ∀ x : Settings × Nat,
      (coefficientCommand x.1.1 x.2 x.1.2.1 x.1.2.2).length ≤ q.eval (commandArg x).length := by
  obtain ⟨routine, _⟩ := command_time
  refine ⟨X + C (FrameWordScansSpec.Scoped.maxWrites routine.tm) * routine.time, ?_⟩
  intro x
  simpa using FrameWordScansSpec.Scoped.output_length_bound routine x

private theorem iterate_invariants (n : Nat) (s : Work) :
    (step^[n] s).1 = s.1 ∧ (step^[n] s).2.1 ≤ s.2.1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ', Function.comp_apply]
    exact ⟨ih.1, (Nat.pred_le _).trans ih.2⟩

private theorem iteration_time : polyTime (CountedWordLoop.encodeWith workWord) workWord
    (fun p : Nat × Work => step^[p.1] p.2) := by
  obtain ⟨q, hq⟩ := commandBound
  let q' := X + X * (C 2 * q + 1)
  apply CountedWordLoop.iterateEncodedTime step_time q'
  intro n s i hi
  let input := (CountedWordLoop.encodeWith workWord (n, s)).length
  have hlen : (workWord s).length ≤ input := by simp [input, CountedWordLoop.encodeWith]
  have hn : n ≤ input := by simp [input, CountedWordLoop.encodeWith, unary]
  have hstep (j : Nat) :
      (coefficientCommand (step^[j] s).1.1 (step^[j] s).2.1.pred
        (step^[j] s).1.2.1 (step^[j] s).1.2.2).length ≤ q.eval input := by
    exact (hq ((step^[j] s).1, (step^[j] s).2.1.pred)).trans (by
      apply FrameWordScans.polynomial_eval_mono q
      apply Nat.le_trans _ hlen
      have h := iterate_invariants j s
      simp [commandArg, workWord, productWord, h.1, bits, TopicsUA.CSP.separatePair_length]
      have hh := (Nat.pred_le _).trans h.2
      omega)
  have hcount : ∀ j : Nat, (workWord (step^[j] s)).length ≤
      (workWord s).length + j * (2 * q.eval input + 1) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ', Function.comp_apply]
      have hh := hstep j
      let w := step^[j] s
      change (workWord (step w)).length ≤ (workWord s).length +
        (j + 1) * (2 * q.eval input + 1)
      rw [Nat.succ_mul]
      have hdiff : (workWord (step w)).length ≤
          (workWord w).length + (2 * q.eval input + 1) := by
        simp [step, workWord, productWord, bits, TopicsUA.CSP.separatePair_length,
          TopicsUA.CSP.pairWords_length]
        change (coefficientCommand w.1.1 w.2.1.pred w.1.2.1 w.1.2.2).length ≤ _ at hh
        have hp := Nat.pred_le w.2.1
        simp only [Nat.pred_eq_sub_one] at hh hp
        omega
      exact hdiff.trans (by simpa only [w, Nat.add_assoc] using Nat.add_le_add_right ih (2 * q.eval input + 1))
  have hm := Nat.mul_le_mul_right (2 * q.eval input + 1) (hi.trans hn)
  have hc := hcount i
  change _ ≤ q'.eval input
  simp [q', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  omega

/-- Runtime input encoding of the prime, block dimension, counted moves, and
their raw Boolean replies. -/
def prepareInput : (Nat × Nat) × (Word × Word) → Word :=
  productWord (productWord unary unary) (productWord id id)

private def begin (p : (Nat × Nat) × (Word × Word)) : Nat × Work :=
  (p.1.2, (p.1.1, p.2), p.1.2, [])

private theorem begin_time : polyTime prepareInput (CountedWordLoop.encodeWith workWord) begin := by
  have hnums := first_time (productWord unary unary) (productWord (id : Word → Word) id)
  have hp := polyTime_comp hnums (first_time unary unary)
  have hn := polyTime_comp hnums (second_time unary unary)
  have hw := second_time (productWord unary unary) (productWord (id : Word → Word) id)
  have hsettings := pair_time hp hw
  have hb := polyTime_comp hn ScalarClosure.UnaryPolynomial.strip_time
  have hnil : polyTime prepareInput id (fun _ : (Nat × Nat) × (Word × Word) => ([] : Word)) :=
    reencode prepareInput (fun _ => rfl) (fun _ => rfl) (TableReplyParts.constantTime [])
  have hwork := pair_time hsettings (pair_time hb hnil)
  have h := append_time (encode_value_time hn) (encode_value_time hwork)
  exact reencode (id : (Nat × Nat) × (Word × Word) → (Nat × Nat) × (Word × Word))
    (eb := (id : Word → Word)) (fun _ => rfl) (fun _ => rfl) h

/-- Return the commands in coordinate order. Each command is independently
length-delimited, so the empty command takes one framing bit. -/
def prepareCoefficients (prime dimension : Nat) (moves replies : Word) : Word :=
  (step^[dimension] ((prime, moves, replies), dimension, [])).2.2

theorem prepareCoefficients_time : polyTime prepareInput id
    (fun p : (Nat × Nat) × (Word × Word) =>
      prepareCoefficients p.1.1 p.1.2 p.2.1 p.2.2) := by
  have hf : polyTime workWord id (fun s : Work => s.2.2) :=
    polyTime_comp (second_time settingsWord (productWord bits (id : Word → Word)))
      (second_time bits (id : Word → Word))
  have h := polyTime_comp (polyTime_comp begin_time iteration_time) hf
  exact reencode (id : (Nat × Nat) × (Word × Word) → (Nat × Nat) × (Word × Word))
    (fun _ => rfl) (fun _ => rfl) h

private theorem iterate_eq (fixed : Settings) (base count : Nat) (out : Word) :
    step^[count] (fixed, base + count, out) =
      (fixed, base,
        (List.range' base count).foldr
          (fun i tail => pairWords (coefficientCommand fixed.1 i fixed.2.1 fixed.2.2) tail) out) := by
  induction count generalizing base with
  | zero => rfl
  | succ count ih =>
    rw [Function.iterate_succ', Function.comp_apply, show base + (count + 1) = (base + 1) + count by omega,
      ih (base + 1)]
    simp [step, List.range'_succ]

theorem prepareCoefficients_eq (prime dimension : Nat) (moves replies : Word) :
    prepareCoefficients prime dimension moves replies =
      (List.range dimension).foldr
        (fun i tail => pairWords (coefficientCommand prime i moves replies) tail) [] := by
  have h := congrArg (fun s : Work => s.2.2) (iterate_eq (prime, moves, replies) 0 dimension [])
  simpa [prepareCoefficients, List.range_eq_range'] using h


open AffineRecoveryMoveWordsSpec (MovesAgreement alternatives encodeMoves encodeMove encodeRecord)
open MembershipQuerySpec (moves replace)

/-- Serialize the optional operands of one coefficient. -/
def encodeCoefficientCommand : Option (Word × Word) → Word
  | none => []
  | some (old, new) => old ++ new

theorem coefficientCommand_encode {P : PrimeSpace} (agreement : MovesAgreement)
    (anchor : P.Point) (p : P.primes) (i : Fin (P.dimension p))
    (replies : Word) (hlen : (alternatives anchor).length = replies.length) :
    coefficientCommand p.val i.val (encodeMoves anchor) replies =
      encodeCoefficientCommand
        (((MoveHits.hits (moves anchor) replies).find? (fun entry => decide (entry.1 = ⟨p, i⟩))).map
          fun entry => (unary (anchor p i).val, unary (entry.2 p i).val)) := by
  let c : P.Coordinate := ⟨p, i⟩
  unfold coefficientCommand
  rw [MoveHits.find_coordinate_encode anchor c replies hlen]
  rw [← agreement anchor, MoveHits.hits_map, List.find?_map]
  let hits := MoveHits.hits (alternatives anchor) replies
  change ((Option.map (fun a => encodeMove anchor a.1 a.2)
      (hits.find? (fun a => decide (a.1 = c)))).bind MoveHits.recordScalars).getD [] =
    encodeCoefficientCommand
      (((hits.find? (fun a => decide (a.1 = c))).map (fun a => (a.1, replace anchor a.1 a.2))).map
        fun entry => (unary (anchor p i).val, unary (entry.2 p i).val))
  cases hf : hits.find? (fun a => decide (a.1 = c)) with
  | none => rfl
  | some a =>
    have h := List.find?_some hf
    have hc : a.1 = c := of_decide_eq_true h
    obtain ⟨k, x⟩ := a
    change k = c at hc
    subst k
    simp [encodeMove, replace, c, encodeCoefficientCommand]

private theorem ordinals (n : Nat) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intros
    simp

/-- Each command is from the first successful move at the requested
coordinate, with the original anchor and changed value. -/
theorem prepareCoefficients_encode {P : PrimeSpace} (agreement : MovesAgreement)
    (anchor : P.Point) (p : P.primes) (replies : Word)
    (hlen : (alternatives anchor).length = replies.length) :
    prepareCoefficients p.val (P.dimension p) (encodeMoves anchor) replies =
      (List.finRange (P.dimension p)).foldr (fun i tail =>
        pairWords (encodeCoefficientCommand
          (((MoveHits.hits (moves anchor) replies).find? (fun entry => decide (entry.1 = ⟨p, i⟩))).map
            fun entry => (unary (anchor p i).val, unary (entry.2 p i).val))) tail) [] := by
  rw [prepareCoefficients_eq, ← ordinals, List.foldr_map]
  simp only [coefficientCommand_encode agreement anchor p _ replies hlen]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

open Affine
open AffineRecoveryWordsSpec (tagOption)
open TimeModelSpec (Word unary readUnary pairWords separatePair polyTime)
open AffineRecoveryMoveWordsSpec (MovesAgreement alternatives encodeMoves encodeMove encodeRecord)
open MembershipQuerySpec (moves replace)
open TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private productWord resultWord first_time pair_time composeOption_time id_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- The prime key of the first affirmative reply, in the original move order. -/
def firstMovePrime (p : Word × Word) : Option Word :=
  (MoveHits.find none p.1 p.2).bind fun r => (readUnary r).map (unary ∘ Prod.fst)

theorem firstMovePrime_time : polyTime separatePair tagOption firstMovePrime := by
  have hnone : polyTime separatePair tagOption
      (fun _ : Word × Word => (none : Option Word)) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl)
      (TableReplyParts.constantTime [])
  have hpair : polyTime separatePair separatePair (id : Word × Word → Word × Word) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) id_time
  have hfind := polyTime_comp (pair_time hnone hpair) MoveHits.find_time
  have hread : polyTime id (resultWord (productWord unary id)) readUnary :=
    RetainedPair.reencode (id : Word → Word) (fun _ => rfl)
      (fun w => by
        change resultWord (productWord unary id) (readUnary w) = ScalarClosure.unarySplitWord (readUnary w)
        rcases readUnary w with _ | ⟨n, t⟩ <;> rfl)
      ScalarClosure.readUnary_time
  have hfirst : polyTime (productWord unary id) id (unary ∘ (Prod.fst : Nat × Word → Nat)) :=
    RetainedPair.reencode (id : Nat × Word → Nat × Word) (eb := unary)
      (fun _ => rfl) (fun _ => rfl)
      (first_time unary (id : Word → Word))
  exact polyTime_comp hfind (composeOption_time (polyTime_comp hread
    (RetainedPair.mapOptionalTime hfirst)))

theorem firstMovePrime_encode {P : PrimeSpace} (agreement : MovesAgreement)
    (anchor : P.Point) (replies : Word) (hlen : (alternatives anchor).length = replies.length) :
    firstMovePrime (encodeMoves anchor, replies) =
      ((Recovery.keptReplies true replies (moves anchor)).head?).map (fun h => unary h.1.1.val) := by
  unfold firstMovePrime Recovery.keptReplies
  rw [MoveHits.find_first_encode anchor replies hlen, ← MoveHits.hits_zip,
    ← agreement anchor, MoveHits.hits_map, List.head?_map]
  generalize (MoveHits.hits (alternatives anchor) replies).head? = h
  cases h with
  | none => rfl
  | some h =>
    simp [encodeMove, encodeRecord, List.append_assoc, readUnary_encode]

/-- The encoded scalar operands in coordinate order, preserving one empty
record for each coordinate without a successful move. -/
def encodePlan (operands : List (Option (Word × Word))) : Word :=
  (operands.map encodeCoefficientCommand).foldr pairWords []

theorem prepareCoefficients_plan {P : PrimeSpace} (agreement : MovesAgreement)
    (anchor : P.Point) (p : P.primes) (replies : Word)
    (hlen : (alternatives anchor).length = replies.length) :
    let operands (i : Fin (P.dimension p)) :=
      ((Recovery.keptReplies true replies (moves anchor)).find?
        (fun entry => decide (entry.1 = ⟨p, i⟩))).map fun entry =>
          (anchor p i, entry.2 p i)
    prepareCoefficients p.val (P.dimension p) (encodeMoves anchor) replies =
      encodePlan (coefficientOperands operands) := by
  intro operands
  rw [prepareCoefficients_encode agreement anchor p replies hlen]
  simp [encodePlan, coefficientOperands, List.foldr_map, operands, MoveHits.hits_zip,
    Recovery.keptReplies, Option.map_map, Function.comp_def]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

open TimeModelSpec (Word unary readUnary separatePair polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private productWord pair_time first_time second_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private readUnary_encode from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Read a unary field from a supplied word, with zero as the default for
an unterminated field. -/
def unaryNumber (w : Word) : Nat := ((readUnary w).map Prod.fst).getD 0

theorem unaryNumber_time : polyTime id unary unaryNumber := by
  have h := polyTime_comp DomainHeader.unaryPrefixTime
    (ControlSummary.replyOr_polyTime (unary 0))
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  unfold unaryNumber
  cases hw : readUnary w with
  | none => simp [DomainHeader.unaryPrefix, ControlSummary.replyOr, hw]
  | some p =>
    obtain ⟨n, tail⟩ := p
    simp [DomainHeader.unaryPrefix, ControlSummary.replyOr, hw, unary]

@[simp] theorem unaryNumber_encode (n : Nat) : unaryNumber (unary n) = n := by
  have h : readUnary (unary n) = some (n, []) := by
    simpa only [List.append_nil] using readUnary_encode n []
  simp [unaryNumber, h]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

open TimeModelSpec (Word unary pairWords)
open LinkedField (fieldCoordinate replayCoefficients coefficientOperands encodePlan
  encodeCoefficientCommand)

/-- Interpret the final checked replay state. A completed command stream
must also have consumed every supplied field reply. -/
def result : State → Option (Sum Word Word)
  | .invalid => none
  | .asking request => some (.inl request)
  | .working (_, commands, fields, coefficients) =>
    if commands = [] ∧ fields = [] then some (.inr coefficients) else none

private def unaryOperands (operands : Option (Nat × Word)) : Option (Word × Word) :=
  operands.map (fun (old, new) => (unary old, new))

private theorem step_plan (m : Nat) (prime fields acc : Word) (command : Option (Nat × Word))
    (commands : List (Option (Word × Word))) :
    step m (.working (prime, encodePlan (unaryOperands command :: commands), fields, acc)) =
      match fieldCoordinate m prime (unaryOperands command) fields with
      | none => .invalid
      | some (.inl request) => .asking request
      | some (.inr (coeff, rest)) => .working (prime, encodePlan commands, rest, acc ++ coeff) := by
  have h :
      encodeCoefficientCommand (unaryOperands command) =
        (command.map (fun (old, new) => unary old ++ new)).getD [] := by
    cases command with
    | none => rfl
    | some ab => cases ab; rfl
  have stream :
      encodePlan (unaryOperands command :: commands) =
        pairWords (encodeCoefficientCommand (unaryOperands command)) (encodePlan commands) := rfl
  rw [stream, h]
  simp only [step, stepWork, TopicsUA.CSP.unpairWords_pair, Option.map_some, Option.getD_some,
    stepCommand, replayCell_eq_fieldCoordinate, unaryOperands]
  cases fieldCoordinate m prime (command.map (fun (old, new) => (unary old, new))) fields with
  | none => rfl
  | some action =>
    cases action with
    | inl request => rfl
    | inr next => cases next; rfl

private theorem run_commands (m : Nat) (prime fields acc : Word)
    (commands : List (Option (Nat × Word))) :
    result (run m (commands.length, prime, encodePlan (commands.map unaryOperands), fields, acc)) =
      replayCoefficients m prime (commands.map unaryOperands) fields acc := by
  induction commands generalizing fields acc with
  | nil => simp [run, result, replayCoefficients, encodePlan, List.isEmpty_iff]
  | cons head commands ih =>
    simp only [run, List.length_cons, List.map_cons, Function.iterate_succ_apply,
      step_plan, replayCoefficients]
    cases hc : fieldCoordinate m prime (unaryOperands head) fields with
    | none =>
      rw [Function.iterate_fixed (show step m .invalid = .invalid from rfl)]
      rfl
    | some action =>
      cases action with
      | inl request =>
        rw [Function.iterate_fixed (show step m (.asking request) = .asking request from rfl)]
        rfl
      | inr value =>
        obtain ⟨value, rest⟩ := value
        exact ih rest (acc ++ value)

theorem run_encodePlan {p n : Nat} (m : Nat)
    (operands : Fin n → Option (ZMod p × ZMod p)) (fields acc : Word) :
    result (run m (n, unary p, encodePlan (coefficientOperands operands), fields, acc)) =
      replayCoefficients m (unary p) (coefficientOperands operands) fields acc := by
  let commands := (List.finRange n).map fun i =>
    (operands i).map fun (a, b) => (a.val, unary b.val)
  have length : commands.length = n := by simp [commands]
  have h : commands.map unaryOperands = coefficientOperands operands := by
    simp [commands, unaryOperands, coefficientOperands, List.map_map, Function.comp_def, Option.map_map]
  simpa only [length, h] using run_commands m (unary p) fields acc commands

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

open AffineRecoveryWordsSpec (Port portWord)
open TimeModelSpec (Word unary readUnary pairWords unpairWords separatePair)
open FrameEncoding

/-- Space header, anchor point, counted moves, move replies, pending field
records and the full saved continuation. -/
abbrev EquationInput := Word × Word × Word × Word × Word × Word

def equationInputWord (p : EquationInput) : Word :=
  separatePair (p.1, separatePair (p.2.1, separatePair (p.2.2.1,
    separatePair (p.2.2.2.1, separatePair p.2.2.2.2))))

private def noEquation : Port := .done [false]

def savedWord (p : Word × Word) : Word := false :: pairWords p.1 p.2

def entryHeader (entry : Word) : Word :=
  ((unpairWords entry).map Prod.fst).getD []

def seedCount (m : Nat) (entry : Word) : Nat :=
  (((Entry.linkedSeedRecords m entry).bind readUnary).map Prod.fst).getD 0

/-- The saved continuation and both sets of chronological replies become
inputs to the pending move scan or the equation phase. -/
def moveStage (equation : EquationInput → Port)
    (p : EquationInput) : Port :=
  (Entry.tryMoveAsk (p.2.2.2.2.2, (unary p.2.2.2.1.length, p.2.2.1))).getD (equation p)

/-- Space entry, encoded history, membership bits, and uncounted field records. -/
abbrev Replies := Word × Word × Word × Word

def repliesWord (r : Replies) : Word :=
  separatePair (r.1, separatePair (r.2.1, separatePair r.2.2))

def afterAnchor (runMoves : Word → Word) (equation : EquationInput → Port)
    (p : Replies × (Word × Word)) : Port :=
  let header := entryHeader p.1.1
  let anchor := p.2.1
  let moves := runMoves (pairWords header anchor)
  moveStage equation
    (header, anchor, moves, p.2.2, p.1.2.2.2, savedWord (p.1.1, p.1.2.1))

def afterSeeds (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (p : Replies × (Word × Word)) : Port :=
  let found := Entry.anchorWord m (p.2.1, p.1.1)
  ((RetainedPair.nextArgument true found).map
    (fun anchor => afterAnchor runMoves equation (p.1, anchor, p.2.2))).getD noEquation

def pendingSeed (m : Nat) (r : Replies) : Port :=
  (Entry.askIfFound (savedWord (r.1, r.2.1), RetainedPair.nextArgument true
    (Entry.linkedSeedAt m (unary r.2.2.1.length, r.1)))).getD noEquation

def byReplies (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (r : Replies) : Port :=
  ((ReplyStorage.splitAt (seedCount m r.1, r.2.2.1)).map
    (fun halves => afterSeeds m runMoves equation (r, halves))).getD (pendingSeed m r)

def replay (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (p : Word × Word) : Port :=
  ((ReplyStorage.readHistoryParts p.2).map
    (fun parts => byReplies m runMoves equation (p.1, p.2, parts.1, parts.2))).getD noEquation

def resumeBool (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (input : Word) : Port :=
  ((Entry.appendMemberPair input).map (replay m runMoves equation)).getD noEquation

def resumeScalar (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (input : Word) : Port :=
  ((ReplyStorage.appendFieldPair input).map (replay m runMoves equation)).getD noEquation

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

open AffineRecoveryWordsSpec (Port portWord tagOption)
open TimeModelSpec (Word unary readUnary pairWords unpairWords separatePair optionalPair polyTime decisionBit)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open ScalarClosure.UnaryPolynomial (bits lengthBits_time addDelimiter_time)
open TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords
open private productWord resultWord resultPair_eq first_time second_time pair_time
  encode_value_time withLeft_time id_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.constantTime TableReplyParts.prependTime
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private theorem const_time {A B : Type} (ea : A → Word) (eb : B → Word) (b : B) :
    polyTime ea eb (fun _ : A => b) :=
  reencode ea (fun _ => rfl) (fun _ => rfl) (TableReplyParts.constantTime (eb b))

private theorem isSome_time {A : Type} (e : A → Word) :
    polyTime (resultWord e) decisionBit (Option.isSome : Option A → Bool) := by
  exact reencode (resultWord e) (fun _ => rfl) (fun o => by cases o <;> rfl)
    MoveHits.HeadBit.run_time

private theorem optionalElse_time {A B C : Type}
    {ea : A → Word} {eb : B → Word} {ec : C → Word}
    {decode : A → Option B} {onSome : B → C} {onNone : A → C}
    (hr : polyTime ea (resultWord eb) decode)
    (ht : polyTime eb ec onSome) (hf : polyTime ea ec onNone) :
    polyTime ea ec (fun a => ((decode a).map onSome).getD (onNone a)) := by
  have hyes := polyTime_comp hr (RetainedPair.runOptional ht)
  have hflag := polyTime_comp hr (isSome_time eb)
  have h := MoveHits.choose_time hflag hyes (encode_value_time hf)
  apply reencode (id : A → A) (fun _ => rfl) ?_ h
  intro a
  cases e : decode a <;> simp [Function.comp_def, e]

private theorem optionalPairElse_time {A C : Type}
    {ea : A → Word} {ec : C → Word} {parse : A → Option (Word × Word)}
    {onSome : Word × Word → C} {onNone : A → C}
    (hr : polyTime ea optionalPair parse)
    (ht : polyTime separatePair ec onSome) (hf : polyTime ea ec onNone) :
    polyTime ea ec (fun a => ((parse a).map onSome).getD (onNone a)) := by
  rw [← resultPair_eq] at hr
  exact optionalElse_time hr ht hf

private theorem withLeftPair_time {A B : Type} {ea : A → Word} {eb : B → Word}
    {f : A → B} {g : A → Option (Word × Word)}
    (hf : polyTime ea eb f) (hg : polyTime ea optionalPair g) :
    polyTime ea (resultWord (productWord eb separatePair))
      (fun x => (g x).map fun y => (f x,y)) := by
  rw [← resultPair_eq] at hg
  exact withLeft_time hf hg

private theorem save_time : polyTime separatePair id savedWord :=
  polyTime_comp TopicsUA.CSP.pairWords_polyTime (TableReplyParts.prependTime [false])

private theorem nth_time : polyTime id unary (List.length : Word → Nat) := by
  have h : polyTime id bits (List.length : Word → Nat) :=
    reencode (f := fun w : Word => bits w.length) (g := List.length)
      (id : Word → Word) (fun _ => rfl) (fun _ => rfl) lengthBits_time
  exact polyTime_comp (g := id) h addDelimiter_time

private theorem entryHeader_time : polyTime id id entryHeader := by
  have out : polyTime optionalPair id
      (fun x : Option (Word × Word) => (x.map Prod.fst).getD []) := by
    exact reencode (id : Option (Word × Word) → Option (Word × Word))
      (fun o => by cases o <;> rfl) (fun _ => rfl)
      (RetainedPair.runOptional (first_time (id : Word → Word) (id : Word → Word)))
  exact polyTime_comp TopicsUA.CSP.unpairWords_polyTime out

private theorem seedCount_time {m : Nat} (hm : 3 ≤ m) : polyTime id unary (seedCount m) := by
  have getRecords : polyTime tagOption id (fun w : Option Word => w.getD []) := by
    apply reencode (id : Option Word → Option Word) (fun _ => rfl) ?_
      (RetainedPair.runOptional id_time)
    intro w
    cases w <;> rfl
  have h := polyTime_comp (polyTime_comp (Entry.linkedSeedRecords_time hm) getRecords)
    (polyTime_comp DomainHeader.unaryPrefixTime (ControlSummary.replyOr_polyTime (unary 0)))
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro w
  cases e : Entry.linkedSeedRecords m w with
  | none => simp [seedCount, e, Function.comp_def, ControlSummary.replyOr, DomainHeader.unaryPrefix, readUnary]
  | some body =>
    cases f : readUnary body <;>
      simp [seedCount, e, f, Function.comp_def, ControlSummary.replyOr, DomainHeader.unaryPrefix, TimeModelSpec.unary]

private theorem accessTag (a : Word) :
    tagOption (RetainedPair.nextArgument true (FrameWordScansSpec.access a)) =
      FrameWordScansSpec.access a := by
  have shape (o : Option Word) :
      tagOption (RetainedPair.nextArgument true (FrameWordScansSpec.reply o)) =
        FrameWordScansSpec.reply o := by cases o <;> rfl
  apply shape

private theorem linkedSeedOption_time {m : Nat} (hm : 3 ≤ m) :
    polyTime separatePair tagOption
      (fun p : Word × Word => RetainedPair.nextArgument true (Entry.linkedSeedAt m p)) := by
  apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ (Entry.linkedSeedAt_time hm)
  intro p
  exact accessTag _

private theorem anchorOption_time {m : Nat} (hm : 3 ≤ m) :
    polyTime separatePair tagOption
      (fun p : Word × Word => RetainedPair.nextArgument true (Entry.anchorWord m p)) := by
  apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ (Entry.anchorWord_time hm)
  intro p
  rcases p with ⟨replies,entry⟩
  by_cases h : (Recovery.firstReply false replies).1 = true
  · simpa [Entry.anchorWord, Entry.linkedSeedAt, h] using
      accessTag (DomainHeader.unaryPrefix (unary (Recovery.firstReply false replies).2) ++
        (Entry.linkedSeedRecords m entry).getD [])
  · simp [Entry.anchorWord, h]
    rfl

private theorem optionalPortElse_time {A : Type} {ea : A → Word}
    {main : A → Option Port} {fallback : A → Port}
    (hm : polyTime ea Entry.optionalPort main) (hf : polyTime ea portWord fallback) :
    polyTime ea portWord (fun a => (main a).getD (fallback a)) := by
  let flag (w : Word) : Bool := w == []
  have hflag : polyTime (id : Word → Word) decisionBit flag :=
    polyTime_comp (pair_time id_time (const_time id id ([] : Word))) MoveHits.wordEq_time
  have flag' : polyTime Entry.optionalPort decisionBit (Option.isNone : Option Port → Bool) := by
    apply reencode Entry.optionalPort (fun _ => rfl) ?_ hflag
    intro o
    cases o with
    | none => rfl
    | some p => cases p <;> rfl
  have mainWord := encode_value_time hm
  have chosen := MoveHits.choose_time (polyTime_comp hm flag') (encode_value_time hf) mainWord
  apply reencode (id : A → A) (fun _ => rfl) ?_ chosen
  intro a
  cases e : main a <;> simp [e, Entry.optionalPort]

private abbrev ThreeWords := Word × Word × Word
private abbrev FourWords := Word × Word × Word × Word
private abbrev FiveWords := Word × Word × Word × Word × Word
private def word2 : (Word × Word) → Word := separatePair
private def word3 : ThreeWords → Word := productWord id word2
private def word4 : FourWords → Word := productWord id word3
private def word5 : FiveWords → Word := productWord id word4

private theorem savedReply_time : polyTime repliesWord id (fun r => savedWord (r.1, r.2.1)) := by
  have h1 := first_time (id : Word → Word) word3
  have h2 := polyTime_comp (second_time (id : Word → Word) word3)
    (first_time (id : Word → Word) word2)
  exact polyTime_comp (g := savedWord) (pair_time h1 h2) save_time

theorem moveStage_time {equation : EquationInput → Port}
    (eqTime : polyTime equationInputWord portWord equation) :
    polyTime equationInputWord portWord (moveStage equation) := by
  have rest1 := second_time (id : Word → Word) word5
  have rest2 := polyTime_comp rest1 (second_time (id : Word → Word) word4)
  have moves := polyTime_comp rest2 (first_time (id : Word → Word) word3)
  have rest3 := polyTime_comp rest2 (second_time (id : Word → Word) word3)
  have replies := polyTime_comp rest3 (first_time (id : Word → Word) word2)
  have saved := polyTime_comp rest3
    (polyTime_comp (second_time (id : Word → Word) word2) (second_time (id : Word → Word) id))
  have index := polyTime_comp replies nth_time
  have rawIndex := encode_value_time index
  let route (p : EquationInput) := (p.2.2.2.2.2, (unary p.2.2.2.1.length, p.2.2.1))
  have hw : polyTime equationInputWord Entry.moveAskInput route :=
    pair_time saved (pair_time rawIndex moves)
  exact optionalPortElse_time (polyTime_comp (g := Entry.tryMoveAsk) hw Entry.tryMoveAsk_time) eqTime

private def repliesAndWords : Replies × (Word × Word) → Word :=
  productWord repliesWord word2

theorem afterAnchor_time {runMoves : Word → Word} {equation : EquationInput → Port}
    (movesTime : polyTime id id runMoves) (eqTime : polyTime equationInputWord portWord equation) :
    polyTime repliesAndWords portWord (afterAnchor runMoves equation) := by
  have lhs := first_time repliesWord word2
  have rhs := second_time repliesWord word2
  have entry := polyTime_comp lhs (first_time (id : Word → Word) word3)
  have header := polyTime_comp entry entryHeader_time
  have anchor := polyTime_comp rhs (first_time (id : Word → Word) id)
  have rs := polyTime_comp rhs (second_time (id : Word → Word) id)
  have saved := polyTime_comp lhs savedReply_time
  have r2 := second_time (id : Word → Word) word3
  have rawField := polyTime_comp lhs (polyTime_comp r2
    (polyTime_comp (second_time (id : Word → Word) word2) (second_time (id : Word → Word) id)))
  have moves := polyTime_comp (polyTime_comp (pair_time header anchor) TopicsUA.CSP.pairWords_polyTime)
    movesTime
  let input (p : Replies × (Word × Word)) : EquationInput :=
    (entryHeader p.1.1, p.2.1, runMoves (pairWords (entryHeader p.1.1) p.2.1),
      p.2.2, p.1.2.2.2, savedWord (p.1.1, p.1.2.1))
  have pack : polyTime repliesAndWords equationInputWord input :=
    pair_time header (pair_time anchor (pair_time moves (pair_time rs (pair_time rawField saved))))
  exact polyTime_comp pack (moveStage_time eqTime)

theorem afterSeeds_time {m : Nat} (hm : 3 ≤ m)
    {runMoves : Word → Word} {equation : EquationInput → Port}
    (movesTime : polyTime id id runMoves) (eqTime : polyTime equationInputWord portWord equation) :
    polyTime repliesAndWords portWord (afterSeeds m runMoves equation) := by
  have lhs := first_time repliesWord word2
  have rhs := second_time repliesWord word2
  have entry := polyTime_comp lhs (first_time (id : Word → Word) word3)
  have seedBits := polyTime_comp rhs (first_time (id : Word → Word) id)
  have moveBits := polyTime_comp rhs (second_time (id : Word → Word) id)
  have found := polyTime_comp (pair_time seedBits entry) (anchorOption_time hm)
  have staged := withLeft_time (pair_time lhs moveBits) found
  let stageEnc := productWord (productWord repliesWord id) id
  have leftStage := first_time (productWord repliesWord id) (id : Word → Word)
  have make : polyTime stageEnc repliesAndWords
      (fun p : (Replies × Word) × Word => (p.1.1, p.2, p.1.2)) :=
    pair_time (polyTime_comp leftStage (first_time repliesWord (id : Word → Word)))
      (pair_time (second_time (productWord repliesWord id) id)
        (polyTime_comp leftStage (second_time repliesWord (id : Word → Word))))
  have h := optionalElse_time staged (polyTime_comp make (afterAnchor_time movesTime eqTime))
    (const_time repliesAndWords portWord (.done [false]))
  apply reencode (id : Replies × (Word × Word) → Replies × (Word × Word)) (fun _ => rfl) ?_ h
  intro p
  cases e : RetainedPair.nextArgument true (Entry.anchorWord m (p.2.1, p.1.1)) <;>
    simp [afterSeeds, e, Function.comp_def]
  all_goals rfl

theorem pendingSeed_time {m : Nat} (hm : 3 ≤ m) :
    polyTime repliesWord portWord (pendingSeed m) := by
  have first := first_time (id : Word → Word) word3
  have rem := second_time (id : Word → Word) word3
  have bits := polyTime_comp rem
    (polyTime_comp (second_time (id : Word → Word) word2) (first_time (id : Word → Word) id))
  have nat := polyTime_comp bits nth_time
  have point := polyTime_comp (pair_time (encode_value_time nat) first) (linkedSeedOption_time hm)
  have arg : polyTime repliesWord Entry.askIfFoundInput
      (fun r : Replies => (savedWord (r.1, r.2.1),
        RetainedPair.nextArgument true (Entry.linkedSeedAt m (unary r.2.2.1.length, r.1)))) :=
    pair_time savedReply_time point
  exact optionalPortElse_time (polyTime_comp arg Entry.askIfFound_time)
    (const_time repliesWord portWord (.done [false]))

theorem byReplies_time {m : Nat} (hm : 3 ≤ m)
    {runMoves : Word → Word} {equation : EquationInput → Port}
    (movesTime : polyTime id id runMoves) (eqTime : polyTime equationInputWord portWord equation) :
    polyTime repliesWord portWord (byReplies m runMoves equation) := by
  have entry := first_time (id : Word → Word) word3
  have replies := polyTime_comp (second_time (id : Word → Word) word3)
    (polyTime_comp (second_time (id : Word → Word) word2) (first_time (id : Word → Word) id))
  have count := polyTime_comp entry (seedCount_time hm)
  have split := polyTime_comp (pair_time count replies) ReplyStorage.splitAt_time
  have kept := withLeftPair_time
    (reencode repliesWord (fun _ => rfl) (fun _ => rfl) id_time : polyTime repliesWord repliesWord id)
    split
  have h := optionalElse_time kept (afterSeeds_time hm movesTime eqTime) (pendingSeed_time hm)
  apply reencode (id : Replies → Replies) (fun _ => rfl) ?_ h
  intro p
  cases e : ReplyStorage.splitAt (seedCount m p.1, p.2.2.1) <;>
    simp [byReplies, e, Function.comp_def]

theorem replay_time {m : Nat} (hm : 3 ≤ m)
    {runMoves : Word → Word} {equation : EquationInput → Port}
    (movesTime : polyTime id id runMoves) (eqTime : polyTime equationInputWord portWord equation) :
    polyTime separatePair portWord (replay m runMoves equation) := by
  have hparse := polyTime_comp (second_time (id : Word → Word) id) ReplyStorage.readHistoryParts_time
  have hkeep := withLeftPair_time
    (reencode separatePair (fun _ => rfl) (fun _ => rfl) id_time :
      polyTime separatePair separatePair (id : Word × Word → Word × Word))
    hparse
  have pack : polyTime (productWord word2 word2) repliesWord
      (fun p : (Word × Word) × (Word × Word) => (p.1.1, p.1.2, p.2.1, p.2.2)) :=
    pair_time (polyTime_comp (first_time word2 word2) (first_time (id : Word → Word) id))
      (pair_time (polyTime_comp (first_time word2 word2) (second_time (id : Word → Word) id))
        (second_time word2 word2))
  have h := optionalElse_time hkeep (polyTime_comp pack (byReplies_time hm movesTime eqTime))
    (const_time separatePair portWord (.done [false]))
  apply reencode (id : Word × Word → Word × Word) (fun _ => rfl) ?_ h
  intro p
  cases e : ReplyStorage.readHistoryParts p.2 <;> simp [replay, e, Function.comp_def]
  all_goals rfl

theorem resumeBool_time {m : Nat} (hm : 3 ≤ m)
    {runMoves : Word → Word} {equation : EquationInput → Port}
    (movesTime : polyTime id id runMoves) (eqTime : polyTime equationInputWord portWord equation) :
    polyTime id portWord (resumeBool m runMoves equation) :=
  optionalPairElse_time Entry.appendMemberPair_time (replay_time hm movesTime eqTime)
    (const_time id portWord (.done [false]))

theorem resumeScalar_time {m : Nat} (hm : 3 ≤ m)
    {runMoves : Word → Word} {equation : EquationInput → Port}
    (movesTime : polyTime id id runMoves) (eqTime : polyTime equationInputWord portWord equation) :
    polyTime id portWord (resumeScalar m runMoves equation) :=
  optionalPairElse_time ReplyStorage.appendFieldPair_time (replay_time hm movesTime eqTime)
    (const_time id portWord (.done [false]))

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

open Affine
open AffineRecoveryWordsSpec
open Recovery (LinkedReply keptReplies followLinkedAudit followLinkedAudit_append linkedAuditSaved
  linkedAuditPort readScalarResult LinkedPhase linkedAudit_cases)
open TimeModelSpec (Word unary readUnary pairWords)
open FieldArithmeticSpec (encodeSpace encodeVector encodeList FieldOp)
open AffineRecoveryMoveWordsSpec (IndexWords MovesAgreement input encodeMoves)
open MembershipQuerySpec (moves)
open FrameEncoding
open private readUnary_encode splitPrefix_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

/-- Exact equation-phase continuation after all ordered Boolean moves. -/
def EquationAgreement (m : Nat) (equation : EquationInput → Port) : Prop :=
  ∀ (P : PrimeSpace), BasicSpec.validArity P m →
    ∀ (anchor : P.Point) (replies : Word), replies.length = (moves anchor).length →
    ∀ (fields : List Word) (entry : Word) (history : List LinkedReply) (stage : AuditSchedule),
      followLinkedAudit (auditReadEquation anchor (keptReplies true replies (moves anchor))
        (fun e => .done (encodeRecovery e))) (fields.map LinkedReply.field) = some stage →
      equation (encodeSpace P, encodeVector anchor, encodeMoves anchor, replies,
        LinkedField.fieldHistory fields, linkedAuditSaved entry history) =
        linkedAuditPort entry history stage

private theorem seedCount_encode {m : Nat} {P : PrimeSpace}
    (valid : BasicSpec.validArity P m) (points : List P.Point) :
    seedCount m (linkedBatchInput P points) = points.length := by
  simp [seedCount, Entry.linkedSeedRecords_encode valid points, FrameWordScansSpec.writeCounted,
    readUnary_encode]

private theorem entryHeader_encode {P : PrimeSpace} (points : List P.Point) :
    entryHeader (linkedBatchInput P points) = encodeSpace P := by
  simp [entryHeader, linkedBatchInput, TopicsUA.CSP.unpairWords_pair]

private theorem splitAt_short (n : Nat) (bits : Word) (h : bits.length < n) :
    ReplyStorage.splitAt (n, bits) = none := by
  cases split : ReplyStorage.splitAt (n, bits) with
  | none => rfl
  | some p =>
    obtain ⟨front, back⟩ := p
    have hsplit : TimeModelSpec.splitPrefix n bits = some (front, back) := split
    obtain ⟨len, he⟩ := splitPrefix_exact.mp hsplit
    rw [he, List.length_append, len] at h
    omega

private theorem replay_members_read (replies : Word) :
    ReplyStorage.readHistoryParts (encodeList Recovery.encodeLinkedReply
      (replies.map LinkedReply.member)) = some (replies, []) := by
  simpa using ReplyStorage.readHistoryParts_encode replies []

private theorem replay_mixed_read (seedReplies moveReplies : Word) (fields : List Word) :
    ReplyStorage.readHistoryParts (encodeList Recovery.encodeLinkedReply
      (seedReplies.map LinkedReply.member ++ moveReplies.map LinkedReply.member ++
        fields.map LinkedReply.field)) =
      some (seedReplies ++ moveReplies, LinkedField.fieldHistory fields) := by
  rw [← List.map_append]
  exact ReplyStorage.readHistoryParts_encode (seedReplies ++ moveReplies) fields

private theorem replay_saved_eq (entry : Word) (history : List LinkedReply) :
    savedWord (entry, encodeList Recovery.encodeLinkedReply history) =
      linkedAuditSaved entry history := rfl

theorem replay_agrees (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (indexed : IndexWords) (ordered : MovesAgreement)
    (runs : ∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ anchor : P.Point,
      runMoves (input anchor) = encodeMoves anchor)
    (heq : EquationAgreement m equation)
    (P : PrimeSpace) (valid : BasicSpec.validArity P m) (points : List P.Point)
    (history : List LinkedReply) (stage : AuditSchedule)
    (reached : followLinkedAudit (linkedAudit P points) history = some stage) :
    replay m runMoves equation (linkedBatchInput P points, encodeList Recovery.encodeLinkedReply history) =
      linkedAuditPort (linkedBatchInput P points) history stage := by
  have hphase := linkedAudit_cases points history stage reached
  cases hphase with
  | seeds replies point cont located =>
    have short : replies.length < points.length := (List.getElem?_eq_some_iff.mp located).choose
    rw [replay, replay_members_read]
    simp only [Option.map_some, Option.getD_some, byReplies, seedCount_encode valid points,
      splitAt_short _ _ short, Option.map_none, Option.getD_none]
    simp [pendingSeed, Entry.linkedSeedAt_encode valid points, located, FrameWordScansSpec.reply,
      RetainedPair.nextArgument, Entry.askIfFound, replay_saved_eq, linkedAuditPort]
  | noAnchor replies complete noneFailed =>
    rw [replay, replay_members_read]
    simp only [Option.map_some, Option.getD_some, byReplies, seedCount_encode valid points,
      ← complete]
    have halves := ReplyStorage.splitAt_append replies []
    simp only [List.append_nil] at halves
    rw [halves]
    simp [afterSeeds, Entry.anchorWord_keptReplies valid points replies complete, noneFailed,
      FrameWordScansSpec.reply, RetainedPair.nextArgument, noEquation, linkedAuditPort]
  | moves seedReplies moveReplies anchor move cont complete firstFailed located =>
    rw [replay, ← List.map_append, replay_members_read]
    simp only [Option.map_some, Option.getD_some, byReplies, seedCount_encode valid points,
      ← complete, ReplyStorage.splitAt_append]
    simp only [afterSeeds, Entry.anchorWord_keptReplies valid points seedReplies complete,
      firstFailed, Option.map_some, FrameWordScansSpec.reply, RetainedPair.nextArgument,
      ite_true, Option.getD_some]
    have hr := runs P valid anchor
    change runMoves (pairWords (encodeSpace P) (encodeVector anchor)) = encodeMoves anchor at hr
    simp [afterAnchor, entryHeader_encode, hr, moveStage, Entry.tryMoveAsk_encode indexed ordered,
      located, replay_saved_eq, linkedAuditPort]
  | @equation seedReplies moveReplies fields anchor stage seedComplete firstFailed movesComplete
        eqReached fieldStage =>
    rw [replay, replay_mixed_read]
    simp only [Option.map_some, Option.getD_some, byReplies, seedCount_encode valid points,
      ← seedComplete, ReplyStorage.splitAt_append]
    simp only [afterSeeds, Entry.anchorWord_keptReplies valid points seedReplies seedComplete,
      firstFailed, Option.map_some, FrameWordScansSpec.reply, RetainedPair.nextArgument,
      ite_true, Option.getD_some]
    have hr := runs P valid anchor
    change runMoves (pairWords (encodeSpace P) (encodeVector anchor)) = encodeMoves anchor at hr
    have noMore : (moves anchor)[moveReplies.length]? = none := by
      simp [movesComplete]
    simp only [afterAnchor, entryHeader_encode, hr, moveStage, Entry.tryMoveAsk_encode indexed ordered,
      noMore, Option.map_none, Option.getD_none, replay_saved_eq]
    exact heq P valid anchor moveReplies movesComplete fields _ _ stage eqReached

theorem resumeBool_agrees (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (indexed : IndexWords) (ordered : MovesAgreement)
    (runs : ∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ anchor : P.Point,
      runMoves (input anchor) = encodeMoves anchor)
    (heq : EquationAgreement m equation)
    (P : PrimeSpace) (valid : BasicSpec.validArity P m) (points : List P.Point)
    (history : List LinkedReply) (selected : Option Word) (point : Word)
    (next : Bool → AuditSchedule)
    (reached : followLinkedAudit (linkedAudit P points) history = some (.ask selected point next))
    (reply : Bool) :
    resumeBool m runMoves equation (reply :: linkedAuditSaved (linkedBatchInput P points) history) =
      linkedAuditPort (linkedBatchInput P points) (history ++ [.member reply]) (next reply) := by
  simp only [resumeBool, Entry.appendMemberPair_encode, Option.map_some, Option.getD_some]
  apply replay_agrees m runMoves equation indexed ordered runs heq P valid
  simp [followLinkedAudit_append, reached, followLinkedAudit]

theorem resumeScalar_agrees (m : Nat) (runMoves : Word → Word) (equation : EquationInput → Port)
    (indexed : IndexWords) (ordered : MovesAgreement)
    (runs : ∀ (P : PrimeSpace), BasicSpec.validArity P m → ∀ anchor : P.Point,
      runMoves (input anchor) = encodeMoves anchor)
    (heq : EquationAgreement m equation)
    (P : PrimeSpace) (valid : BasicSpec.validArity P m) (points : List P.Point)
    (history : List LinkedReply) (p : Nat) (hp : p.Prime) (op : FieldOp) (a b : ZMod p)
    (next : ZMod p → AuditSchedule)
    (reached : followLinkedAudit (linkedAudit P points) history = some (.scalar p hp op a b next))
    (reply : Word) (value : ZMod p) (parsed : readScalarResult p reply = some value) :
    resumeScalar m runMoves equation (pairWords reply (linkedAuditSaved (linkedBatchInput P points) history)) =
      linkedAuditPort (linkedBatchInput P points) (history ++ [.field reply]) (next value) := by
  simp only [resumeScalar, ReplyStorage.appendFieldPair_encode, Option.map_some, Option.getD_some]
  apply replay_agrees m runMoves equation indexed ordered runs heq P valid
  simp [followLinkedAudit_append, reached, followLinkedAudit, parsed]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

open AffineRecoveryWordsSpec (tagOption)
open TimeModelSpec (Word polyTime)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private ProjectionFields.productWord ProjectionFields.resultWord
  ProjectionFields.second_time ProjectionFields.first_time ProjectionFields.append_time
  ProjectionFields.encode_value_time ProjectionFields.id_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime TableReplyParts.constantTime from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

/-- Wire reply of the exhausted or suspended scalar replay. -/
def resultWord : Option (Sum Word Word) → Word
  | none => []
  | some (.inl request) => true :: false :: request
  | some (.inr coefficients) => true :: true :: coefficients

theorem result_time : polyTime stateWord resultWord result := by
  let encodePair := ProjectionFields.productWord (id : Word → Word) id
  let encodeRest := ProjectionFields.productWord (id : Word → Word) encodePair
  have second := ProjectionFields.second_time (id : Word → Word) encodeRest
  have cmds := polyTime_comp second (ProjectionFields.first_time (id : Word → Word) encodePair)
  have rest := polyTime_comp second (ProjectionFields.second_time (id : Word → Word) encodePair)
  have fields := polyTime_comp rest (ProjectionFields.first_time (id : Word → Word) id)
  have coefficient := polyTime_comp rest (ProjectionFields.second_time (id : Word → Word) id)
  let complete (w : Work) : Option (Sum Word Word) :=
    if w.2.1 = [] then
      if w.2.2.1 = [] then some (.inr w.2.2.2) else none
    else none
  have hcomplete : polyTime workWord resultWord complete := by
    have out : polyTime workWord resultWord (fun w : Work => some (.inr w.2.2.2)) :=
      RetainedPair.reencode (id : Work → Work) (fun _ => rfl) (fun _ => rfl)
        (polyTime_comp coefficient (TableReplyParts.prependTime [true, true]))
    exact branch_time (LinkedField.emptyAt_time cmds) (branch_time
      (LinkedField.emptyAt_time fields) out (LinkedField.constant_time _ _ none))
      (LinkedField.constant_time _ _ none)
  let working : State → Option Work
    | .working w => some w
    | _ => none
  have hworking : polyTime stateWord (ProjectionFields.resultWord workWord) working := by
    refine RetainedPair.reencode stateWord (fun _ => rfl) ?_
      (stripWirePrefix_time [true])
    intro s
    cases s <;> rfl
  let asking : State → Option (Sum Word Word)
    | .asking req => some (.inl req)
    | _ => none
  have hasking : polyTime stateWord resultWord asking := by
    refine RetainedPair.reencode stateWord (fun _ => rfl) ?_
      (polyTime_comp (stripWirePrefix_time [false])
        (RetainedPair.runOptional (eb := id) (TableReplyParts.prependTime [true, false])))
    intro s
    cases s <;> rfl
  refine RetainedPair.reencode (id : State → State) (fun _ => rfl) ?_
    (ProjectionFields.append_time (ProjectionFields.encode_value_time hasking)
      (polyTime_comp hworking (RetainedPair.runOptional hcomplete)))
  intro s
  cases s with
  | working w =>
    obtain ⟨p, cmds, fields, coeff⟩ := w
    by_cases hc : cmds = [] <;> by_cases hf : fields = [] <;>
      simp [result, asking, resultWord, working, complete, hc, hf]
  | asking req => simp [result, asking, resultWord, working]
  | invalid => rfl

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

open AffineRecoveryWordsSpec (Port portWord tagOption)
open TimeModelSpec (Word polyTime separatePair)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open private ProjectionFields.productWord ProjectionFields.resultWord ProjectionFields.first_time
  ProjectionFields.second_time ProjectionFields.pair_time ProjectionFields.withLeft_time
  ProjectionFields.append_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private def request? : Option (Sum Word Word) → Option Word
  | some (.inl w) => some w
  | _ => none

private def coefficients? : Option (Sum Word Word) → Option Word
  | some (.inr w) => some w
  | _ => none

private theorem request_time : polyTime resultWord tagOption request? := by
  refine RetainedPair.reencode resultWord (fun _ => rfl) ?_ (stripWirePrefix_time [true, false])
  intro o
  cases o with
  | none => rfl
  | some s => cases s <;> rfl

private theorem coefficients_time : polyTime resultWord tagOption coefficients? := by
  refine RetainedPair.reencode resultWord (fun _ => rfl) ?_ (stripWirePrefix_time [true, true])
  intro o
  cases o with
  | none => rfl
  | some s => cases s <;> rfl

abbrev FinalFields := Word × Word × Word

def actualPortInput : FinalFields × State → Word :=
  ProjectionFields.productWord
    (ProjectionFields.productWord id (ProjectionFields.productWord id id)) stateWord

/-- Put the result behind the shared port codec, preserving the full saved
continuation on a pending scalar action. The fixed words are the prime,
anchor block and linked continuation, in that order. -/
def actualPort (p : FinalFields × State) : Port :=
  ((result p.2).map (fieldPort (fun coeff => true :: (p.1.1 ++ coeff ++ p.1.2.1)) p.1.2.2)).getD
    (.done [false])

theorem actualPort_time : polyTime actualPortInput portWord actualPort := by
  let pair := ProjectionFields.productWord (id : Word → Word) id
  let fixed := ProjectionFields.productWord (id : Word → Word) pair
  have fst := ProjectionFields.first_time fixed stateWord
  have snd := ProjectionFields.second_time fixed stateWord
  have prime := polyTime_comp fst (ProjectionFields.first_time (id : Word → Word) pair)
  have rest := polyTime_comp fst (ProjectionFields.second_time (id : Word → Word) pair)
  have anchor := polyTime_comp rest (ProjectionFields.first_time (id : Word → Word) id)
  have saved := polyTime_comp rest (ProjectionFields.second_time (id : Word → Word) id)
  have replayed := polyTime_comp snd result_time
  have req := polyTime_comp replayed request_time
  have coeff := polyTime_comp replayed coefficients_time
  have requests := ProjectionFields.withLeft_time saved req
  have coefficientInputs := ProjectionFields.withLeft_time (ProjectionFields.pair_time prime anchor) coeff
  have scalar := polyTime_comp RetainedPair.swapTime portScalar_time
  have done : polyTime (ProjectionFields.productWord pair (id : Word → Word)) portWord
      (fun t : (Word × Word) × Word => Port.done (true :: (t.1.1 ++ t.2 ++ t.1.2))) := by
    have base := ProjectionFields.first_time pair (id : Word → Word)
    have prim := polyTime_comp base (ProjectionFields.first_time (id : Word → Word) id)
    have tail := polyTime_comp base (ProjectionFields.second_time (id : Word → Word) id)
    have coef := ProjectionFields.second_time pair (id : Word → Word)
    have bytes := ProjectionFields.append_time (ProjectionFields.append_time prim coef) tail
    exact polyTime_comp (polyTime_comp bytes (TableReplyParts.prependTime [true])) portDone_time
  have noOutcome : polyTime actualPortInput portWord (fun _ : FinalFields × State => Port.done [false]) :=
    LinkedField.constant_time _ _ _
  have checked := LinkedMachine.optionalElse_time requests scalar
    (LinkedMachine.optionalElse_time coefficientInputs done noOutcome)
  refine RetainedPair.reencode (id : FinalFields × State → FinalFields × State)
    (fun _ => rfl) ?_ checked
  intro p
  cases h : result p.2 with
  | none => simp [actualPort, h, request?, coefficients?, Function.comp_def]
  | some outcome =>
    cases outcome <;> simp [actualPort, h, request?, coefficients?, fieldPort, Function.comp_def]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedField.Replay

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

open AffineRecoveryWordsSpec (Port portWord tagOption)
open TimeModelSpec (Word unary separatePair polyTime optionalPair)
open FrameEncoding
open FrameWordScans (polyTime_comp)
open LinkedField (unaryNumber unaryNumber_time prepareCoefficients prepareCoefficients_time
  firstMovePrime firstMovePrime_time)
open private productWord resultWord resultPair_eq first_time second_time
  pair_time append_time id_time encode_value_time withLeft_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

private abbrev Keyed := EquationInput × Word
private abbrev Block := Keyed × (Word × Word)

private def keyedWord : Keyed → Word := productWord equationInputWord id
private def blockWord : Block → Word := productWord keyedWord separatePair

private def solveBlock (m : Nat) (p : Block) : Port :=
  let input := p.1.1
  let prime := p.1.2
  let dimension := unaryNumber p.2.1
  let anchorBlock := p.2.2
  let commands := prepareCoefficients (unaryNumber prime) dimension
     input.2.2.1 input.2.2.2.1
  let result := LinkedField.Replay.run m (dimension, prime, commands, input.2.2.2.2.1, [])
  LinkedField.Replay.actualPort ((prime, anchorBlock, input.2.2.2.2.2), result)

private theorem solveBlock_time (m : Nat) : polyTime blockWord portWord (solveBlock m) := by
  have hk := first_time keyedWord word2
  have hi := polyTime_comp hk (first_time equationInputWord id)
  have hp := polyTime_comp hk (second_time equationInputWord id)
  have hb := second_time keyedWord word2
  have hd := polyTime_comp hb (first_time id id)
  have hanchor := polyTime_comp hb (second_time id id)
  have hrest := polyTime_comp (polyTime_comp hi (second_time id word5)) (second_time id word4)
  have hmoves := polyTime_comp hrest (first_time id word3)
  have htail := polyTime_comp hrest (second_time id word3)
  have hreplies := polyTime_comp htail (first_time id word2)
  have hlast := polyTime_comp htail (second_time id word2)
  have hfields := polyTime_comp hlast (first_time id id)
  have hsaved := polyTime_comp hlast (second_time id id)
  have hdim := polyTime_comp hd unaryNumber_time
  have hprime := polyTime_comp hp unaryNumber_time
  have hcommands := polyTime_comp
    (pair_time (pair_time hprime hdim) (pair_time hmoves hreplies)) prepareCoefficients_time
  have hwork : polyTime blockWord LinkedField.Replay.workWord
      (fun p : Block => (p.1.2, prepareCoefficients (unaryNumber p.1.2) (unaryNumber p.2.1)
          p.1.1.2.2.1 p.1.1.2.2.2.1, p.1.1.2.2.2.2.1, [])) :=
    pair_time hp (pair_time hcommands (pair_time hfields (const_time blockWord id [])))
  have hworking : polyTime blockWord LinkedField.Replay.stateWord (LinkedField.Replay.State.working ∘
      (fun p : Block => (p.1.2, prepareCoefficients (unaryNumber p.1.2) (unaryNumber p.2.1)
          p.1.1.2.2.1 p.1.1.2.2.2.1, p.1.1.2.2.2.2.1, []))) :=
    polyTime_comp hwork (RetainedPair.reencode (eb := id) LinkedField.Replay.workWord
      (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true]))
  have hrunInput : polyTime blockWord LinkedField.Replay.runInput
      (fun p : Block => (unaryNumber p.2.1, p.1.2,
        prepareCoefficients (unaryNumber p.1.2) (unaryNumber p.2.1)
          p.1.1.2.2.1 p.1.1.2.2.2.1, p.1.1.2.2.2.2.1, [])) :=
    RetainedPair.reencode (id : Block → Block) (fun _ => rfl) (fun _ => rfl)
      (append_time (encode_value_time hdim) (encode_value_time hworking))
  have hr := polyTime_comp hrunInput (LinkedField.Replay.run_time m)
  exact polyTime_comp (pair_time (pair_time hp (pair_time hanchor hsaved)) hr) LinkedField.Replay.actualPort_time

private def solvePrime (m : Nat) (p : Keyed) : Port :=
  ((AnchorBlock.get (p.2, p.1.1, p.1.2.1)).map (fun block => solveBlock m (p, block))).getD noEquation

private theorem solvePrime_time (m : Nat) : polyTime keyedWord portWord (solvePrime m) := by
  have hi := first_time equationInputWord id
  have hp := second_time equationInputWord id
  have hh := polyTime_comp hi (first_time id word5)
  have ha := polyTime_comp (polyTime_comp hi (second_time id word5)) (first_time id word4)
  have hb := polyTime_comp (pair_time hp (pair_time hh ha)) AnchorBlock.get_time
  rw [← resultPair_eq] at hb
  have hself : polyTime keyedWord keyedWord (id : Keyed → Keyed) :=
    RetainedPair.reencode keyedWord (fun _ => rfl) (fun _ => rfl) id_time
  refine RetainedPair.reencode (id : Keyed → Keyed) (fun _ => rfl) ?_
    (optionalElse_time (withLeft_time hself hb)
      (solveBlock_time m) (const_time keyedWord portWord noEquation))
  intro p
  cases h : AnchorBlock.get (p.2, p.1.1, p.1.2.1) <;> simp [solvePrime, h]

/-- Compile the coefficient phase from the first affirmative move in the
preserved reply list. Missing hits yield the reference empty result. -/
def equation (m : Nat) (p : EquationInput) : Port :=
  ((firstMovePrime (p.2.2.1, p.2.2.2.1)).map (fun prime => solvePrime m (p, prime))).getD noEquation

theorem equation_time (m : Nat) : polyTime equationInputWord portWord (equation m) := by
  have hrest := polyTime_comp (second_time id word5) (second_time id word4)
  have hmoves := polyTime_comp hrest (first_time id word3)
  have hreplies := polyTime_comp (polyTime_comp hrest (second_time id word3)) (first_time id word2)
  have hfirst := polyTime_comp (pair_time hmoves hreplies) firstMovePrime_time
  have hself : polyTime equationInputWord equationInputWord (id : EquationInput → EquationInput) :=
    RetainedPair.reencode equationInputWord (fun _ => rfl) (fun _ => rfl) id_time
  refine RetainedPair.reencode (id : EquationInput → EquationInput) (fun _ => rfl) ?_
    (optionalElse_time (withLeft_time hself hfirst)
      (solvePrime_time m) (const_time equationInputWord portWord noEquation))
  intro p
  cases h : firstMovePrime (p.2.2.1, p.2.2.2.1) <;> simp [equation, h]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

open Affine
open Affine.MembershipQuerySpec
open AffineRecoveryWordsSpec (Port AuditSchedule linkedAudit linkedBatchInput encodeSeedBatch
  encodeRecovery encodeRecovered auditRecoveryFrom auditReadEquation auditRecoveryProgram auditVector
  portWord encodeSelection)
open TimeModelSpec (Word unary pairWords readUnary)
open FieldArithmeticSpec (FieldOp Request encodeList encodeSpace encodeVector)
open scoped BigOperators
open private readUnary_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

variable {P : PrimeSpace}

private theorem unarySize (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

private theorem flatMap_size {α : Type} (size : Nat) (f : α → Word) (xs : List α)
    (bound : ∀ a ∈ xs, (f a).length ≤ size) :
    (xs.flatMap f).length ≤ xs.length * size := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.flatMap_cons, List.length_cons, List.length_append, Nat.succ_mul]
    have h := bound a List.mem_cons_self
    have hr := ih (fun b hb => bound b (List.mem_cons_of_mem _ hb))
    omega

private theorem scalarSize (m : Nat) (valid : BasicSpec.validArity P m)
    (p : P.primes) (i : Fin (P.dimension p)) (a : P.Scalar p) : (unary a.val).length ≤ m := by
  have hd := valid.2 p (by have := i.isLt; omega)
  have hm := valid.1
  have hp := Nat.le_of_dvd (by omega : 0 < m - 1) hd
  have ha := ZMod.val_lt a
  simp only [unary, List.length_append, List.length_replicate, List.length_singleton]
  omega

theorem vector_length_le (m : Nat) (valid : BasicSpec.validArity P m) (x : P.Point) :
    (encodeVector x).length ≤ (coordinates P).length * m := by
  have he :
      encodeVector x = (coordinates P).flatMap (fun c => unary (x c.1 c.2).val) := by
    rw [encodeVector, coordinates, List.flatMap_assoc]
    congr 1
    funext p
    simp [List.flatMap_map]
  rw [he]
  exact flatMap_size m _ _ (fun ⟨p, i⟩ _ => scalarSize m valid p i (x p i))

private inductive LinkedSafe (m valueWidth : Nat) : AuditSchedule → Nat → Prop
  | done (result : Word) (count : Nat) (small : result.length ≤ valueWidth) :
      LinkedSafe m valueWidth (.done result) count
  | ask {point : Word} {next : Bool → AuditSchedule} {count : Nat}
      (small : point.length ≤ valueWidth) (tail : ∀ b, LinkedSafe m valueWidth (next b) count) :
      LinkedSafe m valueWidth (.ask none point next) (count + 1)
  | field {p : Nat} {hp : p.Prime} {op : FieldOp} {a b : ZMod p}
      {next : ZMod p → AuditSchedule} {count : Nat}
      (valid : p ∣ m - 1) (tail : ∀ a, LinkedSafe m valueWidth (next a) count) :
      LinkedSafe m valueWidth (.scalar p hp op a b next) (count + 1)

private theorem LinkedSafe.mono {m v : Nat} {schedule : AuditSchedule} {n N : Nat}
    (h : LinkedSafe m v schedule n) (hle : n ≤ N) : LinkedSafe m v schedule N := by
  induction h generalizing N with
  | done r _ small => exact .done r N small
  | ask small _ ih =>
    cases N with
    | zero => omega
    | succ N => exact .ask small (fun b => ih b (by omega))
  | field hd _ ih =>
    cases N with
    | zero => omega
    | succ N => exact .field hd (fun a => ih a (by omega))

private theorem auditCollect_safe {α β : Type} {m v n : Nat}
    (finish : β → AuditSchedule) (point : α → P.Point) (answer : Bool)
    (entries : List α) (next : List α → Program P β)
    (hpoint : ∀ x, (encodeVector (point x)).length ≤ v)
    (tail : ∀ hits, LinkedSafe m v (auditRecoveryProgram none finish (next hits)) n) :
    LinkedSafe m v (auditRecoveryProgram none finish (collect point answer entries next))
      (n + entries.length) := by
  induction entries generalizing next with
  | nil => simpa only [List.length_nil, Nat.add_zero, collect] using tail []
  | cons x xs ih =>
    simp only [List.length_cons, ← Nat.add_assoc, collect, auditRecoveryProgram]
    exact .ask (hpoint x) (fun b => ih _ (fun hits => tail _))

private theorem auditVector_safe {K : Type} {m v count : Nat} (n : Nat)
    (get : Fin n → (K → AuditSchedule) → AuditSchedule)
    (finish : (Fin n → K) → AuditSchedule)
    (pick : ∀ i (next : K → AuditSchedule) k, (∀ a, LinkedSafe m v (next a) k) →
      LinkedSafe m v (get i next) (k + 2))
    (tail : ∀ a, LinkedSafe m v (finish a) count) :
    LinkedSafe m v (auditVector n get finish) (count + 2 * n) := by
  induction n with
  | zero => simpa only [auditVector, Nat.mul_zero, Nat.add_zero] using tail _
  | succ n ih =>
    simp only [auditVector, Nat.mul_succ, ← Nat.add_assoc]
    apply pick
    intro x
    apply ih
    · intro i
      exact pick i.succ
    · intro xs
      exact tail (Fin.cons x xs)

private theorem coordinates_le_batchInput (P : PrimeSpace) (points : List P.Point) :
    (coordinates P).length ≤ (linkedBatchInput P points).length := by
  have h : (coordinates P).length ≤ (encodeSpace P).length :=
    (ScopedFieldWords.coordinateCount P).le.trans
      (ScopedFieldWords.coordinateCount_le_spaceLength P)
  rw [linkedBatchInput, pairWords_length]
  omega

private theorem fields_le_coordinates (P : PrimeSpace) (p : P.primes) :
    P.dimension p ≤ (coordinates P).length := by
  simp only [coordinates, List.length_flatMap, List.length_map, List.length_finRange]
  apply List.le_sum_of_mem
  apply List.mem_map_of_mem
  rw [Finset.mem_sort]
  exact Finset.mem_univ _

private theorem batchInput_prime_le (P : PrimeSpace) (points : List P.Point) (p : P.primes) :
    p.val ≤ (linkedBatchInput P points).length := by
  have h : p.val ≤ (encodeSpace P).length := by
    simp only [encodeSpace, encodeList, List.length_append, List.length_flatMap, unary,
      List.length_replicate, List.length_singleton]
    have h := List.le_sum_of_mem (show p.val + 1 + (P.dimension p + 1) ∈
        ((Finset.univ : Finset P.primes).sort.map (fun p => p.val + 1 + (P.dimension p + 1))) by
      apply List.mem_map_of_mem
      rw [Finset.mem_sort]
      exact Finset.mem_univ _)
    omega
  rw [linkedBatchInput, pairWords_length]
  omega

private def auditedValueWidth (m n : Nat) : Nat := 2 * (n * m) + n + 2

private theorem batchRecovery_length_le (P : PrimeSpace) (points : List P.Point) (m : Nat)
    (valid : BasicSpec.validArity P m) (result : Result P) :
    (encodeRecovery result).length ≤ auditedValueWidth m (linkedBatchInput P points).length := by
  cases result with
  | none => simp [encodeRecovery, auditedValueWidth]
  | some e =>
    simp only [encodeRecovery, encodeRecovered, List.length_cons, List.length_append, unarySize]
    have hanchor := flatMap_size m (fun i => unary (e.anchor i).val)
      (List.finRange (P.dimension e.prime)) (fun i _ => scalarSize m valid e.prime i (e.anchor i))
    have hcoeff := flatMap_size m (fun i => unary (e.coefficient i).val)
      (List.finRange (P.dimension e.prime)) (fun i _ =>
        scalarSize m valid e.prime i (e.coefficient i))
    have hdim := (fields_le_coordinates P e.prime).trans (coordinates_le_batchInput P points)
    have hmul := Nat.mul_le_mul_right m hdim
    have hprime := batchInput_prime_le P points e.prime
    simp only [List.length_finRange] at hanchor hcoeff
    unfold auditedValueWidth
    omega

private theorem auditReadEquation_safe (m : Nat) (P : PrimeSpace) (valid : BasicSpec.validArity P m)
    (anchor : P.Point) (hits : List (P.Coordinate × P.Point)) (points : List P.Point) :
    LinkedSafe m (auditedValueWidth m (linkedBatchInput P points).length)
      (auditReadEquation anchor hits (fun e => .done (encodeRecovery e)))
      (2 * (coordinates P).length) := by
  cases hits with
  | nil => exact .done _ _ (batchRecovery_length_le P points m valid _)
  | cons hit rest =>
    unfold auditReadEquation
    let p := hit.1.1
    suffices h : LinkedSafe m (auditedValueWidth m (linkedBatchInput P points).length)
        (auditVector (P.dimension p) (fun i next =>
          match (hit :: rest).find? (fun entry => decide (entry.1 = ⟨p, i⟩)) with
          | none => next 0
          | some entry => .scalar p.val (P.isPrime p.val p.property) .sub
              (entry.2 p i) (anchor p i) (fun difference =>
                .scalar p.val (P.isPrime p.val p.property) .inv difference 0 next))
          (fun coeff => .done (encodeRecovery (some ⟨p, coeff, anchor p⟩))))
        (0 + 2 * P.dimension p) from
      h.mono (by simpa only [Nat.zero_add] using Nat.mul_le_mul_left 2 (fields_le_coordinates P p))
    apply auditVector_safe
    · intro i next k safe
      cases (hit :: rest).find? (fun entry => decide (entry.1 = ⟨p, i⟩)) with
      | none => exact (safe 0).mono (by omega)
      | some entry =>
        have hd := valid.2 p (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
        exact .field hd (fun _ => .field hd safe)
    · intro v
      exact .done _ _ (batchRecovery_length_le P points m valid _)

private theorem moves_length_le (m : Nat) (P : PrimeSpace) (valid : BasicSpec.validArity P m)
    (anchor : P.Point) : (moves anchor).length ≤ (coordinates P).length * m := by
  have h (cs : List P.Coordinate) :
      (cs.flatMap fun c =>
        ((scalars P c.1).erase (anchor c.1 c.2)).map fun a => (c, replace anchor c a)).length ≤
        cs.length * m := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have hs := List.length_erase_le (a := anchor c.1 c.2) (l := scalars P c.1)
      have len : (scalars P c.1).length = c.1.val := by simp [scalars]
      rw [len] at hs
      have hm := valid.1
      have hp := Nat.le_of_dvd (by omega : 0 < m - 1)
        (valid.2 c.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt c.2.isLt)))
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
        Nat.succ_mul]
      omega
  exact h (coordinates P)

private theorem linkedAudit_safe (m : Nat) (P : PrimeSpace) (valid : BasicSpec.validArity P m)
    (points : List P.Point) :
    LinkedSafe m (auditedValueWidth m (linkedBatchInput P points).length) (linkedAudit P points)
      ((linkedBatchInput P points).length * (m + 3)) := by
  have pointSize (x : P.Point) :
      (encodeVector x).length ≤ auditedValueWidth m (linkedBatchInput P points).length := by
    have h := (vector_length_le m valid x).trans
      (Nat.mul_le_mul_right m (coordinates_le_batchInput P points))
    unfold auditedValueWidth
    omega
  have pointCount : points.length ≤ (linkedBatchInput P points).length := by
    simp [linkedBatchInput, pairWords_length, encodeSeedBatch, encodeList]
    omega
  let count := 2 * (coordinates P).length + (coordinates P).length * m
  have safe : LinkedSafe m (auditedValueWidth m (linkedBatchInput P points).length)
      (linkedAudit P points) (count + points.length) := by
    unfold linkedAudit auditRecoveryFrom
    apply auditCollect_safe
    · exact pointSize
    · intro hits
      cases hits with
      | nil => exact .done _ _ (batchRecovery_length_le P points m valid _)
      | cons anchor rest =>
        change LinkedSafe _ _ (auditRecoveryProgram _ _ (collect _ _ _ _)) _
        apply LinkedSafe.mono
        · apply auditCollect_safe
          · intro entry
            exact pointSize entry.2
          · intro hits
            exact auditReadEquation_safe m P valid anchor hits points
        · have h := moves_length_le m P valid anchor
          unfold count
          omega
  apply safe.mono
  have hcoord := coordinates_le_batchInput P points
  have hmul := Nat.mul_le_mul_right m hcoord
  unfold count
  simp only [Nat.mul_add]
  omega

private def historyReplySmall (m : Nat) : LinkedReply → Prop
  | .member _ => True
  | .field word => word.length ≤ m + 1

private theorem linkedAuditSaved_length_le (m : Nat) (entry : Word) (history : List LinkedReply)
    (small : ∀ r ∈ history, historyReplySmall m r) :
    (linkedAuditSaved entry history).length ≤
      2 * entry.length + (2 * m + 5) * history.length + 3 := by
  have h := flatMap_size (2 * m + 4) encodeLinkedReply history (by
    intro r mem
    cases r with
    | member b => simp [encodeLinkedReply]
    | field word =>
      have hs : word.length ≤ m + 1 := small (.field word) mem
      simp only [encodeLinkedReply, List.length_cons, pairWords_length, List.length_nil]
      omega)
  simp only [linkedAuditSaved, List.length_cons, pairWords_length, encodeList,
    List.length_append, unarySize]
  rw [Nat.mul_comm (2 * m + 5), show 2 * m + 5 = (2 * m + 4) + 1 by omega,
    Nat.mul_add, Nat.mul_one]
  omega

private theorem auditedScalar_sizes (m p : Nat) (hm : 3 ≤ m)
    (hp : p.Prime) (hd : p ∣ m - 1) (op : FieldOp) (a b : ZMod p) :
    (Request.field p hp op a b).encode.length ≤ 3 * m + 7 ∧
      (Request.field p hp op a b).result.length ≤ m + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hp := Nat.le_of_dvd (by omega : 0 < m - 1) hd
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have ho : op.code ≤ 4 := by cases op <;> decide
  have hc := ZMod.val_lt (op.eval a b)
  simp only [Request.encode, Request.result, List.length_append, List.length_cons, unarySize]
  omega

private def auditedCapacity (m n : Nat) : Nat := n * (m + 3)

/-- Width includes the paired entry and the bit words of every earlier reply,
along with the current port and its argument. -/
def linkedAuditWidth (m n : Nat) : Nat :=
  2 * auditedValueWidth m n + 2 * n + (2 * m + 5) * auditedCapacity m n + 10 * m + 24

theorem linkedAuditWidth_poly (m : Nat) :
    ∃ p : Polynomial Nat, ∀ n, linkedAuditWidth m n = p.eval n := by
  let X := Polynomial.X (R := Nat)
  let C := Polynomial.C (R := Nat)
  refine ⟨2 * (2 * (X * C m) + X + 2) + 2 * X +
    C (2 * m + 5) * (X * C (m + 3)) + C (10 * m + 24), ?_⟩
  intro n
  simp [linkedAuditWidth, auditedCapacity, auditedValueWidth, X, C, Nat.add_assoc]


private theorem follow_safe {m v count : Nat} (hm : 3 ≤ m)
    {schedule : AuditSchedule} (safe : LinkedSafe m v schedule count)
    {history : List LinkedReply} {stage : AuditSchedule}
    (reached : followLinkedAudit schedule history = some stage) :
    history.length ≤ count ∧ LinkedSafe m v stage (count - history.length) ∧
      ∀ r ∈ history, historyReplySmall m r := by
  induction history generalizing schedule stage count with
  | nil =>
    have hs : schedule = stage := by simpa [followLinkedAudit] using reached
    subst stage
    exact ⟨by simp, by simpa using safe, by simp⟩
  | cons first rest ih =>
    cases safe with
    | done result count small => cases first <;> simp [followLinkedAudit] at reached
    | ask small tail =>
      rename_i point next k
      cases first with
      | field word => simp [followLinkedAudit] at reached
      | member b =>
        obtain ⟨hlen, hsafe, hsmall⟩ := ih (tail b) (by simpa [followLinkedAudit] using reached)
        refine ⟨by simpa using Nat.succ_le_succ hlen, ?_, ?_⟩
        · simpa using hsafe
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · trivial
          · exact hsmall r hr
    | @field p hp op a b next k valid tail =>
      cases first with
      | member b => simp [followLinkedAudit] at reached
      | field word =>
        cases hparse : readScalarResult p word with
        | none => simp [followLinkedAudit, hparse] at reached
        | some value =>
          obtain ⟨hlen, hsafe, hsmall⟩ :=
            ih (tail value) (by simpa [followLinkedAudit, hparse] using reached)
          refine ⟨by simpa using Nat.succ_le_succ hlen, ?_, ?_⟩
          · simpa using hsafe
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr
            · have hp_le := Nat.le_of_dvd (by omega : 0 < m - 1) valid
              exact LinkedField.resultWidth_of_parsed (by omega) hparse
            · exact hsmall r hr

set_option maxHeartbeats 1200000 in
/-- All observable ports and continuation inputs along every linked audit path
are polynomially bounded by the original entry length. -/
theorem linkedAuditWidth_bound {m : Nat} (P : PrimeSpace) (valid : BasicSpec.validArity P m)
    (points : List P.Point) (history : List LinkedReply) (stage : AuditSchedule)
    (reached : followLinkedAudit (linkedAudit P points) history = some stage) :
    let entry := linkedBatchInput P points
    let saved := linkedAuditSaved entry history
    let bound := linkedAuditWidth m entry.length
    history.length ≤ bound ∧ saved.length ≤ bound ∧
    (portWord (linkedAuditPort entry history stage)).length ≤ bound ∧
    (match stage with
      | .ask _ _ _ => ∀ b : Bool, (b :: saved).length ≤ bound
      | .scalar p _ _ _ _ _ =>
        ∀ (reply : Word) (value : ZMod p), readScalarResult p reply = some value →
          (pairWords reply saved).length ≤ bound
      | _ => True) := by
  let entry := linkedBatchInput P points
  let saved := linkedAuditSaved entry history
  let valued := auditedValueWidth m entry.length
  let cap := auditedCapacity m entry.length
  have hm := valid.1
  obtain ⟨hlen, hsafe, hsmall⟩ := follow_safe hm (linkedAudit_safe m P valid points) reached
  change history.length ≤ cap at hlen
  have hs := (linkedAuditSaved_length_le m entry history hsmall).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * m + 5) hlen) _) _)
  change saved.length ≤ 2 * entry.length + (2 * m + 5) * cap + 3 at hs
  have hb : linkedAuditWidth m entry.length =
      2 * valued + 2 * entry.length + (2 * m + 5) * cap + 10 * m + 24 := rfl
  have hcap : cap ≤ (2 * m + 5) * cap := by
    simpa using Nat.mul_le_mul_right cap (show 1 ≤ 2 * m + 5 by omega)
  have hstage : ∃ remain, LinkedSafe m valued stage remain := ⟨_, hsafe⟩
  clear hsafe
  obtain ⟨remain, hsafe⟩ := hstage
  change history.length ≤ linkedAuditWidth m entry.length ∧
    saved.length ≤ linkedAuditWidth m entry.length ∧ _ ∧ _
  rw [hb]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · cases hsafe with
    | done result count small =>
      change result.length ≤ valued at small
      simp only [linkedAuditPort, portWord, List.length_cons]
      omega
    | ask small tail =>
      rename_i point next k
      change point.length ≤ valued at small
      have hword : (portWord (linkedAuditPort entry history (.ask none point next))).length =
          2 + (2 * 1 + 1 + (2 * point.length + 1 + saved.length)) := by
        simp [linkedAuditPort, portWord, pairWords_length, encodeSelection, saved]
        omega
      rw [hword]
      omega
    | @field p hp op a b next k hd tail =>
      have size := (auditedScalar_sizes m p hm hp hd op a b).1
      have hword : (portWord (linkedAuditPort entry history (.scalar p hp op a b next))).length =
          3 + (2 * (Request.field p hp op a b).encode.length + 1 + saved.length) := by
        simp only [linkedAuditPort, portWord, List.length_cons, pairWords_length]
        rw [← show saved = linkedAuditSaved entry history from rfl]
        omega
      rw [hword]
      omega
  · cases hsafe with
    | done => trivial
    | ask =>
      intro b
      change saved.length + 1 ≤ _
      omega
    | @field p hp op a b next k hd tail =>
      intro reply value parsed
      have hp_le := Nat.le_of_dvd (by omega : 0 < m - 1) hd
      have size := LinkedField.resultWidth_of_parsed (m := m) (by omega) parsed
      rw [pairWords_length]
      change 2 * reply.length + 1 + saved.length ≤ _
      omega

end TopicsUA.CSP.Runtime.AffineRecoveryWords.Recovery

namespace TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

open Affine AffineRecoveryWordsSpec
open TimeModelSpec (Word unary)
open FieldArithmeticSpec (encodeSpace encodeVector)
open AffineRecoveryMoveWordsSpec (MovesAgreement alternatives encodeMoves)
open MembershipQuerySpec (moves)
open Recovery (keptReplies LinkedReply followLinkedAudit linkedAuditPort linkedAuditSaved)
open LinkedField

theorem equation_agrees {m : Nat} (hm : 3 ≤ m) (agrees : MovesAgreement) :
    EquationAgreement m (equation m) := by
  intro P valid anchor replies length fields entry history stage reached
  have altLength : (alternatives anchor).length = replies.length := by
    rw [length, ← agrees anchor, List.length_map]
  have first := firstMovePrime_encode agrees anchor replies altLength
  unfold equation
  simp only [first]
  cases hits : keptReplies true replies (moves anchor) with
  | nil =>
    rw [hits] at reached
    cases fields with
    | nil =>
      have hstage : AuditSchedule.done [false] = stage := by
        simpa [auditReadEquation, encodeRecovery, followLinkedAudit] using reached
      subst stage
      simp [noEquation, linkedAuditPort]
    | cons word fields =>
      simp [auditReadEquation, followLinkedAudit] at reached
  | cons hit hitsTail =>
    rw [hits] at reached
    let p := hit.1.1
    let inputs (i : Fin (P.dimension p)) :=
      ((hit :: hitsTail).find? (fun entry => decide (entry.1 = ⟨p, i⟩))).map fun entry =>
        (anchor p i, entry.2 p i)
    have plan := prepareCoefficients_plan agrees anchor p replies altLength
    simp only [hits] at plan
    have plan' : prepareCoefficients p.val (P.dimension p) (encodeMoves anchor) replies =
        encodePlan (coefficientOperands inputs) := plan
    have agreement := replayAuditReadEquation_agrees hm valid anchor hit hitsTail
      fields entry history stage reached
    change ((replayCoefficients m (unary p.val) (coefficientOperands inputs) (fieldHistory fields) []).map
      (fieldPort (fun coeff => true :: (unary p.val ++ coeff ++ coefficientBlock (anchor p)))
        (linkedAuditSaved entry history))) = some (linkedAuditPort entry history stage) at agreement
    simp only [List.head?_cons, Option.map_some, Option.getD_some, solvePrime, AnchorBlock.get_encode,
      solveBlock, unaryNumber_encode, Replay.actualPort]
    change ((Replay.result (Replay.run m (P.dimension p, unary p.val,
      prepareCoefficients p.val (P.dimension p) (encodeMoves anchor) replies, fieldHistory fields, []))).map
        (fieldPort (fun coeff => true :: (unary p.val ++ coeff ++ coefficientBlock (anchor p)))
          (linkedAuditSaved entry history))).getD (.done [false]) = _
    rw [plan', Replay.run_encodePlan, agreement, Option.getD_some]

end TopicsUA.CSP.Runtime.AffineRecoveryWords.LinkedMachine

namespace TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords

open AffineRecoveryWords

theorem linkedWords : AffineRecoveryLinkedWordsSpec.LinkedWords := by
  intro m hm
  obtain ⟨runMoves, movesTime, movesExact⟩ := AffineRecoveryMoveWords.moveWords m hm
  let equation := AffineRecoveryWords.LinkedMachine.equation m
  have eqTime := LinkedMachine.equation_time m
  have eqAgrees := LinkedMachine.equation_agrees hm AffineRecoveryMoveWords.movesAgreement
  refine ⟨Entry.startLinked m, LinkedMachine.resumeBool m runMoves equation,
    LinkedMachine.resumeScalar m runMoves equation,
    Entry.startLinked_time hm,
    LinkedMachine.resumeBool_time hm movesTime eqTime,
    LinkedMachine.resumeScalar_time hm movesTime eqTime, ?_, ?_, ?_, ?_⟩
  · intro P valid points
    exact Entry.startLinked_agrees valid points
  · intro P valid points history selection point next reached b
    exact LinkedMachine.resumeBool_agrees m runMoves equation
      AffineRecoveryMoveWords.indexWords AffineRecoveryMoveWords.movesAgreement movesExact eqAgrees
      P valid points history selection point next reached b
  · intro P valid points history p hp op a b next reached reply value parsed
    exact LinkedMachine.resumeScalar_agrees m runMoves equation
      AffineRecoveryMoveWords.indexWords AffineRecoveryMoveWords.movesAgreement movesExact eqAgrees
      P valid points history p hp op a b next reached reply value parsed
  · obtain ⟨ports, hports⟩ := Recovery.linkedAuditWidth_poly m
    obtain ⟨moves, _⟩ := Recovery.transientMoves_bound AffineRecoveryMoveWords.recordWidths m hm
    refine ⟨ports + moves, ?_⟩
    intro P valid points history stage reached
    dsimp only
    have widths := Recovery.linkedAuditWidth_bound P valid points history stage reached
    have widen : Recovery.linkedAuditWidth m (AffineRecoveryWordsSpec.linkedBatchInput P points).length ≤
        (ports + moves).eval (AffineRecoveryWordsSpec.linkedBatchInput P points).length := by
      rw [hports]
      simp
    refine ⟨widths.1.trans widen, widths.2.1.trans widen, widths.2.2.1.trans widen, ?_⟩
    have continuation := widths.2.2.2
    cases stage with
    | done | seed => trivial
    | ask =>
      intro bit
      exact (continuation bit).trans widen
    | scalar =>
      intro reply value parsed
      exact (continuation reply value parsed).trans widen

end TopicsUA.CSP.Runtime.AffineRecoveryLinkedWords
