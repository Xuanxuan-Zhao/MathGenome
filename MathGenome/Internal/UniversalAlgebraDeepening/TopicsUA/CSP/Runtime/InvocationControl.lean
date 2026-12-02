import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.InvocationControl
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineWeakeningWords
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
import Batteries.Tactic.OpenPrivate

namespace TopicsUA.CSP.Runtime.InvocationControl

open TimeModelSpec (Word separatePair pairWords unpairWords optionalPair polyTime)
open OracleDriverSpec (Observation Transition Route Start Level)
open FrameWordScansSpec (readSeparatePair)
open FiniteDecisionSpec (Frame arityBounded RankLess RankLE)
open InvocationControlSpec (StateRoundTrip StartInitial StepEntry StepConsistency StepAffine
  ResumeConsistency ResumeAffine FinishAnswer FinishAffine FinishRestart QueryPacketFrame
  RouteFrame WordLengths DecisionProgramVerified)

universe u v

abbrev State := InvocationControlSpec.State
abbrev stateWord := InvocationControlSpec.stateWord
abbrev readState := InvocationControlSpec.readState
abbrev entryWord := InvocationControlSpec.entryWord
abbrev queryPacket := InvocationControlSpec.queryPacket
abbrev start := InvocationControlSpec.start
abbrev finishConsistency := InvocationControlSpec.finishConsistency
abbrev step := InvocationControlSpec.step
abbrev resume := InvocationControlSpec.resume
abbrev routeReply := @InvocationControlSpec.routeReply
abbrev route := @InvocationControlSpec.route
abbrev program := InvocationControlSpec.program
abbrev decisionProgram := @InvocationControlSpec.decisionProgram

/-- The continuation code is self-delimiting, and the final word is the
unmodified remainder. -/
theorem readState_exact (word : Word) (state : State) :
    readState word = some state ↔ word = stateWord state := by
  have pairExact := FrameWordScans.separatePairCodec
  constructor
  · intro read
    match word with
    | [] | [true] => simp [InvocationControlSpec.readState] at read
    | false :: origin =>
      cases Option.some.inj read
      rfl
    | true :: false :: body =>
      obtain ⟨⟨origin, continuation⟩, houter, hread⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨⟨current, saved⟩, hinner, hstate⟩ := Option.bind_eq_some_iff.mp hread
      cases Option.some.inj hstate
      rw [(pairExact _ _ _).mp houter, (pairExact _ _ _).mp hinner]
      rfl
    | true :: true :: body =>
      obtain ⟨⟨origin, saved⟩, hpair, hstate⟩ := Option.bind_eq_some_iff.mp read
      cases Option.some.inj hstate
      rw [(pairExact _ _ _).mp hpair]
      rfl
  · rintro rfl
    have read (x y : Word) : readSeparatePair (separatePair (x, y)) = some (x, y) :=
      (pairExact _ _ _).mpr rfl
    cases state <;> simp [InvocationControlSpec.readState, InvocationControlSpec.stateWord, read]

@[simp] theorem readState_stateWord (state : State) : readState (stateWord state) = some state :=
  (readState_exact _ _).mpr rfl

theorem stateWord_length (state : State) : (stateWord state).length =
    match state with
    | .entry origin => origin.length + 1
    | .consistency origin current saved => 2 * origin.length + 2 * current.length + saved.length + 4
    | .affine origin saved => 2 * origin.length + saved.length + 3 := by
  cases state <;> simp only [InvocationControlSpec.stateWord, List.length_cons, TopicsUA.CSP.separatePair_length] <;> omega

theorem queryPacket_length (origin raw : Word) :
    (queryPacket origin raw).length = 2 * (raw.length - 3) + origin.length + 4 := by
  change ([false, false, false] ++ pairWords (raw.drop 3) origin).length = _
  rw [List.length_append, TopicsUA.CSP.pairWords_length, List.length_drop]
  change 3 + (2 * (raw.length - 3) + 1 + origin.length) = _
  omega

theorem queryPacket_payload (origin raw : Word) :
    unpairWords ((queryPacket origin raw).drop 3) = some (raw.drop 3, origin) := by
  change unpairWords (pairWords (raw.drop 3) origin) = _
  exact TopicsUA.CSP.unpairWords_pair _ _

private theorem field_length (word : Word) : (OracleDriverSpec.field word).length = 2 * word.length + 1 := by
  change (separatePair (word, [])).length = _
  simp [TopicsUA.CSP.separatePair_length]

theorem observationFields_length (observations : List Observation) :
    (OracleDriverSpec.observationFields observations).length =
      (observations.map fun o => 2 * o.word.length + o.delay + 3).sum + 1 := by
  induction observations with
  | nil => rfl
  | cons first rest ih =>
    simp only [OracleDriverSpec.observationFields, List.length_cons, List.length_append,
      field_length, TimeModelSpec.unary, List.length_replicate, List.length_nil, ih,
      List.map_cons, List.sum_cons]
    omega

theorem transitionWord_length (out : Transition) : (OracleDriverSpec.transitionWord out).length =
    match out with
    | .continue os saved => (os.map fun o => 2 * o.word.length + o.delay + 3).sum + saved.length + 3
    | .query raw saved => 2 * raw.length + saved.length + 3
    | .return _ => 2 := by
  cases out <;> simp only [OracleDriverSpec.transitionWord, List.length_cons, List.length_nil,
    List.length_append, field_length, observationFields_length] <;> omega

theorem routeWord_length {depth : Nat} {l : Level depth} (out : Route l) :
    (OracleDriverSpec.routeWord out).length =
      match out with
      | .direct _ => 2
      | .child lower entry => lower.val + entry.length + 2 := by
  cases out <;> simp only [OracleDriverSpec.routeWord, List.length_cons, List.length_append,
    TimeModelSpec.unary, List.length_replicate, List.length_nil]
  omega

theorem startWord_length (out : Start) : (OracleDriverSpec.startWord out).length =
    match out with
    | .direct _ => 2
    | .invoke entry => entry.length + 1 := by
  cases out <;> rfl

theorem replyArgument_length (reply : Bool) (saved : Word) :
    (OracleDriverSpec.replyArgument (reply, saved)).length = saved.length + 1 := rfl


theorem stateRoundTrip : StateRoundTrip :=
  ⟨readState_stateWord, fun input state h => (readState_exact input state).mp h |>.symm⟩

theorem startInitial : StartInitial.{u,v} := by
  intro L B inst symbols m w rel number input
  unfold InvocationControlSpec.start FrameEncodingSpec.initialFrame
  cases h : TimeModelSpec.decodeInstance symbols input with
  | none => rfl
  | some I =>
    cases hnorm : (FiniteDecisionSpec.templateFrame B rel (w := w) I).normalize <;>
      simp [hnorm, FrameEncodingSpec.frameReply, InvocationControlSpec.entryWord,
        InvocationControlSpec.stateWord]

theorem stepEntry : StepEntry := by
  intro p M restart origin
  change step p M restart (stateWord (.entry origin)) = _
  simp only [step, InvocationControlSpec.step, readState_stateWord]

theorem stepConsistency : StepConsistency := by
  intro p M restart origin current saved
  simp only [InvocationControlSpec.step, readState_stateWord]

theorem stepAffine : StepAffine := by
  intro p M restart origin saved
  simp only [InvocationControlSpec.step, readState_stateWord]

theorem resumeConsistency : ResumeConsistency := by
  intro p M origin current saved reply
  simp only [InvocationControlSpec.resume, readState_stateWord]

theorem resumeAffine : ResumeAffine := by
  intro p M origin saved reply
  simp only [InvocationControlSpec.resume, readState_stateWord]

theorem finishAnswer : FinishAnswer := by
  intro p M restart origin current b
  rfl

theorem finishAffine : FinishAffine.{u} := by
  intro A finite order m w number p M restart origin current S
  rfl

theorem finishRestart : FinishRestart.{u} := by
  intro A finite order m w number p M k origin S raw hS hraw
  have h := (FrameEncoding.controlCorrespondence number k S raw hS hraw).2.2.2
  change (match FrameEncodingSpec.restartFrame number w k
      (pairWords (FrameEncodingSpec.frameWord number raw) (FrameEncodingSpec.frameWord number S)) with
    | true :: next => Transition.continue [] (stateWord (.consistency origin next (p.start next)))
    | _ => Transition.return false) = _
  rw [h]
  cases hnorm : raw.normalize with
  | none => rfl
  | some T =>
    by_cases ht : T.totalSize < S.totalSize ∧ RankLE (T.rank k) (S.rank k) <;>
      simp [ht, FrameEncodingSpec.frameReply]

theorem queryPacketFrame : QueryPacketFrame.{u} := by
  intro A finite order m w number S raw
  rfl

theorem routeFrame : RouteFrame.{u} := by
  intro A finite order m w number k depth l S raw hS hraw
  have h := (FrameEncoding.controlCorrespondence number k S raw hS hraw).2.2.1
  change routeReply l
    (FrameEncodingSpec.queryFrame number w k
      (pairWords (FrameEncodingSpec.frameWord number raw) (FrameEncodingSpec.frameWord number S))) = _
  rw [h]
  cases hnorm : raw.normalize with
  | none => rfl
  | some T =>
    cases hb : T.baseCase with
    | some b => simp [hb, routeReply, InvocationControlSpec.routeReply]
    | none =>
      by_cases he : RankLess (T.rank k) (S.rank k) <;>
        simp [hb, he, routeReply, InvocationControlSpec.routeReply,
          InvocationControlSpec.entryWord]

theorem wordLengths : WordLengths := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro origin
    simpa [InvocationControlSpec.entryWord, Nat.add_comm] using stateWord_length (.entry origin)
  · intro origin current saved
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      stateWord_length (.consistency origin current saved)
  · intro origin saved
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using stateWord_length (.affine origin saved)
  · intro origin raw
    rw [queryPacket_length, List.length_drop]
    omega
  · intro origin raw
    rw [queryPacket_length]
    omega
  · intro origin
    change (stateWord (.entry origin)).length + 1 = _
    have h := stateWord_length (.entry origin)
    dsimp only at h
    omega
  · intro os saved
    simp only [transitionWord_length, observationFields_length]
    omega
  · intro raw saved
    simp only [transitionWord_length]
    omega
  · intro reply saved
    rw [replyArgument_length]
    omega
  · intro depth l lower origin
    change (OracleDriverSpec.routeWord (.child lower (stateWord (.entry origin)))).length = _
    simp only [routeWord_length, stateWord_length]
    omega

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

section RoutingTime

open TimeModelSpec (polyTime unary)
open FrameWordScans (polyTime_comp)

private def startHeader : Word → Option Word
  | [true] => some [false]
  | _ => none

private theorem startHeader_time :
    polyTime id id (FrameEncoding.BoundedPrefix.reply 1 startHeader) := by
  apply FrameEncoding.BoundedPrefix.time 1 1
  intro bits answer _ found
  match bits with
  | [true] => simp [startHeader] at found; simp [← found]
  | [] | [false] | _ :: _ :: _ => simp [startHeader] at found

theorem start_time {initial : Word → Word} (time : polyTime id id initial) :
    polyTime id OracleDriverSpec.startWord (start initial) := by
  have h := polyTime_comp (polyTime_comp time startHeader_time)
    (FrameEncoding.ControlSummary.replyOr_polyTime [false, false])
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro input
  change OracleDriverSpec.startWord (start initial input) =
    FrameEncoding.ControlSummary.replyOr [false, false]
      (FrameEncoding.BoundedPrefix.reply 1 startHeader (initial input))
  cases hx : initial input with
  | nil => simp [InvocationControlSpec.start, hx, OracleDriverSpec.startWord, FrameEncoding.ControlSummary.replyOr,
      FrameEncoding.BoundedPrefix.reply, FrameEncoding.BoundedPrefix.read,
      FrameEncoding.BoundedPrefix.readFrom, startHeader]
  | cons bit tail =>
    cases bit <;> simp [InvocationControlSpec.start, hx, OracleDriverSpec.startWord, InvocationControlSpec.stateWord,
      FrameEncoding.ControlSummary.replyOr, FrameEncoding.BoundedPrefix.reply,
      FrameEncoding.BoundedPrefix.read, FrameEncoding.BoundedPrefix.readFrom, startHeader]

private def skippedHeader : Word → Option Word
  | [_ , _, _] => some []
  | _ => none

private theorem dropHeader_time : polyTime id id (fun input : Word => input.drop 3) := by
  have h : polyTime id id (FrameEncoding.BoundedPrefix.reply 3 skippedHeader) :=
    FrameEncoding.BoundedPrefix.time 3 0 skippedHeader (by
      intro bits answer _ found
      match bits with
      | [_, _, _] => simp [skippedHeader] at found; simp [← found]
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp [skippedHeader] at found)
  have comp := polyTime_comp h FrameEncoding.QueryDispatch.stripTime
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ comp
  intro input
  match input with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ => rfl

private def routeHeader (level : Nat) : Word → Option Word
  | [true] =>
    if 0 < level then some (true :: (unary (level - 1) ++ [false])) else none
  | [false, answer] => some [false, answer]
  | _ => none

private theorem routeHeader_time (level : Nat) :
    polyTime id id (FrameEncoding.BoundedPrefix.reply 2 (routeHeader level)) := by
  apply FrameEncoding.BoundedPrefix.time 2 (level + 4)
  intro bits answer _ found
  match bits with
  | [true] =>
    by_cases positive : 0 < level
    · simp only [routeHeader, positive, ite_true, Option.some.injEq] at found
      subst answer
      simp only [List.length_cons, List.length_append, unary, List.length_replicate,
        List.length_nil]
      omega
    · simp [routeHeader, positive] at found
  | [false, bit] => simp [routeHeader] at found; simp [← found]
  | [] | [false] | true :: _ :: [] | _ :: _ :: _ :: _ => simp [routeHeader] at found

private theorem routeHeader_exact {depth : Nat} (level : Level depth) (input : Word)
    (shape : (∃ answer, input = [false, answer]) ∨ ∃ child, input = true :: child) :
    OracleDriverSpec.routeWord (routeReply level input) =
      FrameEncoding.ControlSummary.replyOr [false, false] (FrameEncoding.QueryDispatch.strip
        (FrameEncoding.BoundedPrefix.reply 2 (routeHeader level.val) input)) := by
  rcases shape with ⟨answer, rfl⟩ | ⟨child, rfl⟩
  · rfl
  · by_cases positive : 0 < level.val
    · simp [InvocationControlSpec.routeReply, OracleDriverSpec.routeWord, InvocationControlSpec.stateWord, positive, routeHeader,
        FrameEncoding.BoundedPrefix.reply, FrameEncoding.BoundedPrefix.read,
        FrameEncoding.BoundedPrefix.readFrom, FrameEncoding.QueryDispatch.strip,
        FrameEncoding.RetainedPair.nextArgument, FrameEncoding.ControlSummary.replyOr,
        List.append_assoc]
    · match child with
      | [] | _ :: _ =>
        simp [InvocationControlSpec.routeReply, OracleDriverSpec.routeWord, positive, routeHeader,
          FrameEncoding.BoundedPrefix.reply, FrameEncoding.BoundedPrefix.read,
          FrameEncoding.BoundedPrefix.readFrom, FrameEncoding.QueryDispatch.strip,
          FrameEncoding.RetainedPair.nextArgument, FrameEncoding.ControlSummary.replyOr]

theorem route_time {depth : Nat} (level : Level depth) {query : Word → Word}
    (time : polyTime id id query)
    (shape : ∀ input, (∃ answer, query input = [false, answer]) ∨
      ∃ child, query input = true :: child) :
    polyTime id OracleDriverSpec.routeWord (route query level) := by
  have h := polyTime_comp (polyTime_comp (polyTime_comp dropHeader_time time)
      (routeHeader_time level.val)) FrameEncoding.QueryDispatch.stripTime
  have comp := polyTime_comp h (FrameEncoding.ControlSummary.replyOr_polyTime [false, false])
  apply FrameEncoding.RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ comp
  intro input
  exact routeHeader_exact level _ (shape (input.drop 3))

theorem queryFrame_shape (number : A ≃ Fin (Fintype.card A)) (k : Nat)
    (input : Word) :
    (∃ answer, FrameEncodingSpec.queryFrame number w k input = [false, answer]) ∨
      ∃ child, FrameEncodingSpec.queryFrame number w k input = true :: child := by
  unfold FrameEncodingSpec.queryFrame
  split
  · exact Or.inl ⟨false, rfl⟩
  · split
    · split
      · exact Or.inl ⟨_, rfl⟩
      · split
        · exact Or.inr ⟨_, rfl⟩
        · exact Or.inl ⟨false, rfl⟩
    · exact Or.inl ⟨false, rfl⟩

end RoutingTime


section ResumeTime

open OracleDriverSpec (replyArgument)
open FrameWordScansSpec (readSeparatePair)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode runOptional)
open Runtime.AffineWeakeningWords.Input (readSeparatePairTime)
open Runtime.AffineRecoveryWords (stripWirePrefix stripWirePrefix_time stripWirePrefix_exact)

open private productWord resultWord first_time second_time pair_time append_time
  withLeft_time optionDefault_time encode_value_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

private theorem resultWordSeparatePair : resultWord separatePair = optionalPair := by
  funext p
  cases p <;> rfl

private theorem resumePayloadPair_time {routine : Bool × Word → Word}
    (timed : polyTime replyArgument id routine) (reply : Bool) :
    polyTime separatePair separatePair (fun p : Word × Word => (p.1, routine (reply, p.2))) := by
  have harg : polyTime (id : Word → Word) replyArgument (fun w => (reply, w)) :=
    reencode (eb := (id : Word → Word)) (id : Word → Word) (fun _ => rfl) (fun _ => rfl) (FrameEncoding.TableReplyParts.prependTime [reply])
  exact pair_time (first_time id id)
    (polyTime_comp (second_time id id) (polyTime_comp harg timed))

private def resumeAffinePayload (routine : Bool × Word → Word) (reply : Bool) (body : Word) : Word :=
  ((readSeparatePair body).map (fun (origin, saved) => stateWord (.affine origin (routine (reply, saved))))).getD []

private theorem resumeAffinePayload_time {routine : Bool × Word → Word}
    (timed : polyTime replyArgument id routine) (reply : Bool) :
    polyTime id id (resumeAffinePayload routine reply) := by
  have out : polyTime separatePair id
      (fun p : Word × Word => stateWord (.affine p.1 (routine (reply, p.2)))) :=
    have h := polyTime_comp (encode_value_time (resumePayloadPair_time timed reply)) (FrameEncoding.TableReplyParts.prependTime [true, true])
    h
  have parsed := readSeparatePairTime
  rw [← resultWordSeparatePair] at parsed
  exact polyTime_comp parsed (optionDefault_time out)

private def resumeConsistencyPayload (routine : Bool × Word → Word) (reply : Bool) (body : Word) : Word :=
  ((do
    let (origin, tail) ← readSeparatePair body
    let (current, saved) ← readSeparatePair tail
    some (stateWord (.consistency origin current (routine (reply, saved)))))).getD []

private theorem resumeConsistencyPayload_time {routine : Bool × Word → Word}
    (timed : polyTime replyArgument id routine) (reply : Bool) :
    polyTime id id (resumeConsistencyPayload routine reply) := by
  have parsed := readSeparatePairTime
  rw [← resultWordSeparatePair] at parsed
  have inner : polyTime separatePair (resultWord (productWord id separatePair))
      (fun p : Word × Word => (readSeparatePair p.2).map (Prod.mk p.1)) :=
    withLeft_time (first_time id id) (polyTime_comp (second_time id id) parsed)
  have mapped : polyTime (productWord id separatePair) (productWord id separatePair)
      (fun p : Word × Word × Word => (p.1, (p.2.1, routine (reply, p.2.2)))) :=
    pair_time (first_time id separatePair)
      (polyTime_comp (second_time id separatePair) (resumePayloadPair_time timed reply))
  have out : polyTime (productWord id separatePair) id
      (fun p : Word × Word × Word => stateWord (.consistency p.1 p.2.1 (routine (reply, p.2.2)))) :=
    have h := polyTime_comp (encode_value_time mapped) (FrameEncoding.TableReplyParts.prependTime [true, false])
    h
  have onParsed := polyTime_comp inner (optionDefault_time out)
  have run := polyTime_comp parsed (optionDefault_time onParsed)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ run
  intro body
  unfold resumeConsistencyPayload Function.comp
  simp only [id_eq]
  cases h : readSeparatePair body with
  | none => rfl
  | some p =>
    obtain ⟨origin, tail⟩ := p
    cases h' : readSeparatePair tail with
    | none => simp [h']
    | some q => cases q; simp [h']

private def afterResumePrefix (expectedReply phase : Bool) (f : Word → Word) (w : Word) : Word :=
  ((stripWirePrefix [expectedReply, true, phase] w).map f).getD []

private theorem afterResumePrefix_time (expectedReply phase : Bool) {f : Word → Word}
    (hf : polyTime id id f) : polyTime id id (afterResumePrefix expectedReply phase f) :=
  polyTime_comp (stripWirePrefix_time _) (optionDefault_time hf)

private theorem stripResumePrefix (wanted phase delivered : Bool) (saved : Word) :
    stripWirePrefix [wanted, true, phase] (delivered :: saved) =
      if wanted = delivered then
        match saved with
        | true :: tag :: body => if phase = tag then some body else none
        | _ => none
      else none := by
  have characterize (body : Word) :
      stripWirePrefix [wanted, true, phase] (delivered :: saved) = some body ↔
        wanted = delivered ∧ saved = true :: phase :: body := by
    rw [stripWirePrefix_exact]
    simp only [List.cons_append, List.nil_append, List.cons.injEq]
    rw [@eq_comm Bool delivered wanted]
  apply Option.ext
  intro body
  rw [characterize]
  by_cases h : wanted = delivered
  · simp only [h, ite_true, true_and]
    cases saved with
    | nil => simp
    | cons bit rest =>
      cases bit <;> cases rest with
      | nil => simp
      | cons tag payload =>
        cases tag <;> cases phase <;> simp [eq_comm]
  · simp [h]

theorem resume_time (consistency : ConsistencyStageSpec.Program)
    (affine : Runtime.AffineStageSpec.Machine) (installed : ConsistencyStageSpec.Installed consistency) :
    polyTime replyArgument id (resume consistency affine) := by
  have c : polyTime replyArgument id consistency.resume :=
    ⟨installed.resume.code, ⟨installed.resume.finiteAlphabet⟩⟩
  have a : polyTime replyArgument id affine.resume :=
    ⟨affine.resumeCode.code, ⟨affine.resumeCode.finiteAlphabet⟩⟩
  have merged := append_time
    (append_time (afterResumePrefix_time false false (resumeConsistencyPayload_time c false))
      (afterResumePrefix_time true false (resumeConsistencyPayload_time c true)))
    (append_time (afterResumePrefix_time false true (resumeAffinePayload_time a false))
      (afterResumePrefix_time true true (resumeAffinePayload_time a true)))
  apply reencode replyArgument (fun _ => rfl) ?_ merged
  rintro ⟨reply, saved⟩
  simp only [id_eq, replyArgument, afterResumePrefix, stripResumePrefix]
  cases saved with
  | nil => cases reply <;> rfl
  | cons bit rest =>
    cases bit with
    | false => cases reply <;> rfl
    | true =>
      cases rest with
      | nil => cases reply <;> rfl
      | cons tag body =>
        cases tag <;> cases reply <;>
          simp [InvocationControlSpec.resume, InvocationControlSpec.readState, resumeAffinePayload, resumeConsistencyPayload] <;>
          cases h : readSeparatePair body with
          | none => rfl
          | some p =>
            obtain ⟨origin, tail⟩ := p
            simp only [Option.bind_some, Option.map_some, Option.getD_some] <;>
              cases h' : readSeparatePair tail <;> rfl

end ResumeTime

namespace TransitionSplit

open TimeModelSpec (Word unary separatePair optionalPair polyTime)
open OracleDriverSpec (Observation observationFields field)
open FrameWordScansSpec
open Function (update)
open Turing
open Polynomial (C X)

set_option backward.isDefEq.respectTransparency false

private inductive Phase
  | observations | observationField | observationBit | delay
  deriving DecidableEq, Fintype

/-- Read the observation list until its final false tag. -/
private def scanBit : Phase → Bool → Option Phase
  | .observations, false => none
  | .observations, true => some .observationField
  | .observationField, false => some .delay
  | .observationField, true => some .observationBit
  | .observationBit, _ => some .observationField
  | .delay, false => some .observations
  | .delay, true => some .delay

private def read (phase : Phase) : Word → Option (Word × Word)
  | [] => none
  | bit :: rest =>
    match scanBit phase bit with
    | none => some ([bit], rest)
    | some phase' => (read phase' rest).map fun (bits, saved) => (bit :: bits, saved)

def observations : Word → Option (Word × Word) := read .observations

private theorem read_delay (n : Nat) (input : Word) :
    read .delay (unary n ++ input) =
      (read .observations input).map fun (bits, saved) => (unary n ++ bits, saved) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append] at *
    rw [read, show scanBit .delay true = some .delay from rfl]
    dsimp only
    rw [ih]
    cases read .observations input <;> rfl

private theorem read_field (word input : Word) :
    read .observationField (field word ++ input) =
      (read .delay input).map fun (bits, saved) => (field word ++ bits, saved) := by
  induction word with
  | nil => rfl
  | cons bit word ih =>
    change read .observationField (true :: bit :: (field word ++ input)) = _
    rw [read, show scanBit .observationField true = some .observationBit from rfl]
    dsimp only
    rw [read, show scanBit .observationBit bit = some .observationField from rfl]
    dsimp only
    rw [ih]
    cases read .delay input <;> rfl

@[simp] theorem observations_exact (os : List Observation) (saved : Word) :
    observations (observationFields os ++ saved) = some (observationFields os, saved) := by
  unfold observations
  induction os with
  | nil => rfl
  | cons o os ih =>
    change read .observations
      (true :: (field o.word ++ unary o.delay ++ observationFields os ++ saved)) = _
    rw [read, show scanBit .observations true = some .observationField from rfl]
    dsimp only
    simp only [List.append_assoc]
    rw [read_field, read_delay, ih]
    simp [observationFields, List.append_assoc]

private inductive Port
  | input | buffer | consumed | output
  deriving DecidableEq, Fintype

private inductive Label
  | read (phase : Phase)
  | putTag (next : Option Phase) (bit : Bool)
  | putBit (next : Option Phase) (bit : Bool)
  | reverseRest | outputRest | separator | outputBody | success | reject | halt
  deriving DecidableEq, Fintype

private def nextLabel : Option Phase → Label
  | none => .reverseRest
  | some phase => .read phase

private def code : Label → Instruction Port Label
  | .read phase => .pop .input fun
    | none => .reject
    | some bit => .putTag (scanBit phase bit) bit
  | .putTag next bit => .push .consumed true (.putBit next bit)
  | .putBit next bit => .push .consumed bit (nextLabel next)
  | .reverseRest => .transfer .input .buffer (by decide) .outputRest
  | .outputRest => .transfer .buffer .output (by decide) .separator
  | .separator => .push .output false .outputBody
  | .outputBody => .transfer .consumed .output (by decide) .success
  | .success => .push .output true .halt
  | .reject => .discard .consumed .halt
  | .halt => .stop

private def stock (input buffer consumed output : Word) : Port → Word
  | .input => input
  | .buffer => buffer
  | .consumed => consumed
  | .output => output

private def cfg (label : Option Label) (reg : Option Bool)
    (input buffer consumed output : Word) : Config Port Label :=
  ⟨label, reg, stock input buffer consumed output⟩

@[simp] private theorem update_input (i b c o next : Word) :
    update (stock i b c o) Port.input next = stock next b c o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_buffer (i b c o next : Word) :
    update (stock i b c o) Port.buffer next = stock i next c o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_consumed (i b c o next : Word) :
    update (stock i b c o) Port.consumed next = stock i b next o := by
  funext k; cases k <;> rfl

@[simp] private theorem update_output (i b c o next : Word) :
    update (stock i b c o) Port.output next = stock i b c next := by
  funext k; cases k <;> rfl

private def outputFrom (acc : Word) : Option (Word × Word) → Word
  | none => []
  | some p => true :: (acc.reverse ++ separatePair p)

private theorem transfer_rest (input acc : Word) (reg : Option Bool) :
    Runs code (cfg (some .reverseRest) reg input [] acc [])
      (cfg (some .separator) none [] [] acc input) (2 * input.length + 2) := by
  have h1 := transfer_runs code Label.reverseRest Label.outputRest Port.input Port.buffer
    (by decide) rfl (stock input [] acc []) reg
  have h2 := transfer_runs code Label.outputRest Label.separator Port.buffer Port.output
    (by decide) rfl (stock [] input.reverse acc []) none
  have a : ExactRuns code (cfg (some .reverseRest) reg input [] acc [])
      (cfg (some .outputRest) none [] input.reverse acc []) (input.length + 1) := by
    simpa [cfg, stock] using h1
  have b : ExactRuns code (cfg (some .outputRest) none [] input.reverse acc [])
      (cfg (some .separator) none [] [] acc input) (input.length + 1) := by
    simpa [cfg, stock] using h2
  exact (a.append b).bounded (by omega)

private theorem finish (tail acc : Word) (reg : Option Bool) :
    Runs code (cfg (some .reverseRest) reg tail [] acc [])
      (cfg none none [] [] [] (outputFrom acc (some ([], tail))))
      (2 * tail.length + acc.length + 6) := by
  have a := transfer_rest tail acc reg
  have b : Runs code (cfg (some .separator) none [] [] acc tail)
      (cfg (some .outputBody) none [] [] acc (false :: tail)) 1 := by
    exact Runs.one (by simp [cfg, compile, code, stock])
  have c' := transfer_runs code Label.outputBody Label.success Port.consumed Port.output
    (by decide) rfl (stock [] [] acc (false :: tail)) none
  have c : Runs code (cfg (some .outputBody) none [] [] acc (false :: tail))
      (cfg (some .success) none [] [] [] (acc.reverse ++ false :: tail)) (acc.length + 1) := by
    exact (by simpa [cfg, stock] using c'.bounded le_rfl)
  have d : Runs code (cfg (some .success) none [] [] [] (acc.reverse ++ false :: tail))
      (cfg (some .halt) none [] [] [] (outputFrom acc (some ([], tail)))) 1 := by
    exact Runs.one (by simp [cfg, compile, code, outputFrom, separatePair, stock])
  have e : Runs code (cfg (some .halt) none [] [] [] (outputFrom acc (some ([], tail))))
      (cfg none none [] [] [] (outputFrom acc (some ([], tail)))) 1 := by
    exact Runs.one (by simp [cfg, compile, code])
  exact ((((a.append b).append c).append d).append e).mono (by omega)

private theorem scan_empty (phase : Phase) (reg : Option Bool) (acc : Word) :
    Runs code (cfg (some (.read phase)) reg [] [] acc []) (cfg none none [] [] [] []) (acc.length + 3) := by
  have a : Runs code (cfg (some (.read phase)) reg [] [] acc [])
      (cfg (some .reject) none [] [] acc []) 1 := by
    exact Runs.one (by simp [cfg, compile, code, stock])
  have b : Runs code (cfg (some .reject) none [] [] acc [])
      (cfg (some .halt) none [] [] [] []) (acc.length + 1) := by
    have h := discard_runs code Label.reject Label.halt Port.consumed rfl (stock [] [] acc []) none
    simpa [cfg, stock] using h.bounded le_rfl
  have c : Runs code (cfg (some .halt) none [] [] [] []) (cfg none none [] [] [] []) 1 := by
    exact Runs.one (by simp [cfg, compile, code])
  exact ((a.append b).append c).mono (by omega)

private theorem scan_head (phase : Phase) (bit : Bool) (rest acc : Word) (reg : Option Bool) :
    Runs code (cfg (some (.read phase)) reg (bit :: rest) [] acc [])
      (cfg (some (nextLabel (scanBit phase bit))) (some bit) rest [] (bit :: true :: acc) []) 3 := by
  have a : Runs code (cfg (some (.read phase)) reg (bit :: rest) [] acc [])
      (cfg (some (.putTag (scanBit phase bit) bit)) (some bit) rest [] acc []) 1 := by
    exact Runs.one (by simp [cfg, compile, code, stock])
  have b : Runs code (cfg (some (.putTag (scanBit phase bit) bit)) (some bit) rest [] acc [])
      (cfg (some (.putBit (scanBit phase bit) bit)) (some bit) rest [] (true :: acc) []) 1 := by
    exact Runs.one (by simp [cfg, compile, code, stock])
  have c : Runs code (cfg (some (.putBit (scanBit phase bit) bit)) (some bit) rest [] (true :: acc) [])
      (cfg (some (nextLabel (scanBit phase bit))) (some bit) rest [] (bit :: true :: acc) []) 1 := by
    exact Runs.one (by simp [cfg, compile, code, stock])
  exact (a.append b).append c

private theorem outputFrom_map (bit : Bool) (acc : Word) (p : Option (Word × Word)) :
    outputFrom acc (p.map fun (bits, saved) => (bit :: bits, saved)) =
      outputFrom (bit :: true :: acc) p := by
  rcases p with _ | ⟨left, right⟩ <;> simp [outputFrom, separatePair, List.append_assoc]

private theorem scan_run (phase : Phase) (input acc : Word) (reg : Option Bool) :
    Runs code (cfg (some (.read phase)) reg input [] acc [])
      (cfg none none [] [] [] (outputFrom acc (read phase input)))
      (5 * input.length + acc.length + 6) := by
  induction input generalizing phase acc reg with
  | nil =>
    exact (scan_empty phase reg acc).mono (by simp)
  | cons bit tail ih =>
    have hhead := scan_head phase bit tail acc reg
    rw [read]
    cases h : scanBit phase bit with
    | none =>
      rw [h] at hhead
      have hfinish := finish tail (bit :: true :: acc) (some bit)
      have eq := outputFrom_map bit acc (some ([], tail))
      change outputFrom acc (some ([bit], tail)) = _ at eq
      rw [eq]
      exact (hhead.append hfinish).mono (by simp only [List.length_cons]; omega)
    | some phase' =>
      rw [h] at hhead
      rw [outputFrom_map]
      have rest := ih phase' (bit :: true :: acc) (some bit)
      exact (hhead.append rest).mono (by simp only [List.length_cons]; omega)

private theorem init_eq (phase : Phase) (input : Word) :
    initList (machine code Port.input Port.output (.read phase)) input =
      cfg (some (.read phase)) none input [] [] [] := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem halt_eq (phase : Phase) (output : Word) :
    haltList (machine code Port.input Port.output (.read phase)) output =
      cfg none none [] [] [] output := by
  change TM2.Cfg.mk _ _ _ = TM2.Cfg.mk _ _ _
  congr 1
  funext k
  cases k <;> rfl

private theorem read_time (phase : Phase) : polyTime id optionalPair (read phase) := by
  have h : polyTime (id : Word → Word) id (fun input => optionalPair (read phase input)) := by
    apply words_polyTime_of_runs code Port.input Port.output (.read phase)
      (C 5 * X + C 6)
    intro input
    have h := scan_run phase input [] none
    have output : outputFrom [] (read phase input) = optionalPair (read phase input) := by
      cases read phase input <;> rfl
    rw [output] at h
    rw [init_eq, halt_eq]
    simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, List.length_nil, Nat.add_zero] using h
  obtain ⟨M, finite⟩ := h
  let machineCode : TM2ComputableInPolyTime id optionalPair (read phase) :=
    { tm := M.tm
      inputAlphabet := M.inputAlphabet
      outputAlphabet := M.outputAlphabet
      time := M.time
      outputsFun := M.outputsFun }
  exact ⟨machineCode, finite⟩

theorem observations_time : polyTime id optionalPair observations := read_time .observations

end TransitionSplit

namespace TransitionRepack

open TimeModelSpec (Word optionalPair pairWords separatePair polyTime)
open FrameWordScans (polyTime_comp)
open OracleDriverSpec (Observation observationFields field)
open FrameEncoding
open private productWord resultWord resultPair_eq first_time second_time pair_time
  append_time withLeft_time optionDefault_time id_time from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime TableReplyParts.constantTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

def repackContinue {α : Type} (wrap : α × Word → Word) (p : α × Word) : Word :=
  ((TransitionSplit.observations p.2).map fun (observations, saved) =>
    [false, false] ++ observations ++ wrap (p.1, saved)).getD []

def repackQuery {α : Type} (origin : α → Word) (wrap : α × Word → Word) (p : α × Word) : Word :=
  ((FrameWordScansSpec.readSeparatePair p.2).map fun (raw, saved) =>
    [false, true] ++ field (queryPacket (origin p.1) raw) ++ wrap (p.1, saved)).getD []

@[simp] theorem repackContinue_exact {α : Type} (wrap : α × Word → Word)
    (ctx : α) (os : List Observation) (saved : Word) :
    repackContinue wrap (ctx, observationFields os ++ saved) =
      OracleDriverSpec.transitionWord (.continue os (wrap (ctx, saved))) := by
  simp [repackContinue, OracleDriverSpec.transitionWord]

@[simp] theorem repackQuery_exact {α : Type} (origin : α → Word) (wrap : α × Word → Word)
    (ctx : α) (raw saved : Word) :
    repackQuery origin wrap (ctx, field raw ++ saved) =
      OracleDriverSpec.transitionWord (.query (queryPacket (origin ctx) raw) (wrap (ctx, saved))) := by
  have format : field raw ++ saved = separatePair (raw, saved) := by
    simp [OracleDriverSpec.field, TimeModelSpec.separatePair]
  have read := (FrameWordScans.separatePairCodec (separatePair (raw, saved)) raw saved).2 rfl
  simp [repackQuery, format, read, OracleDriverSpec.transitionWord]

theorem queryPacket_time (drop : polyTime (id : Word → Word) id (fun q => q.drop 3)) :
    polyTime separatePair id (fun p : Word × Word => queryPacket p.1 p.2) := by
  have hraw := polyTime_comp (second_time (id : Word → Word) (id : Word → Word)) drop
  have horigin := first_time (id : Word → Word) (id : Word → Word)
  have hpair := polyTime_comp (pair_time hraw horigin) TopicsUA.CSP.pairWords_polyTime
  exact polyTime_comp hpair (TableReplyParts.prependTime [false, false, false])

private theorem field_time : polyTime (id : Word → Word) id field := by
  have h := pair_time id_time (TableReplyParts.constantTime [])
  exact RetainedPair.reencode (eb := productWord (id : Word → Word) id) id
    (fun _ => rfl) (fun _ => rfl) h

private theorem withParsed {α : Type} (ctx : α → Word) {read : Word → Option (Word × Word)}
    (hr : polyTime id optionalPair read) :
    polyTime (productWord ctx (id : Word → Word))
      (resultWord (productWord ctx (productWord (id : Word → Word) (id : Word → Word))))
      (fun p : α × Word => (read p.2).map (Prod.mk p.1)) := by
  have hread : polyTime id (resultWord (productWord (id : Word → Word) (id : Word → Word))) read := by
    rw [resultPair_eq]
    exact hr
  exact withLeft_time (first_time ctx id) (polyTime_comp (second_time ctx id) hread)

private theorem assembleTime {α : Type} (ctx : α → Word) (wrap : α × Word → Word)
    (hw : polyTime (productWord ctx (id : Word → Word)) id wrap) (tag : Word)
    {fieldView : α × (Word × Word) → Word}
    (hf : polyTime (productWord ctx (productWord (id : Word → Word) (id : Word → Word))) id fieldView) :
    polyTime (productWord ctx (productWord (id : Word → Word) (id : Word → Word))) id
      (fun p : α × (Word × Word) => tag ++ fieldView p ++ wrap (p.1, p.2.2)) := by
  let pair := productWord (id : Word → Word) (id : Word → Word)
  have hi := first_time ctx pair
  have hs := polyTime_comp (second_time ctx pair) (second_time (id : Word → Word) (id : Word → Word))
  have hwrap := polyTime_comp (pair_time hi hs) hw
  have hout := polyTime_comp (append_time hf hwrap) (TableReplyParts.prependTime tag)
  exact RetainedPair.reencode (id : α × (Word × Word) → α × (Word × Word))
    (fun _ => rfl) (fun _ => List.append_assoc _ _ _) hout

theorem repackContinue_time {α : Type} (ctx : α → Word) (wrap : α × Word → Word)
    (hw : polyTime (productWord ctx (id : Word → Word)) id wrap) :
    polyTime (productWord ctx (id : Word → Word)) id (repackContinue wrap) := by
  let pair := productWord (id : Word → Word) (id : Word → Word)
  have hfields := polyTime_comp (second_time ctx pair) (first_time (id : Word → Word) (id : Word → Word))
  have h := assembleTime ctx wrap hw [false, false] hfields
  have time := polyTime_comp (withParsed ctx TransitionSplit.observations_time) (optionDefault_time h)
  exact RetainedPair.reencode (id : α × Word → α × Word) (fun _ => rfl) (fun p => by
    rcases p with ⟨context, body⟩
    rcases parsed : TransitionSplit.observations body with _ | ⟨os, saved⟩ <;>
      simp [repackContinue, parsed]) time

theorem repackQuery_time {α : Type} (ctx : α → Word) (origin : α → Word) (wrap : α × Word → Word)
    (horigin : polyTime ctx id origin)
    (hw : polyTime (productWord ctx (id : Word → Word)) id wrap)
    (drop : polyTime (id : Word → Word) id (fun q => q.drop 3)) :
    polyTime (productWord ctx (id : Word → Word)) id (repackQuery origin wrap) := by
  let pair := productWord (id : Word → Word) (id : Word → Word)
  have ho := polyTime_comp (first_time ctx pair) horigin
  have hraw := polyTime_comp (second_time ctx pair) (first_time (id : Word → Word) (id : Word → Word))
  have hpacket := polyTime_comp (pair_time ho hraw) (queryPacket_time drop)
  have h := assembleTime ctx wrap hw [false, true] (polyTime_comp hpacket field_time)
  have time := polyTime_comp
    (withParsed ctx AffineWeakeningWords.Input.readSeparatePairTime) (optionDefault_time h)
  exact RetainedPair.reencode (id : α × Word → α × Word) (fun _ => rfl) (fun p => by
    rcases p with ⟨context, body⟩
    rcases parsed : FrameWordScansSpec.readSeparatePair body with _ | ⟨raw, saved⟩ <;>
      simp [repackQuery, parsed]) time

end TransitionRepack

section StateTiming

open FrameEncoding
open FrameWordScans (polyTime_comp)
open AffineRecoveryWords (stripWirePrefix stripWirePrefix_time stripWirePrefix_exact)
open FrameEncoding
open FrameWordScans (polyTime_comp)

open private productWord resultWord resultPair_eq first_time second_time composeOption_time withLeft_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

/-- The consistency state contains an origin, a current frame and a stage
continuation. The pair separators allow the stage step to consume only
the last field. -/
def consistencyFieldsWord (fields : Word × Word × Word) : Word :=
  separatePair (fields.1, separatePair fields.2)

private def readNestedPair (p : Word × Word) : Option (Word × Word × Word) :=
  (readSeparatePair p.2).map (Prod.mk p.1)

private theorem readNestedPair_time :
    polyTime separatePair (resultWord consistencyFieldsWord) readNestedPair := by
  have hparse : polyTime separatePair (resultWord separatePair)
      (fun p : Word × Word => readSeparatePair p.2) := by
    rw [show resultWord separatePair = optionalPair from resultPair_eq]
    exact polyTime_comp (second_time id id) AffineWeakeningWords.Input.readSeparatePairTime
  exact withLeft_time (first_time id id) hparse

private def readTaggedPair (tag input : Word) : Option (Word × Word) :=
  (stripWirePrefix tag input).bind readSeparatePair

private theorem readTaggedPair_time (tag : Word) :
    polyTime id (resultWord separatePair) (readTaggedPair tag) := by
  have hpair : polyTime id (resultWord separatePair) readSeparatePair := by
    rw [show resultWord separatePair = optionalPair from resultPair_eq]
    exact AffineWeakeningWords.Input.readSeparatePairTime
  exact polyTime_comp (stripWirePrefix_time tag) (composeOption_time hpair)

private theorem stripWirePrefix_of_not_prefix {tag input : Word} (h : ¬ tag <+: input) :
    stripWirePrefix tag input = none := by
  cases he : stripWirePrefix tag input with
  | none => rfl
  | some payload => exact False.elim (h ⟨payload, ((stripWirePrefix_exact _ _ _).1 he).symm⟩)

private theorem stripWirePrefix_append (tag payload : Word) :
    stripWirePrefix tag (tag ++ payload) = some payload :=
  (stripWirePrefix_exact _ _ _).2 rfl

private def stateCase {Y : Type} (entry : Word → Y)
    (consistency : (Word × Word × Word) → Y) (affine : (Word × Word) → Y)
    (invalid : Y) (word : Word) : Y :=
  match readState word with
  | none => invalid
  | some (.entry origin) => entry origin
  | some (.consistency origin current saved) => consistency (origin, current, saved)
  | some (.affine origin saved) => affine (origin, saved)

private theorem optionalBranch_time {Y X : Type} {source : X → Word}
    {output : Y → Word} {decode : Word → Option X} {run : X → Y}
    (hdecode : polyTime id (resultWord source) decode) (hrun : polyTime source output run) :
    polyTime id id (fun word => ((decode word).map (fun x => true :: output (run x))).getD []) := by
  have htag : polyTime source id (fun x => true :: output (run x)) := by
    have hout : polyTime output id (fun y : Y => true :: output y) :=
      RetainedPair.reencode (eb := (id : Word → Word)) output
        (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true])
    have h := polyTime_comp hrun hout
    exact RetainedPair.reencode (id : X → X) (fun _ => rfl) (fun _ => rfl) h
  have h := polyTime_comp hdecode (RetainedPair.runOptional htag)
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) h

private theorem appendOutputs_time {f g : Word → Word}
    (hf : polyTime id id f) (hg : polyTime id id g) :
    polyTime id id (fun w => f w ++ g w) :=
  polyTime_comp (RetainedPair.fanout hf hg) RetainedPair.concatTime

private theorem stateCase_time {Y : Type} {output : Y → Word}
    {entry : Word → Y} {consistency : (Word × Word × Word) → Y}
    {affine : (Word × Word) → Y} (invalid : Y)
    (hentry : polyTime id output entry)
    (hcons : polyTime consistencyFieldsWord output consistency)
    (haff : polyTime separatePair output affine) :
    polyTime id output (stateCase entry consistency affine invalid) := by
  have hc := polyTime_comp (readTaggedPair_time [true, false])
    (composeOption_time readNestedPair_time)
  have he := optionalBranch_time (stripWirePrefix_time [false]) hentry
  have hs := optionalBranch_time hc hcons
  have ha := optionalBranch_time (readTaggedPair_time [true, true]) haff
  have h := polyTime_comp (appendOutputs_time he (appendOutputs_time hs ha))
    (polyTime_comp (ControlSummary.replyOr_polyTime (true :: output invalid)) QueryDispatch.stripTime)
  apply RetainedPair.reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro word
  simp only [Function.comp_apply]
  match word with
  | [] | [true] =>
    simp [QueryDispatch.strip, RetainedPair.nextArgument, ControlSummary.replyOr, stateCase, InvocationControlSpec.readState, readTaggedPair, stripWirePrefix_of_not_prefix]
  | false :: origin =>
    have hg : stripWirePrefix [false] (false :: origin) = some origin :=
      stripWirePrefix_append [false] origin
    simp [QueryDispatch.strip, RetainedPair.nextArgument, ControlSummary.replyOr, stateCase, InvocationControlSpec.readState, hg, readTaggedPair,
      stripWirePrefix_of_not_prefix]
  | true :: false :: body =>
    have hg : stripWirePrefix [true, false] (true :: false :: body) = some body :=
      stripWirePrefix_append [true, false] body
    have hn : stripWirePrefix [false] (true :: false :: body) = none :=
      stripWirePrefix_of_not_prefix (by simp)
    have ha : stripWirePrefix [true, true] (true :: false :: body) = none :=
      stripWirePrefix_of_not_prefix (by simp)
    cases hp : readSeparatePair body with
    | none =>
      simp [QueryDispatch.strip, RetainedPair.nextArgument, ControlSummary.replyOr, stateCase, InvocationControlSpec.readState, readTaggedPair, hg, hn, ha, hp]
    | some fields =>
      rcases fields with ⟨origin, inner⟩
      cases hi : readSeparatePair inner with
      | none => simp [QueryDispatch.strip, RetainedPair.nextArgument, ControlSummary.replyOr, stateCase, InvocationControlSpec.readState, readTaggedPair, readNestedPair, hg, hn, ha, hp, hi]
      | some fields =>
        rcases fields with ⟨current, saved⟩
        simp [QueryDispatch.strip, RetainedPair.nextArgument, ControlSummary.replyOr, stateCase, InvocationControlSpec.readState, readTaggedPair, readNestedPair, hg, hn, ha, hp, hi]
  | true :: true :: body =>
    have hg : stripWirePrefix [true, true] (true :: true :: body) = some body :=
      stripWirePrefix_append [true, true] body
    have hn : stripWirePrefix [false] (true :: true :: body) = none :=
      stripWirePrefix_of_not_prefix (by simp)
    have hc : stripWirePrefix [true, false] (true :: true :: body) = none :=
      stripWirePrefix_of_not_prefix (by simp)
    cases hp : readSeparatePair body with
    | none => simp [QueryDispatch.strip, RetainedPair.nextArgument, ControlSummary.replyOr, stateCase, InvocationControlSpec.readState, readTaggedPair, hg, hn, hc, hp]
    | some fields =>
      rcases fields with ⟨origin, saved⟩
      simp [QueryDispatch.strip, RetainedPair.nextArgument, ControlSummary.replyOr, stateCase, InvocationControlSpec.readState, readTaggedPair, hg, hn, hc, hp]

end StateTiming

section EnterTiming

open FrameEncoding
open OracleDriverSpec (transitionWord)
open FrameWordScans (polyTime_comp)

open private TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

/-- Keep the two consistency frame fields together while running its
stage routine on the saved word. -/
private def consistencyContextWord (fields : (Word × Word) × Word) : Word :=
  separatePair (separatePair fields.1, fields.2)

private theorem consistencyWrapTime :
    polyTime consistencyContextWord id
      (fun p => stateWord (.consistency p.1.1 p.1.2 p.2)) := by
  have horigin := polyTime_comp (ScopeMask.pairFirst separatePair id) (ScopeMask.pairFirst id id)
  have hcurrent := polyTime_comp (ScopeMask.pairFirst separatePair id) RetainedPair.secondTime
  have hsaved := ScopeMask.pairSecond separatePair id
  have hinner := RetainedPair.fanout hcurrent hsaved
  have hnest := RetainedPair.fanout horigin hinner
  have h := polyTime_comp hnest
    (RetainedPair.reencode (eb := (id : Word → Word)) separatePair
      (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true, false]))
  exact RetainedPair.reencode (id : (Word × Word) × Word → (Word × Word) × Word)
    (fun _ => rfl) (fun _ => rfl) h

private theorem affineWrapTime :
    polyTime separatePair id (fun p => stateWord (.affine p.1 p.2)) :=
  RetainedPair.reencode separatePair (eb := (id : Word → Word))
    (fun _ => rfl) (fun _ => rfl) (TableReplyParts.prependTime [true, true])

private theorem enterConsistency_time {first : Word → Word} (firstTime : polyTime id id first) :
    polyTime separatePair transitionWord
      (fun (p : Word × Word) => .continue [] (stateWord (.consistency p.1 p.2 (first p.2)))) := by
  have hid : polyTime (id : Word → Word) id id := ⟨Turing.idComputableInPolyTime id, ⟨fun _ => Bool.fintype⟩⟩
  have hfirst := polyTime_comp RetainedPair.secondTime firstTime
  have hcopy : polyTime separatePair id (fun p : Word × Word => separatePair p) :=
    RetainedPair.reencode separatePair (fun _ => rfl) (fun _ => rfl) hid
  have hfields : polyTime separatePair consistencyContextWord
      (fun p : Word × Word => (p, first p.2)) :=
    RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl)
      (RetainedPair.fanout hcopy hfirst)
  have h := polyTime_comp hfields
    (polyTime_comp consistencyWrapTime (TableReplyParts.prependTime [false, false, false]))
  exact RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h

private theorem enterAffine_time {first : Word → Word} (firstTime : polyTime id id first) :
    polyTime separatePair transitionWord
      (fun (p : Word × Word) => .continue [] (stateWord (.affine p.1 (first p.2)))) := by
  have hid : polyTime (id : Word → Word) id id := ⟨Turing.idComputableInPolyTime id, ⟨fun _ => Bool.fintype⟩⟩
  have h := polyTime_comp (RetainedPair.mapPair hid firstTime)
    (polyTime_comp affineWrapTime (TableReplyParts.prependTime [false, false, false]))
  exact RetainedPair.reencode (id : Word × Word → Word × Word) (fun _ => rfl) (fun _ => rfl) h

private theorem entryStep_time {first : Word → Word} (firstTime : polyTime id id first) :
    polyTime id transitionWord
      (fun origin => .continue [] (stateWord (.consistency origin origin (first origin)))) := by
  have h := polyTime_comp RetainedPair.duplicateTime (enterConsistency_time firstTime)
  exact RetainedPair.reencode (id : Word → Word) (fun _ => rfl) (fun _ => rfl) h

end EnterTiming

section StepTime

open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open FrameEncoding.ControlSummary (replyOr replyOr_polyTime boundedLookup)
open AffineRecoveryWords (stripWirePrefix stripWirePrefix_time stripWirePrefix_exact)
open private productWord resultWord resultPair_eq first_time second_time pair_time
  append_time withLeft_time optionDefault_time encode_value_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

private def runRight {X Y : Type} (read : Word → Option Y) (run : X × Y → Word)
    (p : X × Word) : Word :=
  ((read p.2).map (fun y => run (p.1, y))).getD []

private theorem runRight_time {X Y : Type} {context : X → Word} {field : Y → Word}
    {read : Word → Option Y} {run : X × Y → Word}
    (hread : polyTime id (resultWord field) read) (hrun : polyTime (productWord context field) id run) :
    polyTime (productWord context id) id (runRight read run) := by
  have h := polyTime_comp
    (withLeft_time (first_time context id) (polyTime_comp (second_time context id) hread))
    (optionDefault_time hrun)
  refine reencode (id : X × Word → X × Word) (fun _ => rfl) ?_ h
  intro p
  cases h : read p.2 <;> simp [runRight, h]

private def afterRight {X : Type} (tag : Word) (run : X × Word → Word) : X × Word → Word :=
  runRight (stripWirePrefix tag) run

private theorem afterRight_time {X : Type} {context : X → Word}
    (tag : Word) {run : X × Word → Word}
    (ht : polyTime (productWord context id) id run) :
    polyTime (productWord context id) id (afterRight tag run) :=
  runRight_time (stripWirePrefix_time tag) ht

@[simp] private theorem afterRight_match {X : Type} (tag : Word) (run : X × Word → Word)
    (x : X) (tail : Word) :
    afterRight tag run (x, tag ++ tail) = run (x, tail) := by
  simp [afterRight, runRight, (stripWirePrefix_exact tag (tag ++ tail) tail).mpr rfl]

private theorem afterRight_mismatch {X : Type} (tag : Word) (run : X × Word → Word)
    (x : X) (word : Word) (h : ¬ tag <+: word) :
    afterRight tag run (x, word) = [] := by
  have he : stripWirePrefix tag word = none := by
    cases hg : stripWirePrefix tag word with
    | none => rfl
    | some tail => exact False.elim (h ⟨tail, ((stripWirePrefix_exact _ _ _).mp hg).symm⟩)
  simp [afterRight, runRight, he]

@[simp] private theorem afterRight_one {X : Type} (b : Bool) (run : X × Word → Word)
    (x : X) (tail : Word) :
    afterRight [b] run (x, b :: tail) = run (x, tail) :=
  afterRight_match [b] run x tail

@[simp] private theorem afterRight_two {X : Type} (a b : Bool) (run : X × Word → Word)
    (x : X) (tail : Word) :
    afterRight [a,b] run (x, a :: b :: tail) = run (x, tail) :=
  afterRight_match [a,b] run x tail

/-- A failed restart is a negative result. On success the previous
invocation entry is reused with the newly normalized current frame. -/
private def enterConsistency (p : ConsistencyStageSpec.Program) (q : Word × Word) : Word :=
  OracleDriverSpec.transitionWord (.continue []
    (stateWord (.consistency q.1 q.2 (p.start q.2))))

private def enterAffine (M : AffineStageSpec.Machine) (q : Word × Word) : Word :=
  OracleDriverSpec.transitionWord (.continue []
    (stateWord (.affine q.1 (M.entry q.2))))

private def restartWire (p : ConsistencyStageSpec.Program) (restart : Word → Word)
    (q : (Word × Word) × Word) : Word :=
  replyOr [true, false] (afterRight [true] (enterConsistency p)
    (q.1.1, restart (pairWords q.2 q.1.2)))

private theorem restartWire_time {p : ConsistencyStageSpec.Program} {restart : Word → Word}
    (hstart : polyTime id id p.start) (hrestart : polyTime id id restart) :
    polyTime (productWord separatePair id) id (restartWire p restart) := by
  have hframe := polyTime_comp
    (pair_time (second_time separatePair id)
      (polyTime_comp (first_time separatePair id) (second_time id id)))
    TopicsUA.CSP.pairWords_polyTime
  have hpair := pair_time
    (polyTime_comp (first_time separatePair id) (first_time id id))
    (polyTime_comp hframe hrestart)
  exact polyTime_comp (polyTime_comp hpair (afterRight_time [true] (encode_value_time (enterConsistency_time hstart))))
    (replyOr_polyTime [true, false])

private def affineHandoff (M : AffineStageSpec.Machine) (q : (Word × Word) × Word) : Word :=
  enterAffine M (q.1.1, q.2)

private theorem affineHandoff_time (M : AffineStageSpec.Machine) :
    polyTime (productWord separatePair id) id (affineHandoff M) :=
  polyTime_comp (pair_time (polyTime_comp (first_time separatePair id) (first_time id id))
    (second_time separatePair id)) (encode_value_time (enterAffine_time (first := M.entry)
      ⟨M.entryCode.code, ⟨M.entryCode.finiteAlphabet⟩⟩))

private def answerWire : Word → Word
  | [false, answer] => [true, answer]
  | _ => []

private theorem answerWire_time : polyTime id id answerWire := by
  apply boundedLookup 2 answerWire [] ?_ (fun _ => Or.inr rfl)
  intro w h
  match w with
  | [] | [_] | [_, _] => simp at h
  | bit :: b :: c :: tail =>
    cases bit <;> rfl

private def finishWire (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (q : (Word × Word) × Word) : Word :=
  replyOr [true, false] (answerWire q.2 ++
    afterRight [true, false] (restartWire p restart) q ++
    afterRight [true, true] (affineHandoff M) q)

private theorem finishWire_time {p : ConsistencyStageSpec.Program} {restart : Word → Word}
    (M : AffineStageSpec.Machine) (hstart : polyTime id id p.start)
    (hrestart : polyTime id id restart) :
    polyTime (productWord separatePair id) id (finishWire p M restart) :=
  polyTime_comp
    (append_time
      (append_time (polyTime_comp (second_time separatePair id) answerWire_time)
        (afterRight_time [true, false] (restartWire_time hstart hrestart)))
      (afterRight_time [true, true] (affineHandoff_time M)))
    (replyOr_polyTime _)

private theorem finishWire_exact (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (origin current : Word) (outcome : Word) :
    finishWire p M restart ((origin, current), outcome) =
      OracleDriverSpec.transitionWord (finishConsistency p M restart origin current outcome) := by
  have rn (x : Word) (h : ¬ ([true, false] : Word) <+: x) :
      afterRight [true, false] (restartWire p restart) ((origin, current), x) = [] :=
    afterRight_mismatch _ _ _ _ h
  have an (x : Word) (h : ¬ ([true, true] : Word) <+: x) :
      afterRight [true, true] (affineHandoff M) ((origin, current), x) = [] :=
    afterRight_mismatch _ _ _ _ h
  match outcome with
  | [] | [true] | [false] =>
    simp [finishWire, answerWire, rn, an, replyOr, finishConsistency,
      InvocationControlSpec.finishConsistency, OracleDriverSpec.transitionWord]
  | [false, answer] =>
    simp [finishWire, answerWire, rn, an, replyOr, finishConsistency,
      InvocationControlSpec.finishConsistency, OracleDriverSpec.transitionWord]
  | false :: b :: z :: tail =>
    simp [finishWire, answerWire, rn, an, replyOr, finishConsistency,
      InvocationControlSpec.finishConsistency, OracleDriverSpec.transitionWord]
  | true :: true :: frame =>
    simp [finishWire, answerWire, rn, affineHandoff, enterAffine, replyOr,
      finishConsistency, InvocationControlSpec.finishConsistency, OracleDriverSpec.transitionWord]
  | true :: false :: raw =>
    have h := afterRight_match [true, false] (restartWire p restart) (origin, current) raw
    change afterRight [true, false] (restartWire p restart) ((origin, current), true :: false :: raw) =
      restartWire p restart ((origin, current), raw) at h
    rw [finishWire, h, an _ (by simp)]
    change replyOr [true, false] (restartWire p restart ((origin, current), raw) ++ []) = _
    rw [List.append_nil]
    cases hr : restart (pairWords raw current) with
    | nil =>
      simp [restartWire, hr, afterRight_mismatch _ _ _ _ (by simp : ¬ ([true] : Word) <+: []),
        replyOr, finishConsistency, InvocationControlSpec.finishConsistency, OracleDriverSpec.transitionWord]
    | cons bit next =>
      cases bit
      · simp [restartWire, hr, afterRight_mismatch _ _ _ _ (by simp : ¬ ([true] : Word) <+: false :: next),
          replyOr, finishConsistency, InvocationControlSpec.finishConsistency, OracleDriverSpec.transitionWord]
      · have hf := afterRight_match [true] (enterConsistency p) origin next
        change afterRight [true] (enterConsistency p) (origin, true :: next) =
          enterConsistency p (origin, next) at hf
        simp [restartWire, hr, hf, enterConsistency, replyOr, finishConsistency,
          InvocationControlSpec.finishConsistency, OracleDriverSpec.transitionWord]

end StepTime

section Assemble

open OracleDriverSpec (transitionWord replyArgument)
open FrameWordScans (polyTime_comp)
open FrameEncoding.RetainedPair (reencode)
open TransitionRepack (repackContinue repackQuery repackContinue_time repackQuery_time)
open private productWord first_time second_time pair_time append_time encode_value_time id_time
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.AffineRecoveryStateWords
open private FrameEncoding.TableReplyParts.prependTime from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.Runtime.FrameEncoding

set_option backward.isDefEq.respectTransparency false

private def consistencyContinuation (q : (Word × Word) × Word) : Word :=
  stateWord (.consistency q.1.1 q.1.2 q.2)

private def affineContinuation (q : Word × Word) : Word :=
  stateWord (.affine q.1 q.2)

private def consistencyWire (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (q : (Word × Word) × Word) : Word :=
  afterRight [false, false] (repackContinue consistencyContinuation) q ++
    afterRight [false, true] (repackQuery Prod.fst consistencyContinuation) q ++
    afterRight [true] (finishWire p M restart) q

private theorem consistencyWire_time {p : ConsistencyStageSpec.Program} {restart : Word → Word}
    (M : AffineStageSpec.Machine) (hstart : polyTime id id p.start)
    (hrestart : polyTime id id restart) :
    polyTime (productWord separatePair id) id (consistencyWire p M restart) := by
  exact append_time
    (append_time
      (afterRight_time [false, false]
        (repackContinue_time separatePair consistencyContinuation consistencyWrapTime))
      (afterRight_time [false, true]
        (repackQuery_time separatePair Prod.fst consistencyContinuation
          (first_time id id) consistencyWrapTime dropHeader_time)))
    (afterRight_time [true] (finishWire_time M hstart hrestart))

private def affineWire (q : Word × Word) : Word :=
  afterRight [false, false] (repackContinue affineContinuation) q ++
    afterRight [false, true] (repackQuery id affineContinuation) q ++
    afterRight [true] (fun p => true :: p.2) q

private theorem affineWire_time : polyTime separatePair id affineWire := by
  exact append_time
    (append_time
      (afterRight_time [false, false] (repackContinue_time id affineContinuation affineWrapTime))
      (afterRight_time [false, true]
        (repackQuery_time id id affineContinuation id_time affineWrapTime dropHeader_time)))
    (afterRight_time [true] (polyTime_comp (second_time id id) (FrameEncoding.TableReplyParts.prependTime [true])))

private theorem consistencyWire_exact (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (origin current : Word) (t : ConsistencyStageSpec.Transition) :
    consistencyWire p M restart ((origin, current), ConsistencyStageSpec.transitionWord t) =
      transitionWord (match t with
        | .continue os next => .continue os (stateWord (.consistency origin current next))
        | .query raw next => .query (queryPacket origin raw) (stateWord (.consistency origin current next))
        | .finish outcome => finishConsistency p M restart origin current outcome) := by
  cases t with
  | «continue» os next =>
    simp [consistencyWire, ConsistencyStageSpec.transitionWord, transitionWord,
      afterRight_mismatch, consistencyContinuation]
  | query raw next =>
    simp [consistencyWire, ConsistencyStageSpec.transitionWord, transitionWord,
      afterRight_mismatch, consistencyContinuation]
  | finish outcome =>
    simp [consistencyWire, ConsistencyStageSpec.transitionWord, afterRight_mismatch, finishWire_exact]

private theorem affineWire_exact (origin : Word) (t : Transition) :
    affineWire (origin, transitionWord t) = transitionWord (match t with
      | .continue os next => .continue os (stateWord (.affine origin next))
      | .query raw next => .query (queryPacket origin raw) (stateWord (.affine origin next))
      | .return answer => .return answer) := by
  cases t with
  | «continue» os next =>
    simp [affineWire, transitionWord, afterRight_mismatch, affineContinuation]
  | query raw next =>
    simp [affineWire, transitionWord, afterRight_mismatch, affineContinuation]
  | «return» answer =>
    simp [affineWire, transitionWord, afterRight_mismatch]

private theorem consistencyStepWire_time {p : ConsistencyStageSpec.Program}
    {restart : Word → Word} (r : ConsistencyStageSpec.Installed p) (M : AffineStageSpec.Machine)
    (hrestart : polyTime id id restart) :
    polyTime consistencyFieldsWord id
      (fun f => consistencyWire p M restart ((f.1, f.2.1), ConsistencyStageSpec.transitionWord (p.step f.2.2))) := by
  have hstart : polyTime id id p.start := ⟨r.start.code, ⟨r.start.finiteAlphabet⟩⟩
  have hstep : polyTime id ConsistencyStageSpec.transitionWord p.step :=
    ⟨r.step.code, ⟨r.step.finiteAlphabet⟩⟩
  have ho := first_time (id : Word → Word) separatePair
  have htail := second_time (id : Word → Word) separatePair
  have hc := polyTime_comp htail (first_time (id : Word → Word) id)
  have hs := polyTime_comp htail (second_time (id : Word → Word) id)
  exact polyTime_comp (pair_time (pair_time ho hc) (polyTime_comp hs (encode_value_time hstep)))
    (consistencyWire_time M hstart hrestart)

private theorem affineStepWire_time (M : AffineStageSpec.Machine) :
    polyTime separatePair id (fun f => affineWire (f.1, transitionWord (M.step f.2))) := by
  have hstep : polyTime id transitionWord M.step := ⟨M.stepCode.code, ⟨M.stepCode.finiteAlphabet⟩⟩
  exact polyTime_comp (pair_time (first_time id id)
    (polyTime_comp (second_time id id) (encode_value_time hstep))) affineWire_time

private theorem step_time {p : ConsistencyStageSpec.Program} {restart : Word → Word}
    (r : ConsistencyStageSpec.Installed p) (M : AffineStageSpec.Machine)
    (hrestart : polyTime id id restart) :
    polyTime id transitionWord (step p M restart) := by
  have hstart : polyTime id id p.start := ⟨r.start.code, ⟨r.start.finiteAlphabet⟩⟩
  have hentry := encode_value_time (entryStep_time hstart)
  have h := stateCase_time (transitionWord (.return false)) hentry
    (consistencyStepWire_time r M hrestart) (affineStepWire_time M)
  apply reencode (id : Word → Word) (fun _ => rfl) ?_ h
  intro word
  unfold stateCase step InvocationControlSpec.step
  simp only [readState, id_eq]
  cases hs : InvocationControlSpec.readState word with
  | none => rfl
  | some st =>
    cases st with
    | entry origin => rfl
    | consistency origin current saved =>
      exact (consistencyWire_exact p M restart origin current (p.step saved)).symm
    | affine origin saved =>
      exact (affineWire_exact origin (M.step saved)).symm

end Assemble

/-- All four linked routines have a uniform polynomial time bound on their
own input encodings, including malformed continuations and query words. -/
theorem decisionProgramVerified : DecisionProgramVerified.{u,v} := by
  intro L B order symbols m w rel number k depth p r M
  have external := FrameEncoding.externalTime B number w rel symbols
  have internal := FrameEncoding.internalTime w number k
  refine ⟨start_time (FrameEncoding.RetainedPair.forget external.2), ?_, ?_, ?_⟩
  · intro l
    exact step_time r M (FrameEncoding.RetainedPair.forget internal.2.2.2.2)
  · intro l
    exact route_time l (FrameEncoding.RetainedPair.forget internal.2.2.2.1)
      (queryFrame_shape number k)
  · intro l
    exact resume_time p M r

end TopicsUA.CSP.Runtime.InvocationControl
