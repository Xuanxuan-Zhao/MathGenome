import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.ConsistencyStage
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.AffineStage
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameWordScans

namespace TopicsUA.CSP.Runtime.InvocationControlSpec

open TimeModelSpec (Word separatePair pairWords)
open OracleDriverSpec (Program Transition Route Start Level)
open FrameWordScansSpec (readSeparatePair)
open FiniteDecisionSpec (Frame arityBounded RankLess RankLE)
open ExplicitCSPTablesSpec (RelationData)

universe u v

/-- The original normalized entry stays fixed across restarts. The current
record is needed until consistency either restarts or hands over to affine
learning. Each stage keeps its own encoded suspension. -/
inductive State where
  | entry (origin : Word)
  | consistency (origin current saved : Word)
  | affine (origin saved : Word)

def stateWord : State → Word
  | .entry origin => false :: origin
  | .consistency origin current saved =>
      true :: false :: separatePair (origin, separatePair (current, saved))
  | .affine origin saved => true :: true :: separatePair (origin, saved)

def readState : Word → Option State
  | false :: origin => some (.entry origin)
  | true :: false :: body => do
    let (origin, continuation) ← readSeparatePair body
    let (current, saved) ← readSeparatePair continuation
    pure (.consistency origin current saved)
  | true :: true :: body => do
    let (origin, saved) ← readSeparatePair body
    pure (.affine origin saved)
  | _ => none

/-- Pair the raw query with the normalized entry of its caller for rank
comparison. The stage's three-bit query marker remains at the observation
port. -/
def queryPacket (origin raw : Word) : Word :=
  [false, false, false] ++ pairWords (raw.drop 3) origin

def start (initial : Word → Word) (input : Word) : Start :=
  match initial input with
  | true :: frame => .invoke (stateWord (.entry frame))
  | _ => .direct false

def finishConsistency (consistency : ConsistencyStageSpec.Program)
    (affine : Runtime.AffineStageSpec.Machine) (restart : Word → Word)
    (origin current : Word) : Word → Transition
  | [false, answer] => .return answer
  | true :: false :: raw =>
    match restart (pairWords raw current) with
    | true :: next =>
      .continue [] (stateWord (.consistency origin next (consistency.start next)))
    | _ => .return false
  | true :: true :: frame =>
    .continue [] (stateWord (.affine origin (affine.entry frame)))
  | _ => .return false

def step (consistency : ConsistencyStageSpec.Program)
    (affine : Runtime.AffineStageSpec.Machine) (restart : Word → Word)
    (word : Word) : Transition :=
  match readState word with
  | none => .return false
  | some (.entry origin) =>
    .continue [] (stateWord (.consistency origin origin (consistency.start origin)))
  | some (.consistency origin current saved) =>
    match consistency.step saved with
    | .continue events next => .continue events (stateWord (.consistency origin current next))
    | .query raw next => .query (queryPacket origin raw) (stateWord (.consistency origin current next))
    | .finish outcome => finishConsistency consistency affine restart origin current outcome
  | some (.affine origin saved) =>
    match affine.step saved with
    | .continue events next => .continue events (stateWord (.affine origin next))
    | .query raw next => .query (queryPacket origin raw) (stateWord (.affine origin next))
    | .return answer => .return answer

def resume (consistency : ConsistencyStageSpec.Program)
    (affine : Runtime.AffineStageSpec.Machine) (input : Bool × Word) : Word :=
  let (reply, word) := input
  match readState word with
  | some (.consistency origin current saved) =>
    stateWord (.consistency origin current (consistency.resume (reply, saved)))
  | some (.affine origin saved) => stateWord (.affine origin (affine.resume (reply, saved)))
  | _ => []

/-- The mathematical rank check occurs in the query routine. A recursive
edge uses the next unused physical level, which exists because the
mathematical rank descends at every such edge. -/
def routeReply {depth : Nat} (l : Level depth) : Word → Route l
  | false :: reply :: _ => .direct reply
  | true :: child =>
      if h : 0 < l.val then .child ⟨l.val - 1, by omega⟩ (stateWord (.entry child))
      else .direct false
  | _ => .direct false

def route (query : Word → Word) {depth : Nat} (l : Level depth) (input : Word) : Route l :=
  routeReply l (query (input.drop 3))

def program (initial query restart : Word → Word)
    (consistency : ConsistencyStageSpec.Program)
    (affine : Runtime.AffineStageSpec.Machine) (depth : Nat) : Program depth where
  start := start initial
  step _ := step consistency affine restart
  route := route query
  resume _ := resume consistency affine

/-- Canonical fresh state for a normalized invocation. -/
def entryWord (frame : Word) : Word := stateWord (.entry frame)

/-- Use the same frame codec as the installed stage routines. -/
def decisionProgram {L : Signature.{v}} (B : Template.{v,u} L) [LinearOrder B.Carrier]
    (symbols : TimeModelSpec.SymbolEnumeration L) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) (k depth : Nat)
    (consistency : ConsistencyStageSpec.Program) (affine : AffineStageSpec.Machine) :
    Program depth :=
  program (FrameEncodingSpec.initialFrame B number w rel symbols)
    (FrameEncodingSpec.queryFrame number w k) (FrameEncodingSpec.restartFrame number w k)
    consistency affine depth

def StateRoundTrip : Prop :=
  (∀ s, readState (stateWord s) = some s) ∧
  (∀ input s, readState input = some s → stateWord s = input)

def StartInitial.{a,b} : Prop :=
  ∀ {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (symbols : TimeModelSpec.SymbolEnumeration L) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) (input : Word),
    start (FrameEncodingSpec.initialFrame B number w rel symbols) input =
      match (TimeModelSpec.decodeInstance symbols input).bind
        (fun I => (FiniteDecisionSpec.templateFrame B rel (w := w) I).normalize) with
      | none => .direct false
      | some S => .invoke (entryWord (FrameEncodingSpec.frameWord number S))

def StepEntry : Prop :=
  ∀ (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (origin : Word),
    step p M restart (entryWord origin) =
      .continue [] (stateWord (.consistency origin origin (p.start origin)))

def StepConsistency : Prop :=
  ∀ (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (origin current saved : Word),
    step p M restart (stateWord (.consistency origin current saved)) =
      match p.step saved with
      | .continue os next => .continue os (stateWord (.consistency origin current next))
      | .query raw next => .query (queryPacket origin raw)
          (stateWord (.consistency origin current next))
      | .finish outcome => finishConsistency p M restart origin current outcome

def StepAffine : Prop :=
  ∀ (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (origin saved : Word),
    step p M restart (stateWord (.affine origin saved)) =
      match M.step saved with
      | .continue os next => .continue os (stateWord (.affine origin next))
      | .query raw next => .query (queryPacket origin raw) (stateWord (.affine origin next))
      | .return answer => .return answer

def ResumeConsistency : Prop :=
  ∀ (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (origin current saved : Word) (reply : Bool),
    resume p M (reply, stateWord (.consistency origin current saved)) =
      stateWord (.consistency origin current (p.resume (reply, saved)))

def ResumeAffine : Prop :=
  ∀ (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (origin saved : Word) (reply : Bool),
    resume p M (reply, stateWord (.affine origin saved)) =
      stateWord (.affine origin (M.resume (reply, saved)))

section Frames

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def FinishAnswer : Prop :=
  ∀ (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (restart : Word → Word) (origin current : Word) (b : Bool),
    finishConsistency p M restart origin current [false, b] = .return b

def FinishAffine.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (p : ConsistencyStageSpec.Program)
    (M : AffineStageSpec.Machine) (restart : Word → Word) (origin current : Word)
    (S : Frame.{a,0} w),
    finishConsistency p M restart origin current
      (ConsistencyStageSpec.outcomeWord number (.affine S)) =
      .continue [] (stateWord (.affine origin (M.entry (FrameEncodingSpec.frameWord number S))))

def FinishRestart.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (p : ConsistencyStageSpec.Program)
    (M : AffineStageSpec.Machine) (k : Nat) (origin : Word) (S raw : Frame.{a,0} w),
    arityBounded k S → arityBounded k raw →
    finishConsistency p M (FrameEncodingSpec.restartFrame number w k) origin
      (FrameEncodingSpec.frameWord number S)
      (ConsistencyStageSpec.outcomeWord number (.restart raw)) =
      match raw.normalize with
      | none => .return false
      | some T =>
        if T.totalSize < S.totalSize ∧ RankLE (T.rank k) (S.rank k) then
          let next := FrameEncodingSpec.frameWord number T
          .continue [] (stateWord (.consistency origin next (p.start next)))
        else .return false

def QueryPacketFrame.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (S raw : Frame.{a,0} w),
    queryPacket (FrameEncodingSpec.frameWord number S)
      (ConsistencyStageSpec.rawQueryWord number raw) =
      [false, false, false] ++ pairWords (FrameEncodingSpec.frameWord number raw)
        (FrameEncodingSpec.frameWord number S)

/-- Routing uses the normalized entry for rank comparison. Physical level
zero cannot make a child call. At every positive level a real child uses
the immediately preceding physical level. -/
def RouteFrame.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (k depth : Nat) (l : Level depth)
    (S raw : Frame.{a,0} w), arityBounded k S → arityBounded k raw →
    route (FrameEncodingSpec.queryFrame number w k) l
      (queryPacket (FrameEncodingSpec.frameWord number S)
        (ConsistencyStageSpec.rawQueryWord number raw)) =
      match raw.normalize with
      | none => .direct false
      | some T =>
        match T.baseCase with
        | some b => .direct b
        | none =>
          if RankLess (T.rank k) (S.rank k) then
            if h : 0 < l.val then
              .child ⟨l.val - 1, by omega⟩ (entryWord (FrameEncodingSpec.frameWord number T))
            else .direct false
          else .direct false

end Frames

/-- Bounds count all tags, both copies of marked bits and the physical
level encoded in a real child's route. Stage outputs appear as explicit
fields, so these bounds can be combined with the installed stage bounds. -/
def WordLengths : Prop :=
  (∀ origin, (entryWord origin).length = 1 + origin.length) ∧
  (∀ origin current saved, (stateWord (.consistency origin current saved)).length =
    4 + 2 * origin.length + 2 * current.length + saved.length) ∧
  (∀ origin saved, (stateWord (.affine origin saved)).length =
    3 + 2 * origin.length + saved.length) ∧
  (∀ origin raw, (queryPacket origin raw).length =
    4 + 2 * (raw.drop 3).length + origin.length) ∧
  (∀ origin raw, (queryPacket origin raw).length ≤ 4 + 2 * raw.length + origin.length) ∧
  (∀ origin, (OracleDriverSpec.startWord (.invoke (entryWord origin))).length = 2 + origin.length) ∧
  (∀ os saved, (OracleDriverSpec.transitionWord (.continue os saved)).length =
    2 + (OracleDriverSpec.observationFields os).length + saved.length) ∧
  (∀ raw saved, (OracleDriverSpec.transitionWord (.query raw saved)).length =
    3 + 2 * raw.length + saved.length) ∧
  (∀ reply saved, (OracleDriverSpec.replyArgument (reply, saved)).length = 1 + saved.length) ∧
  (∀ {depth} (l : Level depth) (lower : Fin l.val) origin,
    (OracleDriverSpec.routeWord (.child lower (entryWord origin))).length =
      3 + lower.val + origin.length)

/-- Checked routines for all supplied words, for the very program used by
the semantic start, transition, and route equations. -/
def DecisionProgramVerified.{a,b} : Prop :=
  ∀ {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (symbols : TimeModelSpec.SymbolEnumeration L) {m : Nat} (w : (Fin m → B.Carrier) → B.Carrier)
    (rel : RelationData B) (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) (k depth : Nat)
    (p : ConsistencyStageSpec.Program) (r : ConsistencyStageSpec.Installed p)
    (M : AffineStageSpec.Machine),
    OracleDriverSpec.Verified (decisionProgram B symbols w rel number k depth p M)

def declarationType {α : Sort*} (_ : α) : Sort _ := α

def stateType := declarationType State
def stateValue : stateType := State
def stateWordType := declarationType stateWord
def readStateType := declarationType readState
def entryWordType := declarationType entryWord
def queryPacketType := declarationType queryPacket
def startType := declarationType start
def finishConsistencyType := declarationType finishConsistency
def stepType := declarationType step
def resumeType := declarationType resume
def routeReplyType := declarationType @routeReply
def routeType := declarationType @route
def programType := declarationType @program
def decisionProgramType := declarationType @decisionProgram
def decisionProgramValue := @decisionProgram

end TopicsUA.CSP.Runtime.InvocationControlSpec
