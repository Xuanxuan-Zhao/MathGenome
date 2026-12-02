import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.InvocationBounds
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.StageSplice

namespace TopicsUA.CSP.FiniteDecisionTimeSpec

open FiniteDecisionSpec

universe u v

/-- Run the recursive table procedure on the shared CSP encoding, rejecting malformed words. -/
def decideWord {L : Signature} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{0,u} L) [LinearOrder B.Carrier] {m : ℕ}
    {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : ExplicitCSPTablesSpec.RelationData B)
    (data : FixedData w) (terminate : Affine.LearningSpec.ExplicitTermination.{u,0})
    (input : TimeModelSpec.Word) : Bool :=
  match TimeModelSpec.decodeInstance e input with
  | none => false
  | some I => decideWith terminate data (templateFrame B rel I)

open Affine.LearningSpec (ExplicitTermination)

section Schedule

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

open ConsistencyStageSpec (Event Log)
open _root_.TopicsUA.CSP.Runtime

/-- The affine stage uses the same frame queries and closure reports as the
consistency stage. -/
def affineEvent : AffineStageSpec.Event w → Event w
  | .closure caps reply tuples => .closure caps reply tuples
  | .query raw reply => .query raw reply

/-- The pass emits the consistency log, followed by the affine log only
when the consistency stage selects affine processing of the current frame. -/
def stageLog (S : Frame.{u,0} w) (data : FixedData w)
    (call : Frame.{u,0} w → Bool) (terminate : ExplicitTermination.{u,0}) : Log w :=
  ConsistencyStageSpec.referenceLog data S call ++
    match ConsistencyStageSpec.referenceOutcome data S call with
    | .affine current => (AffineStageSpec.affineLog terminate data current call).map affineEvent
    | _ => []

def replyBelow (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (entry : Frame.{u,0} w) : Frame.{u,0} w → Bool :=
  callBelow data entry (fun T _ => (edge_wf data).fix (invocation terminate data) T)

def passLog (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (call : Frame.{u,0} w → Bool) (current : Frame.{u,0} w) : Log w :=
  (measure Frame.totalSize).wf.fix (fun current again =>
    let log := stageLog current data call terminate
    match stage terminate data current call with
    | .answer _ => log
    | .restart raw =>
      match raw.normalize with
      | none => log
      | some next =>
        if e : next.totalSize < current.totalSize then
          if RankLE (next.rank data.arityBound) (current.rank data.arityBound) then log ++ again next e
          else log
        else log) current

def invocationLog (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (entry : Frame.{u,0} w) : Log w :=
  passLog data terminate (replyBelow data terminate entry) entry

end Schedule

open ConsistencyStageSpec (Event Log)

section InvocationRank

abbrev invocationDepth := Runtime.InvocationBoundsSpec.invocationDepth

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

abbrev invocationLevel (k : ℕ) (S : Frame.{u,v} w) : ℕ :=
  Runtime.InvocationBoundsSpec.invocationLevel k S

/-- A recursive query opens a child invocation precisely when the procedure
normalizes it to a non-base entry below the rank of the current invocation. -/
def childEntry (data : FixedData w) (entry raw : Frame.{u,0} w) : Option (Frame.{u,0} w) := do
  let T ← raw.normalize
  if T.baseCase.isNone ∧ Edge data T entry then some T else none

end InvocationRank

section DriverCorrespondence

open TimeModelSpec (Word)
open _root_.TopicsUA.CSP.Runtime

variable {A : Type u} [Fintype A] [LinearOrder A] {m : ℕ} {w : (Fin m → A) → A}

/-- A driver entry starts at the beginning of a normalized invocation. -/
def driverEntryWord (number : A ≃ Fin (Fintype.card A)) (S : Frame.{u,0} w) : Word :=
  InvocationControlSpec.entryWord (FrameEncodingSpec.frameWord number S)

/-- Keep the original entry rank available to routing across local restarts. -/
def driverQueryWord (number : A ≃ Fin (Fintype.card A))
    (entry raw : Frame.{u,0} w) : Word :=
  InvocationControlSpec.queryPacket (FrameEncodingSpec.frameWord number entry)
    (ConsistencyStageSpec.rawQueryWord number raw)

/-- A closure report follows the charged tuple check. Other local events
have one observation. Queries are emitted by the scheduler's query branch. -/
abbrev driverObservations (number : A ≃ Fin (Fintype.card A)) :
    Event w → List OracleDriverSpec.Observation :=
  ConsistencyStageSpec.eventObservations number

/-- Match the recursive events emitted by the installed scheduler to the
semantic procedure. Each query consumes exactly one driver event. A child
event carries the normalized entry at a smaller scheduler level that still
bounds the semantic rank of that entry. -/
inductive DriverLog (data : FixedData w) (entry : Frame.{u,0} w)
    (number : A ≃ Fin (Fintype.card A)) (level querySize : ℕ)
    (descend : ℕ → Frame.{u,0} w → List OracleDriverSpec.Event → Prop) :
    Log w → List OracleDriverSpec.Event → Prop
  | done : DriverLog data entry number level querySize descend [] []
  | observe {event tail events} (localEvent : ∀ raw reply, event ≠ .query raw reply)
      (rest : DriverLog data entry number level querySize descend tail events) :
      DriverLog data entry number level querySize descend (event :: tail)
        ((driverObservations number event).map OracleDriverSpec.Event.observe ++ events)
  | direct {raw reply tail events}
      (noChild : childEntry data entry raw = none)
      (size : (driverQueryWord number entry raw).length ≤ querySize)
      (rest : DriverLog data entry number level querySize descend tail events) :
      DriverLog data entry number level querySize descend (.query raw reply :: tail)
        (.direct (driverQueryWord number entry raw) reply :: events)
  | child {raw next reply tail childEvents events nextLevel}
      (normalized : childEntry data entry raw = some next)
      (lower : nextLevel < level)
      (fits : invocationLevel data.arityBound next ≤ nextLevel)
      (size : (driverQueryWord number entry raw).length ≤ querySize)
      (invocation : descend nextLevel next childEvents)
      (rest : DriverLog data entry number level querySize descend tail events) :
      DriverLog data entry number level querySize descend (.query raw reply :: tail)
        (.child (driverQueryWord number entry raw) nextLevel
          (driverEntryWord number next) childEvents reply :: events)

def DriverInvocation (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (number : A ≃ Fin (Fintype.card A)) (eventCount querySize : ℕ) :
    ℕ → ℕ → Frame.{u,0} w → List OracleDriverSpec.Event → Prop
  | 0, _, _, _ => False
  | fuel + 1, level, S, events =>
    events.length ≤ eventCount ∧
      DriverLog data S number level querySize
        (DriverInvocation data terminate number eventCount querySize fuel)
        (invocationLog data terminate S) events

/-- Compare the driver's actual interpreter result with the complete encoded
decision procedure, including the full tree of normalized invocations. -/
def DriverCorrespondence {L : Signature} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{0,u} L) [LinearOrder B.Carrier] {m : ℕ}
    {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : ExplicitCSPTablesSpec.RelationData B)
    (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (p : OracleDriverSpec.Program (invocationDepth (Fintype.card B.Carrier) data.arityBound))
    (calls eventCount querySize : Polynomial ℕ) : Prop :=
  ∀ input : Word,
    match (TimeModelSpec.decodeInstance e input).bind
        (fun I => (templateFrame B rel (w := w) I).normalize) with
    | none => p.start input = .direct false
    | some S =>
      let depth := invocationDepth (Fintype.card B.Carrier) data.arityBound
      p.start input = .invoke (driverEntryWord number S) ∧
      ∃ events, OracleDriverSpec.interpretInput p (calls.eval input.length) input =
          some (decideWord e B rel data terminate input, events) ∧
        DriverInvocation data terminate number (eventCount.eval input.length)
          (querySize.eval input.length) (depth + 1) depth S events

end DriverCorrespondence

section AffineSimulation

open TimeModelSpec (Word)
open _root_.TopicsUA.CSP.Runtime

/-- At an affine handoff of the semantic procedure, every field checkpoint
is certified on the local machine used by the linked program. Once the
external queries have their actual routes, these same audited transitions
form an execution of that program from its affine continuation. -/
def AuditedAffineSimulation {L : Signature} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{0,u} L) [LinearOrder B.Carrier] {m : ℕ}
    {w : (Fin m → B.Carrier) → B.Carrier}
    (rel : ExplicitCSPTablesSpec.RelationData B)
    (data : FixedData w) (terminate : ExplicitTermination.{u,0})
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
    (cp : ConsistencyStageSpec.Program) (ci : ConsistencyStageSpec.Installed cp)
    (am : AffineStageSpec.Machine)
    (af : AffineStageSpec.FieldMachine am m (data.arityBound * Fintype.card B.Carrier)) : Prop :=
  let depth := invocationDepth (Fintype.card B.Carrier) data.arityBound
  let p := InvocationControlSpec.decisionProgram B e w rel number data.arityBound depth cp am
  ∃ consistencySize affineSize passSteps passWork : Polynomial ℕ,
    ∀ (entry current : Frame.{u,0} w) (n : ℕ),
      InvocationBoundsSpec.NormalizedFrame data.arityBound n current →
      let call := replyBelow data terminate entry
      let input := FrameEncodingSpec.frameWord number current
      let out := ConsistencyStageSpec.referenceOutcome data current call
      let log := ConsistencyStageSpec.referenceLog data current call
      ∃ cWork,
        let consistencyWork := ConsistencyStageSpec.routineCharge input (cp.start input)
          (ci.start.work input) + cWork
        ConsistencyStageSpec.Runs ci number (consistencySize.eval input.length)
          (cp.start input) log out cWork ∧
        log.length + 1 ≤ passSteps.eval n ∧ consistencyWork ≤ passWork.eval n ∧
        match out with
        | .affine S =>
          let start := FrameEncodingSpec.frameWord number S
          let saved := am.entry start
          let answer := affineStage terminate data S call
          let checkpoints := (AffineStageSpec.affineAudit terminate data S call).flatMap
            (AffineStageSpec.auditWords number)
          let stageSize := affineSize.eval n
          ∃ count work,
            AffineStageSpec.AuditedRuns af stageSize saved answer checkpoints count work ∧
            log.length + 1 + count ≤ passSteps.eval n ∧
            consistencyWork + (OracleDriverSpec.callCost start saved
              (am.entryCode.work start) + work) ≤ passWork.eval n ∧
            ∀ (l : OracleDriverSpec.Level depth) (size allowance : ℕ)
              (events : List OracleDriverSpec.Event),
              let origin := FrameEncodingSpec.frameWord number entry
              12 + 4 * origin.length + 3 * (stageSize + 3) ≤ size →
              StageSpliceSpec.AffineLog p size allowance l origin
                (checkpoints.filterMap fun
                  | .external event => some event
                  | .field _ _ => none) events →
              OracleDriverSpec.Executes p size allowance l count
                (InvocationControlSpec.stateWord (.affine origin saved)) answer events
        | _ => True

end AffineSimulation

/-- For each fixed template and its designated special WNU polymorphism,
the encoded procedure runs on the verified finite-alphabet scheduler.
Its exact history includes saved continuations, child entries and exits,
and delivery of the child's reply to the caller's resume routine.
The linked affine machine supplies the audited field transitions. -/
def DecisionTime : Prop :=
  ∀ {L : Signature} (e : TimeModelSpec.SymbolEnumeration L)
    (B : Template.{0,u} L) [LinearOrder B.Carrier] {m : ℕ}
    (w : (Fin m → B.Carrier) → B.Carrier),
    OperationIdentitiesSpec.specialWNU w →
    ExplicitCSPTablesSpec.preserves B w →
    ∀ (rel : ExplicitCSPTablesSpec.RelationData B), ExplicitCSPTablesSpec.represents B rel →
    ∀ (data : FixedData w), TimeModelSpec.maxArity L ≤ data.arityBound →
    ∀ terminate : Affine.LearningSpec.ExplicitTermination.{u,0},
      let depth := invocationDepth (Fintype.card B.Carrier) data.arityBound
      ∃ (number : B.Carrier ≃ Fin (Fintype.card B.Carrier))
        (cp : ConsistencyStageSpec.Program) (ci : ConsistencyStageSpec.Installed cp)
        (am : Runtime.AffineStageSpec.Machine)
        (af : Runtime.AffineStageSpec.FieldMachine am m (data.arityBound * Fintype.card B.Carrier))
        (r : OracleDriver.Installed
          (Runtime.InvocationControlSpec.decisionProgram B e w rel number data.arityBound depth cp am))
        (calls eventCount querySize totalTime setupTime localTime : Polynomial ℕ),
        let p := Runtime.InvocationControlSpec.decisionProgram B e w rel number data.arityBound depth cp am
        let tm := OracleDriver.driverMachine r.bankFamily
        Nonempty (∀ k, Fintype (tm.Γ k)) ∧
        DriverCorrespondence e B rel data terminate number p calls eventCount querySize ∧
        AuditedAffineSimulation e B rel data terminate number cp ci am af ∧
        ∃ runs : ∀ input : TimeModelSpec.Word,
            Turing.TM2OutputsInTime tm input
              (some [OracleDriverSpec.decide p calls input]) (totalTime.eval input.length),
          ∀ input, OracleDriverSpec.History r calls setupTime localTime input (runs input).steps

end TopicsUA.CSP.FiniteDecisionTimeSpec
