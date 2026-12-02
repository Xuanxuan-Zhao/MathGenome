import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.InvocationControl

namespace TopicsUA.CSP.Runtime.StageSpliceSpec

open TimeModelSpec (Word)
open OracleDriverSpec (Program Level Event Executes transitionWord routeWord replyArgument)

/-- The exact reply to one routed query, including the execution of any child. -/
inductive RouteWitness {depth : Nat} (p : Program depth) (size allowance : Nat)
    (l : Level depth) (raw : Word) (reply : Bool) : Event → Prop
  | direct (route : p.route l raw = .direct reply)
      (routeSize : (routeWord (OracleDriverSpec.Route.direct (level := l) reply)).length ≤ size) :
      RouteWitness p size allowance l raw reply (.direct raw reply)
  | child {lower : Fin l.val} {entry : Word} {events : List Event}
      (route : p.route l raw = .child lower entry)
      (routeSize : (routeWord (OracleDriverSpec.Route.child lower entry)).length ≤ size)
      (invoke : Executes p size allowance ⟨lower.val, by omega⟩ allowance entry reply events) :
      RouteWitness p size allowance l raw reply (.child raw lower.val entry events reply)

/-- The checked argument and result sizes for one driver query transition. -/
structure QueryStep {depth : Nat} (p : Program depth) (size allowance : Nat) (l : Level depth)
    (state raw saved : Word) (reply : Bool) (event : Event) : Prop where
  step : p.step l state = .query raw saved
  inputSize : state.length ≤ size
  outputSize : (transitionWord (.query raw saved)).length ≤ size
  querySize : raw.length ≤ size
  replySize : (replyArgument (reply, saved)).length ≤ size
  route : RouteWitness p size allowance l raw reply event

/-- A finite sequence of driver transitions at the current invocation level.
The step count measures caller work before the final state. A child consumes
one caller transition and runs within its own uniform allowance. -/
inductive Prefix {depth : Nat} (p : Program depth) (size allowance : Nat) (l : Level depth) :
    Nat → Word → Word → List Event → Prop
  | done {state} : Prefix p size allowance l 0 state state []
  | «continue» {steps state os saved final tail}
      (step : p.step l state = .continue os saved)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.continue os saved)).length ≤ size)
      (next : Prefix p size allowance l steps saved final tail) :
      Prefix p size allowance l (steps + 1) state final (os.map Event.observe ++ tail)
  | query {steps state raw saved reply event final tail}
      (checked : QueryStep p size allowance l state raw saved reply event)
      (next : Prefix p size allowance l steps (p.resume l (reply, saved)) final tail) :
      Prefix p size allowance l (steps + 1) state final (event :: tail)

def ExecutesMono : Prop :=
  ∀ {depth size size' allowance allowance' fuel fuel' : Nat}
    {p : Program depth} {l : Level depth} {state : Word} {answer : Bool} {events : List Event},
    Executes p size allowance l fuel state answer events →
    size ≤ size' → allowance ≤ allowance' → fuel ≤ fuel' →
    Executes p size' allowance' l fuel' state answer events

def PrefixSplice : Prop :=
  ∀ {depth size allowance steps fuel : Nat} {p : Program depth} {l : Level depth}
    {state saved : Word} {b : Bool} {events tailEvents : List Event},
    Prefix p size allowance l steps state saved events →
    Executes p size allowance l fuel saved b tailEvents →
    Executes p size allowance l (steps + fuel) state b (events ++ tailEvents)

def PrefixAppend : Prop :=
  ∀ {depth size allowance steps nextSteps : Nat} {p : Program depth} {l : Level depth}
    {state middle final : Word} {events tailEvents : List Event},
    Prefix p size allowance l steps state middle events →
    Prefix p size allowance l nextSteps middle final tailEvents →
    Prefix p size allowance l (steps + nextSteps) state final (events ++ tailEvents)

section Consistency

open TimeModelSpec (Word)
open OracleDriverSpec (Level Executes)
open FiniteDecisionSpec (Frame arityBounded RankLE)

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Match the consistency log to the driver events. An oracle reply is usable
only when the actual route and, for a child route, its execution are checked. -/
inductive ConsistencyTrace {depth : Nat} (P : OracleDriverSpec.Program depth)
    (size allowance : Nat) (l : Level depth)
    (number : A ≃ Fin (Fintype.card A)) (origin : Word) :
    ConsistencyStageSpec.Log w → List OracleDriverSpec.Event → Prop
  | done : ConsistencyTrace P size allowance l number origin [] []
  | observe {event log events}
      (localEvent : ∀ raw reply, event ≠ .query raw reply)
      (rest : ConsistencyTrace P size allowance l number origin log events) :
      ConsistencyTrace P size allowance l number origin (event :: log)
        ((ConsistencyStageSpec.eventObservations number event).map
          OracleDriverSpec.Event.observe ++ events)
  | query {raw reply log event events}
      (witness : RouteWitness P size allowance l
        (InvocationControlSpec.queryPacket origin (ConsistencyStageSpec.rawQueryWord number raw))
        reply event)
      (rest : ConsistencyTrace P size allowance l number origin log events) :
      ConsistencyTrace P size allowance l number origin (.query raw reply :: log)
        (event :: events)

/-- Embed one consistency pass before its final result is interpreted. -/
def ConsistencyPrefix.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {depth : Nat}
    (l : Level depth) (size allowance stageSize : Nat) (initial query restart : Word → Word)
    (p : ConsistencyStageSpec.Program) (r : ConsistencyStageSpec.Installed p)
    (M : AffineStageSpec.Machine) (origin current state : Word)
    (log : ConsistencyStageSpec.Log w) (out : ConsistencyStageSpec.Outcome w) (cost : Nat),
    let P := InvocationControlSpec.program initial query restart p M depth
    12 + 4 * origin.length + 2 * current.length + 2 * stageSize ≤ size →
    ConsistencyStageSpec.Runs r number stageSize state log out cost →
    ∀ events, ConsistencyTrace P size allowance l number origin log events →
      ∃ final, Prefix P size allowance l log.length
          (InvocationControlSpec.stateWord (.consistency origin current state))
          (InvocationControlSpec.stateWord (.consistency origin current final)) events ∧
        p.step final = .finish (ConsistencyStageSpec.outcomeWord number out) ∧
        (InvocationControlSpec.stateWord (.consistency origin current final)).length ≤ size

/-- A consistency answer is an immediate return at any positive fuel. -/
def ConsistencyFinishAnswer : Prop :=
  ∀ {depth : Nat} (l : Level depth) (size allowance fuel : Nat)
    (initial query restart : Word → Word) (p : ConsistencyStageSpec.Program)
    (M : AffineStageSpec.Machine) (origin current saved : Word) (answer : Bool),
    let P := InvocationControlSpec.program initial query restart p M depth
    let state := InvocationControlSpec.stateWord (.consistency origin current saved)
    p.step saved = .finish [false, answer] → state.length ≤ size → 2 ≤ size →
      Executes P size allowance l (fuel + 1) state answer []

/-- Handoff consumes one transition and emits an empty observation list. -/
def ConsistencyFinishAffine.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {depth : Nat}
    (l : Level depth) (size allowance : Nat) (initial query restart : Word → Word)
    (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (origin current saved : Word) (S : Frame.{a,0} w),
    let P := InvocationControlSpec.program initial query restart p M depth
    let state := InvocationControlSpec.stateWord (.consistency origin current saved)
    let next := InvocationControlSpec.stateWord (.affine origin
      (M.entry (FrameEncodingSpec.frameWord number S)))
    p.step saved = .finish (ConsistencyStageSpec.outcomeWord number (.affine S)) →
    state.length ≤ size →
    6 + 2 * origin.length + (M.entry (FrameEncodingSpec.frameWord number S)).length ≤ size →
      Prefix P size allowance l 1 state next []

/-- Validate the restart against the current frame, keep the original
invocation entry, and run the consistency start routine on the new frame. -/
def ConsistencyFinishRestart.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {depth : Nat}
    (l : Level depth) (size allowance : Nat) (initial query : Word → Word)
    (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (k : Nat) (origin saved : Word) (S raw : Frame.{a,0} w),
    let P := InvocationControlSpec.program initial query
      (FrameEncodingSpec.restartFrame number w k) p M depth
    let current := FrameEncodingSpec.frameWord number S
    let state := InvocationControlSpec.stateWord (.consistency origin current saved)
    arityBounded k S → arityBounded k raw →
    p.step saved = .finish (ConsistencyStageSpec.outcomeWord number (.restart raw)) →
    state.length ≤ size → 2 ≤ size →
    match raw.normalize with
    | none => ∀ fuel, Executes P size allowance l (fuel + 1) state false []
    | some T =>
      if T.totalSize < S.totalSize ∧ RankLE (T.rank k) (S.rank k) then
        let next := FrameEncodingSpec.frameWord number T
        7 + 2 * origin.length + 2 * next.length + (p.start next).length ≤ size →
        Prefix P size allowance l 1 state
          (InvocationControlSpec.stateWord (.consistency origin next (p.start next))) []
      else ∀ fuel, Executes P size allowance l (fuel + 1) state false []

end Consistency

/-- The driver's log preserves every stage observation and certifies the route
actually taken for each raw query and its recorded reply. -/
inductive AffineLog (p : OracleDriverSpec.Program depth) (size allowance : Nat)
    (l : OracleDriverSpec.Level depth) (origin : Word) :
    List AffineStageSpec.WordEvent → List OracleDriverSpec.Event → Prop
  | nil : AffineLog p size allowance l origin [] []
  | observe {o log events} (tail : AffineLog p size allowance l origin log events) :
      AffineLog p size allowance l origin (.observe o :: log) (.observe o :: events)
  | query {raw reply event log events}
      (route : RouteWitness p size allowance l
        (InvocationControlSpec.queryPacket origin raw) reply event)
      (tail : AffineLog p size allowance l origin log events) :
      AffineLog p size allowance l origin (.query raw reply :: log) (event :: events)

/-- Every affine step is a driver step, with the same saved state and
observations, and with any extra transition fuel left unused at return. -/
def AffineSplice : Prop :=
  ∀ {depth : Nat} (initial query restart : Word → Word)
    (consistency : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (l : OracleDriverSpec.Level depth) (origin : Word)
    {stageSize size allowance count work fuel : Nat} {saved : Word} {answer : Bool}
    {log : List AffineStageSpec.WordEvent} {events : List OracleDriverSpec.Event},
    12 + 4 * origin.length + 3 * stageSize ≤ size →
    AffineStageSpec.Runs M stageSize saved answer log count work →
    let p := InvocationControlSpec.program initial query restart consistency M depth
    AffineLog p size allowance l origin log events →
    OracleDriverSpec.Executes p size allowance l (count + fuel)
      (InvocationControlSpec.stateWord (.affine origin saved)) answer events

/-- Erasing internal field checkpoints leaves their transitions in the
count and preserves the external log of the installed machine. -/
def AuditedAffineSplice : Prop :=
  ∀ {depth : Nat} (initial query restart : Word → Word)
    (consistency : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    {m bound : Nat} (F : AffineStageSpec.FieldMachine M m bound)
    (l : OracleDriverSpec.Level depth) (origin : Word)
    {stageSize size allowance count work fuel : Nat} {saved : Word} {answer : Bool}
    {log : List AffineStageSpec.Checkpoint} {events : List OracleDriverSpec.Event},
    12 + 4 * origin.length + 3 * (stageSize + 3) ≤ size →
    AffineStageSpec.AuditedRuns F stageSize saved answer log count work →
    let p := InvocationControlSpec.program initial query restart consistency M depth
    AffineLog p size allowance l origin
      (log.filterMap fun
        | .external event => some event
        | .field _ _ => none) events →
    OracleDriverSpec.Executes p size allowance l (count + fuel)
      (InvocationControlSpec.stateWord (.affine origin saved)) answer events

open FiniteDecisionSpec (Frame FixedData Edge arityBounded callBelow)
open ExplicitCSPTablesSpec (RelationData)

/-- Beginning an invocation consumes one transition, with the normalized
entry serving as both original and current frame. -/
def FreshEntry : Prop :=
  ∀ {depth : Nat} (l : Level depth) (size allowance : Nat)
    (initial query restart : Word → Word) (p : ConsistencyStageSpec.Program)
    (M : AffineStageSpec.Machine) (origin : Word),
    7 + 4 * origin.length + (p.start origin).length ≤ size →
    Prefix (InvocationControlSpec.program initial query restart p M depth) size allowance l 1
      (InvocationControlSpec.entryWord origin)
      (InvocationControlSpec.stateWord (.consistency origin origin (p.start origin))) []

/-- An external start either rejects the input or installs its normalized
entry. The size cap includes the start tag and the fresh-entry tag. -/
def InitialSize.{a,b} : Prop :=
  ∀ {L : Signature.{b}} (B : Template.{b,a} L) [LinearOrder B.Carrier]
    (symbols : TimeModelSpec.SymbolEnumeration L) {m : Nat}
    (w : (Fin m → B.Carrier) → B.Carrier) (rel : RelationData B)
    (number : B.Carrier ≃ Fin (Fintype.card B.Carrier)) (k depth : Nat)
    (p : ConsistencyStageSpec.Program) (M : AffineStageSpec.Machine)
    (input : Word) (size : Nat),
    let normalized := (TimeModelSpec.decodeInstance symbols input).bind
      (fun I => (FiniteDecisionSpec.templateFrame B rel (w := w) I).normalize)
    let P := InvocationControlSpec.decisionProgram B symbols w rel number k depth p M
    input.length ≤ size → 2 ≤ size →
    (∀ S, normalized = some S → 2 + (FrameEncodingSpec.frameWord number S).length ≤ size) →
    input.length ≤ size ∧ (OracleDriverSpec.startWord (P.start input)).length ≤ size

/-- The frame route implements the semantic call, provided that any eligible
non-base child has a real execution at the next lower physical level. The
child hypothesis applies only in that branch. -/
def FrameQueryWitness.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) (data : FixedData w)
    {depth : Nat} (l : Level depth) (size allowance : Nat)
    (initial restart : Word → Word) (p : ConsistencyStageSpec.Program)
    (M : AffineStageSpec.Machine) (origin raw : Frame.{a,0} w)
    (recur : (T : Frame.{a,0} w) → Edge data T origin → Bool),
    let P := InvocationControlSpec.program initial
      (FrameEncodingSpec.queryFrame number w data.arityBound) restart p M depth
    let packet := InvocationControlSpec.queryPacket (FrameEncodingSpec.frameWord number origin)
      (ConsistencyStageSpec.rawQueryWord number raw)
    arityBounded data.arityBound origin → arityBounded data.arityBound raw → 2 ≤ size →
    (∀ T, raw.normalize = some T → T.baseCase = none → ∀ hRank : Edge data T origin,
      0 < l.val ∧ 3 + (l.val - 1) + (FrameEncodingSpec.frameWord number T).length ≤ size ∧
      ∃ childEvents, Executes P size allowance
        ⟨l.val - 1, by have := l.isLt; omega⟩ allowance
        (InvocationControlSpec.entryWord (FrameEncodingSpec.frameWord number T))
        (recur T hRank) childEvents) →
    ∃ event, RouteWitness P size allowance l packet (callBelow data origin recur raw) event

/-- Connect a complete consistency pass to the audited affine execution.
The handoff counts as one transition. Internal field checkpoints count
toward affine fuel while the external observations keep their order. -/
def ConsistencyAffinePass.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {depth : Nat}
    (l : Level depth) (size allowance consistencySize affineSize : Nat)
    (initial query restart : Word → Word)
    (p : ConsistencyStageSpec.Program) (r : ConsistencyStageSpec.Installed p)
    (M : AffineStageSpec.Machine) {bound : Nat} (F : AffineStageSpec.FieldMachine M m bound)
    (origin current state : Word) (S : Frame.{a,0} w)
    (clog : ConsistencyStageSpec.Log w) (alog : List AffineStageSpec.Checkpoint)
    (consistencyCost count affineWork fuel : Nat) (answer : Bool)
    (consistencyEvents affineEvents : List Event),
    let P := InvocationControlSpec.program initial query restart p M depth
    let saved := M.entry (FrameEncodingSpec.frameWord number S)
    12 + 4 * origin.length + 2 * current.length + 2 * consistencySize ≤ size →
    12 + 4 * origin.length + 3 * (affineSize + 3) ≤ size →
    saved.length ≤ affineSize →
    ConsistencyStageSpec.Runs r number consistencySize state clog (.affine S) consistencyCost →
    ConsistencyTrace P size allowance l number origin clog consistencyEvents →
    AffineStageSpec.AuditedRuns F affineSize saved answer alog count affineWork →
    AffineLog P size allowance l origin
      (alog.filterMap fun | .external event => some event | .field _ _ => none) affineEvents →
    Executes P size allowance l (clog.length + 1 + count + fuel)
      (InvocationControlSpec.stateWord (.consistency origin current state)) answer
      (consistencyEvents ++ affineEvents)

/-- A consistency pass ending in an answer spends one transition after
its log and retains exactly the events of the pass. -/
def ConsistencyAnswerPass.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {depth : Nat}
    (l : Level depth) (size allowance stageSize : Nat) (initial query restart : Word → Word)
    (p : ConsistencyStageSpec.Program) (r : ConsistencyStageSpec.Installed p)
    (M : AffineStageSpec.Machine) (origin current state : Word)
    (log : ConsistencyStageSpec.Log w) (answer : Bool) (cost fuel : Nat) (events : List Event),
    let P := InvocationControlSpec.program initial query restart p M depth
    12 + 4 * origin.length + 2 * current.length + 2 * stageSize ≤ size →
    ConsistencyStageSpec.Runs r number stageSize state log (.answer answer) cost →
    ConsistencyTrace P size allowance l number origin log events →
    Executes P size allowance l (log.length + 1 + fuel)
      (InvocationControlSpec.stateWord (.consistency origin current state)) answer events

/-- A consistency pass followed by a rejected restart returns false. On a
valid restart, its caller supplies the execution from the new consistency
state, with the original invocation entry retained. -/
def ConsistencyRestartPass.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (number : A ≃ Fin (Fintype.card A)) {depth : Nat}
    (l : Level depth) (size allowance stageSize : Nat) (initial query : Word → Word)
    (p : ConsistencyStageSpec.Program) (r : ConsistencyStageSpec.Installed p)
    (M : AffineStageSpec.Machine) (k : Nat) (origin state : Word) (S raw : Frame.{a,0} w)
    (log : ConsistencyStageSpec.Log w) (cost fuel : Nat) (events : List Event),
    let restart := FrameEncodingSpec.restartFrame number w k
    let P := InvocationControlSpec.program initial query restart p M depth
    let current := FrameEncodingSpec.frameWord number S
    let start := InvocationControlSpec.stateWord (.consistency origin current state)
    arityBounded k S → arityBounded k raw →
    12 + 4 * origin.length + 2 * current.length + 2 * stageSize ≤ size →
    ConsistencyStageSpec.Runs r number stageSize state log (.restart raw) cost →
    ConsistencyTrace P size allowance l number origin log events →
    match raw.normalize with
    | none => Executes P size allowance l (log.length + 1 + fuel) start false events
    | some T =>
      if T.totalSize < S.totalSize ∧ FiniteDecisionSpec.RankLE (T.rank k) (S.rank k) then
        let next := FrameEncodingSpec.frameWord number T
        7 + 2 * origin.length + 2 * next.length + (p.start next).length ≤ size →
        ∀ {answer tailEvents},
          Executes P size allowance l fuel
            (InvocationControlSpec.stateWord (.consistency origin next (p.start next)))
            answer tailEvents →
          Executes P size allowance l (log.length + 1 + fuel) start answer (events ++ tailEvents)
      else Executes P size allowance l (log.length + 1 + fuel) start false events

end TopicsUA.CSP.Runtime.StageSpliceSpec
