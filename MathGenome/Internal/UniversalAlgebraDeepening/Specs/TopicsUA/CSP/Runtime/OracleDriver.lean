import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import Mathlib.Tactic.DeriveFintype

namespace TopicsUA.CSP.OracleDriverSpec

open TimeModelSpec (Word)

abbrev Level (depth : Nat) := Fin (depth + 1)

def root (depth : Nat) : Level depth := ⟨depth, Nat.lt_succ_self depth⟩

/-- The port holds this word at a cut, with extra time reserved before the next cut. -/
structure Observation where
  word : Word
  delay : Nat

inductive Transition where
  | continue (observations : List Observation) (continuation : Word)
  | query (raw continuation : Word)
  | return (answer : Bool)

inductive Route (level : Level depth) where
  | direct (answer : Bool)
  | child (lower : Fin level.val) (entry : Word)

inductive Start where
  | direct (answer : Bool)
  | invoke (entry : Word)

/-- The level is finite control. The remaining state of each invocation is a word. -/
structure Program (depth : Nat) where
  start : Word → Start
  step : Level depth → Word → Transition
  route : (level : Level depth) → Word → Route level
  resume : Level depth → Bool × Word → Word

/-- A true tag introduces a bit of the field. A false tag ends the field. -/
def field (bits : Word) : Word :=
  bits.flatMap (fun b => [true, b]) ++ [false]

def observationFields : List Observation → Word
  | [] => [false]
  | o :: os => true :: (field o.word ++ TimeModelSpec.unary o.delay ++ observationFields os)

def transitionWord : Transition → Word
  | .continue os saved => false :: false :: (observationFields os ++ saved)
  | .query raw saved => false :: true :: (field raw ++ saved)
  | .return b => [true, b]

def routeWord {level : Level depth} : Route level → Word
  | .direct b => [false, b]
  | .child lower entry => true :: (TimeModelSpec.unary lower.val ++ entry)

def startWord : Start → Word
  | .direct b => [false, b]
  | .invoke entry => true :: entry

def replyArgument (p : Bool × Word) : Word := p.1 :: p.2

def replyWord (b : Bool) : Word := [true, true, false, b]

/-- Each routine has a total verified machine on its supplied arguments. -/
structure Verified {depth : Nat} (p : Program depth) : Prop where
  start : TimeModelSpec.polyTime id startWord p.start
  step : ∀ l, TimeModelSpec.polyTime id transitionWord (p.step l)
  route : ∀ l, TimeModelSpec.polyTime id routeWord (p.route l)
  resume : ∀ l, TimeModelSpec.polyTime replyArgument id (p.resume l)

inductive Event where
  | observe (observation : Observation)
  | direct (raw : Word) (reply : Bool)
  | child (raw : Word) (level : Nat) (entry : Word) (events : List Event) (reply : Bool)

/-- A uniform cap on aggregate bits for each encoded call argument and result.
The allowance for local transitions is reset on entering a child. -/
inductive Executes (p : Program depth) (size allowance : Nat) :
    Level depth → Nat → Word → Bool → List Event → Prop
  | return {l fuel state b}
      (step : p.step l state = .return b)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.return b)).length ≤ size) :
      Executes p size allowance l (fuel + 1) state b []
  | continue {l fuel state os saved b tail}
      (step : p.step l state = .continue os saved)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.continue os saved)).length ≤ size)
      (next : Executes p size allowance l fuel saved b tail) :
      Executes p size allowance l (fuel + 1) state b (os.map Event.observe ++ tail)
  | direct {l fuel state raw saved reply b tail}
      (step : p.step l state = .query raw saved)
      (route : p.route l raw = .direct reply)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.query raw saved)).length ≤ size)
      (querySize : raw.length ≤ size)
      (routeSize : (routeWord (Route.direct (level := l) reply)).length ≤ size)
      (replySize : (replyArgument (reply, saved)).length ≤ size)
      (next : Executes p size allowance l fuel (p.resume l (reply, saved)) b tail) :
      Executes p size allowance l (fuel + 1) state b (.direct raw reply :: tail)
  | child {l fuel state raw saved lower entry childEvents reply b tail}
      (step : p.step l state = .query raw saved)
      (route : p.route l raw = .child lower entry)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.query raw saved)).length ≤ size)
      (querySize : raw.length ≤ size)
      (routeSize : (routeWord (Route.child lower entry)).length ≤ size)
      (replySize : (replyArgument (reply, saved)).length ≤ size)
      (invoke : Executes p size allowance ⟨lower.val, by omega⟩ allowance entry reply childEvents)
      (next : Executes p size allowance l fuel (p.resume l (reply, saved)) b tail) :
      Executes p size allowance l (fuel + 1) state b
        (.child raw lower.val entry childEvents reply :: tail)

/-- Deterministic evaluation with an allowance for the number of transitions per
invocation. The recursion order is level first, then remaining allowance. -/
def interpret (p : Program depth) (allowance : Nat) (l : Level depth) (fuel : Nat)
    (state : Word) : Option (Bool × List Event) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
    match p.step l state with
    | .return b => some (b, [])
    | .continue os saved => do
      let (b, events) ← interpret p allowance l fuel saved
      pure (b, os.map Event.observe ++ events)
    | .query raw saved => do
      match p.route l raw with
      | .direct reply =>
        let (b, events) ← interpret p allowance l fuel (p.resume l (reply, saved))
        pure (b, .direct raw reply :: events)
      | .child lower entry =>
        let (reply, childEvents) ← interpret p allowance ⟨lower.val, by omega⟩ allowance entry
        let (b, events) ← interpret p allowance l fuel (p.resume l (reply, saved))
        pure (b, .child raw lower.val entry childEvents reply :: events)
termination_by (l.val, fuel)
decreasing_by all_goals first | exact Prod.Lex.right _ (by omega) | exact Prod.Lex.left _ _ lower.isLt

def interpretInput (p : Program depth) (allowance : Nat) (input : Word) :
    Option (Bool × List Event) :=
  match p.start input with
  | .direct b => some (b, [])
  | .invoke entry => interpret p allowance (root depth) allowance entry

def decide (p : Program depth) (calls : Polynomial Nat) (input : Word) : Bool :=
  ((interpretInput p (calls.eval input.length) input).map Prod.fst).getD false

def Bounded (p : Program depth) (sizes calls : Polynomial Nat) : Prop :=
  ∀ input : Word,
    let size := sizes.eval input.length
    let allowance := calls.eval input.length
    input.length ≤ size ∧ (startWord (p.start input)).length ≤ size ∧
    match p.start input with
    | .direct _ => True
    | .invoke entry => ∃ b events, Executes p size allowance (root depth) allowance entry b events

/-- The interval of a nested invocation is its entry and exit pair. All other
elapsed time is included in the local cost, including the prefix of an invocation,
observation production, and the work following the final observation. -/
inductive Replay (atTime : Nat → Word → Prop)
    (entryAt : Nat → Nat → Word → Prop) (exitAt : Nat → Nat → Bool → Prop)
    (localBound : Nat) :
    List Event → Nat → Nat → Nat → Prop
  | done {begin finish} (order : begin ≤ finish) :
      Replay atTime entryAt exitAt localBound [] begin finish (finish - begin)
  | observe {o tail begin cut next finish cost}
      (prepare : begin ≤ cut) (observed : atTime cut o.word)
      (wait : cut + o.delay + 1 ≤ next)
      (rest : Replay atTime entryAt exitAt localBound tail next finish cost) :
      Replay atTime entryAt exitAt localBound (.observe o :: tail) begin finish (next - begin + cost)
  | direct {raw reply tail begin queryCut replyCut next finish cost}
      (prepare : begin ≤ queryCut) (query : atTime queryCut raw)
      (beforeReply : queryCut < replyCut) (answer : atTime replyCut (replyWord reply))
      (beforeNext : replyCut < next)
      (rest : Replay atTime entryAt exitAt localBound tail next finish cost) :
      Replay atTime entryAt exitAt localBound (.direct raw reply :: tail) begin finish (next - begin + cost)
  | child {raw level entry events reply tail begin queryCut enter leave replyCut next finish cost childCost}
      (prepare : begin ≤ queryCut) (query : atTime queryCut raw)
      (beforeChild : queryCut < enter) (duringChild : enter < leave)
      (entered : entryAt enter level entry) (returned : exitAt leave level reply)
      (invocation : Replay atTime entryAt exitAt localBound events enter leave childCost)
      (childBound : childCost ≤ localBound)
      (afterChild : leave ≤ replyCut) (answer : atTime replyCut (replyWord reply))
      (beforeNext : replyCut < next)
      (rest : Replay atTime entryAt exitAt localBound tail next finish cost) :
      Replay atTime entryAt exitAt localBound (.child raw level entry events reply :: tail) begin finish
        (enter - begin + (next - leave) + cost)

inductive Boundary where
  | internal
  | entry (level : Nat)
  | exit (level : Nat) (answer : Bool)

/-- The driver's entry and exit labels are disjoint. At entry, the argument
is present in the invocation's word stack, in its original orientation. -/
structure Ports (tm : Turing.FinTM2) where
  observation : tm.K
  observationAlphabet : tm.Γ observation ≃ Bool
  boundary : tm.Λ → Boundary
  entryStack : Nat → tm.K
  entryAlphabet : ∀ level, tm.Γ (entryStack level) ≃ Bool

def atConfiguration (tm : Turing.FinTM2) (input : List (tm.Γ tm.k₀))
    (runLength tick : Nat) (test : tm.Cfg → Prop) : Prop :=
  tick ≤ runLength ∧ ∃ cfg : tm.Cfg,
    (flip Option.bind tm.step)^[tick] (some (Turing.initList tm input)) = some cfg ∧ test cfg

def Ports.observed {tm : Turing.FinTM2} (ports : Ports tm)
    (input : List (tm.Γ tm.k₀)) (runLength tick : Nat) (bits : Word) : Prop :=
  atConfiguration tm input runLength tick fun cfg =>
    (cfg.stk ports.observation).map ports.observationAlphabet = bits

def Ports.entered {tm : Turing.FinTM2} (ports : Ports tm)
    (input : List (tm.Γ tm.k₀)) (runLength tick level : Nat) (entry : Word) : Prop :=
  atConfiguration tm input runLength tick fun cfg =>
    cfg.l.map ports.boundary = some (.entry level) ∧
      (cfg.stk (ports.entryStack level)).map (ports.entryAlphabet level) = entry

def Ports.returned {tm : Turing.FinTM2} (ports : Ports tm)
    (input : List (tm.Γ tm.k₀)) (runLength tick level : Nat) (answer : Bool) : Prop :=
  atConfiguration tm input runLength tick fun cfg =>
    cfg.l.map ports.boundary = some (.exit level answer)

def InterpreterCorrect : Prop :=
  ∀ {depth} {p : Program depth} {size allowance l fuel state b events},
    Executes p size allowance l fuel state b events →
      interpret p allowance l fuel state = some (b, events)

end TopicsUA.CSP.OracleDriverSpec

namespace TopicsUA.CSP.OracleDriver

open TimeModelSpec (Word)
open OracleDriverSpec
open Turing TM2.Stmt
open Function (update)

/-- Exact finite run, with the same step iteration used by the time model. -/
def ExactRun {C : Type} (step : C → Option C) (a b : C) (steps : Nat) : Prop :=
  (flip Option.bind step)^[steps] (some a) = some b

/-- A subroutine bank has its own finite stacks and control. Its interface
translates the input and output symbols without imposing a common internal alphabet. -/
structure Routine where
  tm : FinTM2
  finiteAlphabet : ∀ k, Fintype (tm.Γ k)
  inputAlphabet : tm.Γ tm.k₀ ≃ Bool
  outputAlphabet : tm.Γ tm.k₁ ≃ Bool

namespace Routine

def realizes (r : Routine) (f : Word → Word) (bound : Polynomial Nat) : Prop :=
  ∀ w, Nonempty (TM2OutputsInTime r.tm (w.map r.inputAlphabet.symm)
    (some ((f w).map r.outputAlphabet.symm)) (bound.eval w.length))

end Routine

/-- Additional labels used while moving a routine argument or result. -/
abbrev CallLabel {I K L : Type} (banks : I → Routine) :=
  Σ i : I, (K × L) × (Fin 4 ⊕ (banks i).tm.Λ)

section Banks

variable {I K L : Type} (banks : I → Routine)

abbrev Stack := (Option K) ⊕ (Σ i : I, (banks i).tm.K)
abbrev Label := L ⊕ CallLabel (K := K) (L := L) banks
abbrev Store := Option Bool × (∀ i : I, (banks i).tm.σ)

abbrev Alphabet : Stack (K := K) banks → Type
  | .inl _ => Bool
  | .inr ⟨i, k⟩ => (banks i).tm.Γ k

abbrev Stmt := TM2.Stmt (Alphabet (K := K) banks) (Label (K := K) (L := L) banks) (Store banks)
abbrev Config := TM2.Cfg (Alphabet (K := K) banks) (Label (K := K) (L := L) banks) (Store banks)

abbrev wordStack (k : K) : Stack (K := K) banks := .inl (some k)

abbrev copyStack : Stack (K := K) banks := .inl none

abbrev bankStack (i : I) (k : (banks i).tm.K) : Stack (K := K) banks := .inr ⟨i, k⟩

def callLabel (i : I) (dst : K) (next : L) (phase : Fin 4 ⊕ (banks i).tm.Λ) :
    Label (K := K) (L := L) banks :=
  .inr ⟨i, (dst, next), phase⟩

def initialStore : Store banks := (none, fun i => (banks i).tm.initialState)

variable [DecidableEq I]

def setBankState (i : I) (st : Store banks) (v : (banks i).tm.σ) : Store banks :=
  (st.1, update st.2 i v)

/-- Translation of each source statement affects only its bank. The source
halt jumps to output decoding while retaining the source final state. -/
def liftStmt (i : I) (dst : K) (next : L) :
    TM2.Stmt (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ → Stmt (K := K) (L := L) banks
  | .push k f s => push (bankStack banks i k) (fun st => f (st.2 i)) (liftStmt i dst next s)
  | .peek k f s =>
    peek (bankStack banks i k) (fun st x => setBankState banks i st (f (st.2 i) x))
      (liftStmt i dst next s)
  | .pop k f s =>
    pop (bankStack banks i k) (fun st x => setBankState banks i st (f (st.2 i) x))
      (liftStmt i dst next s)
  | .load f s => load (fun st => setBankState banks i st (f (st.2 i))) (liftStmt i dst next s)
  | .branch f s t => branch (fun st => f (st.2 i)) (liftStmt i dst next s) (liftStmt i dst next t)
  | .goto f => goto (fun st => callLabel banks i dst next (.inr (f (st.2 i))))
  | .halt => goto (fun _ => callLabel banks i dst next (.inl 2))

/-- Replace one bank by a machine's configuration, leaving the other
stacks and finite control as they were. -/
def withBank (i : I) (dst : K) (next : L) (base : Config (K := K) (L := L) banks)
    (c : TM2.Cfg (banks i).tm.Γ (banks i).tm.Λ (banks i).tm.σ) : Config (K := K) (L := L) banks where
  l := some (callLabel banks i dst next (c.l.elim (.inl 2) Sum.inr))
  var := setBankState banks i base.var c.var
  stk
    | .inl k => base.stk (.inl k)
    | .inr ⟨j,k⟩ => if h : j = i then (by subst j; exact c.stk k) else base.stk (.inr ⟨j,k⟩)

instance stackDecidableEq [DecidableEq K] : DecidableEq (Stack (K := K) banks) := by
  letI (i : I) : DecidableEq (banks i).tm.K := (banks i).tm.kDecidableEq
  infer_instance

variable [DecidableEq K]

abbrev remember (st : Store banks) (bit : Option Bool) : Store banks := (bit, st.2)

/-- One iteration of reversing and optionally recoding a stack word.
Both end-of-word testing and the final jump use one transition. -/
def moveStmt (src dst : Stack (K := K) banks) (read : Alphabet banks src → Bool)
    (write : Bool → Alphabet banks dst) (here next : Label (K := K) (L := L) banks) :
    Stmt (K := K) (L := L) banks :=
  pop src (fun st bit => remember banks st (bit.map read))
    (branch (fun st => st.1.isSome)
      (push dst (fun st => write (st.1.getD false)) (goto fun _ => here))
      (goto fun _ => next))

def clearStmt (src : Stack (K := K) banks) (here next : Label (K := K) (L := L) banks) :
    Stmt (K := K) (L := L) banks :=
  pop src (fun st bit => remember banks st (bit.map fun _ => true))
    (branch (fun st => st.1.isSome) (goto fun _ => here) (goto fun _ => next))

/-- Start a subroutine call by consuming the caller's argument word. -/
def enterCall (here : L) (i : I) (src dst : K) (next : L) : Stmt (K := K) (L := L) banks :=
  moveStmt banks (wordStack banks src) (copyStack banks) id id (.inl here)
    (callLabel banks i dst next (.inl 1))

/-- Attach the finite control for the actual call. The argument and result
are reversed twice, and only the routine's own steps use its internal stacks. -/
def link (driver : L → Stmt (K := K) (L := L) banks) :
    Label (K := K) (L := L) banks → Stmt (K := K) (L := L) banks
  | .inl l => driver l
  | .inr ⟨i, (dst, next), .inr l⟩ => liftStmt banks i dst next ((banks i).tm.m l)
  | .inr ⟨i, (dst, next), .inl phase⟩ =>
    match phase.val with
    | 1 => moveStmt banks (copyStack banks) (bankStack banks i (banks i).tm.k₀) id
        (banks i).inputAlphabet.symm (callLabel banks i dst next (.inl 1))
        (callLabel banks i dst next (.inr (banks i).tm.main))
    | 2 => moveStmt banks (bankStack banks i (banks i).tm.k₁) (copyStack banks)
        (banks i).outputAlphabet id (callLabel banks i dst next (.inl 2))
        (callLabel banks i dst next (.inl 3))
    | 3 => moveStmt banks (copyStack banks) (wordStack banks dst) id id
        (callLabel banks i dst next (.inl 3)) (.inl next)
    | _ => halt

def joinedWords (banks : I → Routine) (words : Option K → Word) :
    (k : Stack (K := K) banks) → List (Alphabet banks k)
  | .inl k => words k
  | .inr _ => []

/-- A driver boundary has only ordinary bit words. Routine banks have all
been restored to their initial states and have empty stacks. -/
abbrev quiet (banks : I → Routine) (label : L) (words : Option K → Word) :
    Config (K := K) (L := L) banks :=
  ⟨some (.inl label), initialStore banks, joinedWords banks words⟩

section Finite

variable [Fintype I] [Fintype K] [Fintype L]

abbrev machine (driver : L → Stmt (K := K) (L := L) banks) (input output : K) (entry : L) :
    FinTM2 := by
  letI (i : I) : Fintype (banks i).tm.K := (banks i).tm.kFin
  letI (i : I) : Fintype (banks i).tm.Λ := (banks i).tm.ΛFin
  letI (i : I) : Fintype (banks i).tm.σ := (banks i).tm.σFin
  exact
    { K := Stack (K := K) banks
      k₀ := wordStack banks input
      k₁ := wordStack banks output
      Γ := Alphabet banks
      Λ := Label banks
      main := .inl entry
      σ := Store banks
      initialState := initialStore banks
      m := link banks driver }

end Finite

end Banks

section Scheduler

variable {depth : Nat}

inductive Key (depth : Nat) where
  | input
  | output
  | observation
  | buffer
  | argument
  | saved (level : Level depth)
  deriving DecidableEq, Fintype

inductive Phase (depth : Nat) where
  | loadInput
  | startTag
  | startAnswer
  | entry
  | step
  | stepTag
  | stepAnswer
  | exit (answer : Bool)
  | stepBranch
  | observationTag
  | field (query : Bool)
  | deliver (query : Bool)
  | observationCut
  | clearObservation
  | queryCut
  | queryArgument
  | route
  | routeTag
  | routeAnswer
  | routeLevel (current : Level depth)
  | childArgument (child : Level depth)
  | childReady (child : Level depth)
  | showReply (reply : Bool)
  | replyCut (reply : Bool)
  | prependReply (reply : Bool)
  | resume
  | finish
  | malformed
  deriving Fintype

abbrev Callers (depth : Nat) := Level depth → Option (Level depth)

structure Control (depth : Nat) where
  callers : Callers depth
  level : Level depth
  phase : Phase depth
  deriving Fintype

/-- Start, step, route and resume use a finite bank for each relevant level. -/
abbrev RoutineId (depth : Nat) := Option (Level depth × Fin 3)

variable (banks : RoutineId depth → Routine)

abbrev DriverStmt := Stmt (K := Key depth) (L := Control depth) banks

abbrev DriverConfig := Config (K := Key depth) (L := Control depth) banks

/-- Pop a bit and dispatch immediately. If the selected statement is a
jump, it can reset the temporary bit register in the same TM2 step. -/
def readBit (k : Key depth) (next : Option Bool → DriverStmt banks) :
    DriverStmt banks :=
  pop (wordStack banks k) (fun st b => remember banks st b)
    (branch (fun st => st.1.isSome)
      (branch (fun st => st.1.getD false) (next (some true)) (next (some false)))
      (next none))

def scheduler (ctl : Control depth) : DriverStmt banks :=
  let l := ctl.level
  let atPhase : Phase depth → Control depth := fun label => { ctl with phase := label }
  let gotoControl : Control depth → DriverStmt banks := fun dest =>
    load (fun st => remember banks st none) (goto fun _ => .inl dest)
  let jump : Phase depth → DriverStmt banks := fun phase => gotoControl (atPhase phase)
  let pushBit : Key depth → Bool → DriverStmt banks → DriverStmt banks :=
    fun k b next => push (wordStack banks k) (fun _ => b) next
  let move : Key depth → Key depth → Control depth → DriverStmt banks :=
    fun src dst next => moveStmt banks (wordStack banks src) (wordStack banks dst)
      id id (.inl ctl) (.inl next)
  let clear : Key depth → Phase depth → DriverStmt banks :=
    fun k phase => clearStmt banks (wordStack banks k) (.inl ctl) (.inl (atPhase phase))
  let call : RoutineId depth → Key depth → Key depth → Phase depth → DriverStmt banks :=
    fun id src dst phase => enterCall banks ctl id src dst (atPhase phase)
  let bad := jump .malformed
  match ctl.phase with
  | .loadInput => call none .input (.saved l) .startTag
  | .startTag =>
    readBit banks (.saved l) fun
      | some false => jump .startAnswer
      | some true => jump .entry
      | none => bad
  | .startAnswer =>
    readBit banks (.saved l) fun
      | some b => pushBit .output b (jump .finish)
      | none => bad
  | .entry => jump .step
  | .step => call (some (l, 0)) (.saved l) (.saved l) .stepTag
  | .stepTag =>
    readBit banks (.saved l) fun
      | some false => jump .stepBranch
      | some true => jump .stepAnswer
      | none => bad
  | .stepAnswer =>
    readBit banks (.saved l) fun
      | some b => jump (.exit b)
      | none => bad
  | .exit b =>
    match ctl.callers l with
    | none => pushBit .output b (jump .finish)
    | some parent => gotoControl ⟨update ctl.callers l none, parent, .showReply b⟩
  | .stepBranch =>
    readBit banks (.saved l) fun
      | some false => jump .observationTag
      | some true => jump (.field true)
      | none => bad
  | .observationTag =>
    readBit banks (.saved l) fun
      | some false => jump .step
      | some true => jump (.field false)
      | none => bad
  | .field query =>
    readBit banks (.saved l) fun
      | some false => jump (.deliver query)
      | some true =>
        readBit banks (.saved l) fun
          | some b =>
            let collect := pushBit .buffer b (jump (.field query))
            if query then pushBit .argument b collect else collect
          | none => bad
      | none => bad
  | .deliver query =>
    move .buffer .observation (atPhase (if query then .queryCut else .observationCut))
  | .observationCut =>
    readBit banks (.saved l) fun
      | some true => jump .observationCut
      | some false => jump .clearObservation
      | none => bad
  | .clearObservation => clear .observation .observationTag
  | .queryCut => move .argument .buffer (atPhase .queryArgument)
  | .queryArgument => clear .observation .route
  | .route => call (some (l, 1)) .buffer .argument .routeTag
  | .routeTag =>
    readBit banks .argument fun
      | some false => jump .routeAnswer
      | some true => jump (.routeLevel 0)
      | none => bad
  | .routeAnswer =>
    readBit banks .argument fun
      | some b => jump (.showReply b)
      | none => bad
  | .routeLevel current =>
    readBit banks .argument fun
      | some false =>
        if current.val < l.val then jump (.childArgument current) else bad
      | some true =>
        if h : current.val + 1 < depth + 1 then jump (.routeLevel ⟨current.val + 1, h⟩)
        else bad
      | none => bad
  | .childArgument child =>
    -- The child uses the argument stack directly after copying its word
    -- in the same orientation through the buffer.
    move .argument .buffer (atPhase (.childReady child))
  | .childReady child =>
    move .buffer (.saved child) ⟨update ctl.callers child (some l), child, .entry⟩
  | .showReply b =>
    pushBit .observation b (pushBit .observation false
      (pushBit .observation true (pushBit .observation true (jump (.replyCut b)))))
  | .replyCut b => clear .observation (.prependReply b)
  | .prependReply b => pushBit (.saved l) b (jump .resume)
  | .resume => call (some (l, 2)) (.saved l) (.saved l) .step
  | .finish => load (fun _ => initialStore banks) halt
  | .malformed => load (fun _ => initialStore banks) halt

def startControl (depth : Nat) : Control depth := ⟨fun _ => none, root depth, .loadInput⟩

abbrev driverMachine : FinTM2 :=
  machine banks (scheduler banks) .input .output (startControl depth)

def boundary : (driverMachine banks).Λ → Boundary
  | .inr _ => .internal
  | .inl ctl =>
    match ctl.phase with
    | .entry => .entry ctl.level.val
    | .exit b => .exit ctl.level.val b
    | _ => .internal

def ports : Ports (driverMachine banks) where
  observation := wordStack banks .observation
  observationAlphabet := Equiv.refl Bool
  boundary := boundary banks
  entryStack level := wordStack banks (.saved (if h : level < depth + 1 then ⟨level, h⟩ else root depth))
  entryAlphabet _ := Equiv.refl Bool

abbrev DriverWords (depth : Nat) := Option (Key depth) → Word

abbrev running (callers : Callers depth) (level : Level depth) (phase : Phase depth)
    (words : DriverWords depth) : DriverConfig banks :=
  quiet banks ⟨callers, level, phase⟩ words

/-- A chosen TimeModel machine, retaining both word encodings and the checked
halting derivation on each argument. -/
structure WordRoutine {X Y : Type} (source : X → Word) (target : Y → Word) (f : X → Y) where
  code : Turing.TM2ComputableInPolyTime source target f
  finiteAlphabet : ∀ k, Fintype (code.tm.Γ k)

namespace WordRoutine

variable {X Y : Type} {source : X → Word} {target : Y → Word} {f : X → Y}

def bank (r : WordRoutine source target f) : Routine where
  tm := r.code.tm
  finiteAlphabet := r.finiteAlphabet
  inputAlphabet := r.code.inputAlphabet
  outputAlphabet := r.code.outputAlphabet

/-- Actual number of transitions in the checked run of a word routine. -/
def work (r : WordRoutine source target f) (x : X) : Nat :=
  (r.code.outputsFun x).steps

end WordRoutine

structure Installed (p : Program depth) where
  start : WordRoutine id startWord p.start
  step : ∀ l, WordRoutine id transitionWord (p.step l)
  route : ∀ l, WordRoutine id routeWord (p.route l)
  resume : ∀ l, WordRoutine replyArgument id (p.resume l)

namespace Installed

variable {p : Program depth}

def bankFamily (r : Installed p) : RoutineId depth → Routine
  | none => r.start.bank
  | some (l, op) =>
    match op.val with
    | 0 => (r.step l).bank
    | 1 => (r.route l).bank
    | _ => (r.resume l).bank

end Installed

end Scheduler

end TopicsUA.CSP.OracleDriver

namespace TopicsUA.CSP.OracleDriverSpec

open TimeModelSpec (Word)
open OracleDriver
open Function (update)

/-- Ordinary stacks at invocation boundaries. At these cuts all shared scratch,
input, output, and subroutine stacks are empty. -/
def frames {depth : Nat} (saved : Level depth → Word) : DriverWords depth
  | some (.saved l) => saved l
  | _ => []

def callCost (argument result : Word) (work : Nat) : Nat :=
  2 * (argument.length + 1) + work + 2 * (result.length + 1)

variable {depth : Nat} {p : Program depth}

def atCut (r : Installed p) (input : Word) (tick : Nat) (cfg : DriverConfig r.bankFamily) : Prop :=
  let tm := driverMachine r.bankFamily
  ExactRun tm.step (Turing.initList tm input) cfg tick

def sees (r : Installed p) (input : Word) (tick : Nat) (bits : Word) : Prop :=
  (ports r.bankFamily).observed input tick tick bits

def enters (r : Installed p) (input : Word) (tick level : Nat) (entry : Word) : Prop :=
  (ports r.bankFamily).entered input tick tick level entry

def exits (r : Installed p) (input : Word) (tick level : Nat) (answer : Bool) : Prop :=
  (ports r.bankFamily).returned input tick tick level answer

def startCost (r : Installed p) (input : Word) : Nat :=
  callCost input (startWord (p.start input)) (r.start.work input)

/-- Exact configurations before the step routine is entered and after it
has been run and its result delivered, using the installed machine's actual
number of steps and the scans needed at the two ends of the call. -/
def StepWindow (r : Installed p) (input : Word) (callers : Callers depth) (l : Level depth)
    (outer : Level depth → Word) (state : Word) (outcome : Transition) (a z : Nat) : Prop :=
  p.step l state = outcome ∧
  atCut r input a (running r.bankFamily callers l .step (frames (update outer l state))) ∧
  atCut r input z (running r.bankFamily callers l .stepTag
    (frames (update outer l (transitionWord outcome)))) ∧
  z = a + callCost state (transitionWord outcome) ((r.step l).work state)

def RouteWindow (r : Installed p) (input : Word) (callers : Callers depth) (l : Level depth)
    (outer : Level depth → Word) (raw saved : Word) (outcome : Route l) (a z : Nat) : Prop :=
  p.route l raw = outcome ∧
  atCut r input a (running r.bankFamily callers l .route
    (update (frames (update outer l saved)) (some .buffer) raw)) ∧
  atCut r input z (running r.bankFamily callers l .routeTag
    (update (frames (update outer l saved)) (some .argument) (routeWord outcome))) ∧
  z = a + callCost raw (routeWord outcome) ((r.route l).work raw)

def ResumeWindow (r : Installed p) (input : Word) (callers : Callers depth) (l : Level depth)
    (outer : Level depth → Word) (reply : Bool) (saved : Word) (a z : Nat) : Prop :=
  let arg := replyArgument (reply, saved)
  let result := p.resume l (reply, saved)
  atCut r input a (running r.bankFamily callers l .resume (frames (update outer l arg))) ∧
  atCut r input z (running r.bankFamily callers l .step (frames (update outer l result))) ∧
  z = a + callCost arg result ((r.resume l).work (reply, saved))

/-- Configuration correspondence for each interpreter transition, on the
canonical linked TM2. The same child intervals used for elapsed charging
contain the child's own checked work. A continue with no observations still
has a step window and a boundary for its new continuation. -/
inductive Scheduled (r : Installed p) (input : Word) (localBound : Nat) :
    Callers depth → Level depth → (Level depth → Word) → Word → Bool → List Event →
      Nat → Nat → Nat → Prop
  | return {c l outer state b begin stepped finish}
      (step : StepWindow r input c l outer state (.return b) begin stepped)
      (finished : finish = stepped + 2)
      (cleared : atCut r input finish
        (running r.bankFamily c l (.exit b) (frames (update outer l [])))) :
      Scheduled r input localBound c l outer state b [] begin finish (finish - begin)
  | continue {c l outer state os saved b tail begin stepped next finish cost}
      (step : StepWindow r input c l outer state (.continue os saved) begin stepped)
      (order : stepped + 2 < next)
      (delivered : Replay (sees r input) (enters r input) (exits r input)
        localBound (os.map Event.observe) stepped next (next - stepped))
      (rest : Scheduled r input localBound c l outer saved b tail next finish cost) :
      Scheduled r input localBound c l outer state b (os.map Event.observe ++ tail)
        begin finish (next - begin + cost)
  | direct {c l outer state raw saved reply b tail begin stepped queryCut ra rz replyCut sa next finish cost}
      (step : StepWindow r input c l outer state (.query raw saved) begin stepped)
      (queryOrder : stepped ≤ queryCut) (query : sees r input queryCut raw)
      (routeOrder : queryCut < ra) (route : RouteWindow r input c l outer raw saved (.direct reply) ra rz)
      (resultOrder : rz < replyCut) (answer : sees r input replyCut (replyWord reply))
      (resumeOrder : replyCut < sa) (resume : ResumeWindow r input c l outer reply saved sa next)
      (rest : Scheduled r input localBound c l outer (p.resume l (reply, saved)) b tail next finish cost) :
      Scheduled r input localBound c l outer state b (.direct raw reply :: tail)
        begin finish (next - begin + cost)
  | child {c l outer state raw saved lower entry childEvents reply b tail begin stepped queryCut ra rz
           enter leave replyCut sa next finish cost childCost}
      (step : StepWindow r input c l outer state (.query raw saved) begin stepped)
      (queryOrder : stepped ≤ queryCut) (query : sees r input queryCut raw)
      (routeOrder : queryCut < ra) (route : RouteWindow r input c l outer raw saved (.child lower entry) ra rz)
      (childOrder : rz < enter)
      (entered :
        let child : Level depth := ⟨lower.val, by omega⟩
        atCut r input enter (running r.bankFamily (update c child (some l)) child .entry
          (frames (update (update outer l saved) child entry))))
      (invocation :
        let child : Level depth := ⟨lower.val, by omega⟩
        Scheduled r input localBound (update c child (some l)) child
          (update outer l saved) entry reply childEvents (enter + 1) leave childCost)
      (childBound : 1 + childCost ≤ localBound)
      (replyOrder : leave < replyCut) (answer : sees r input replyCut (replyWord reply))
      (resumeOrder : replyCut < sa) (resume : ResumeWindow r input c l outer reply saved sa next)
      (rest : Scheduled r input localBound c l outer (p.resume l (reply, saved)) b tail next finish cost) :
      Scheduled r input localBound c l outer state b
        (.child raw lower.val entry childEvents reply :: tail)
        begin finish (enter - begin + (next - leave) + cost)

/-- The run's input setup, recursive work, and output cleanup in the Boolean
word interface. Each tick is counted from the machine's initial configuration. -/
def History (r : Installed p) (calls setupTime localTime : Polynomial Nat)
    (input : Word) (steps : Nat) : Prop :=
  let n := input.length
  let ps := ports r.bankFamily
  match p.start input with
  | .direct _ => steps = startCost r input + 3 ∧ steps ≤ setupTime.eval n
  | .invoke entry =>
    ∃ events begin finish cost,
      interpretInput p (calls.eval n) input = some (decide p calls input, events) ∧
      begin = startCost r input + 1 ∧ steps = finish + 2 ∧ begin < finish ∧
      ps.entered input steps begin depth entry ∧
      ps.returned input steps finish depth (decide p calls input) ∧
      begin + (steps - finish) ≤ setupTime.eval n ∧ 1 + cost ≤ localTime.eval n ∧
      Scheduled r input (localTime.eval n) (fun _ => none) (root depth) (fun _ => [])
        entry (decide p calls input) events (begin + 1) finish cost ∧
      Replay (ps.observed input steps) (ps.entered input steps) (ps.returned input steps)
        (localTime.eval n) events begin finish (1 + cost)

def DriverTime : Prop :=
  ∀ {depth} (p : Program depth) (sizes calls : Polynomial Nat),
    Verified p → Bounded p sizes calls →
    ∃ (r : Installed p) (totalTime setupTime localTime : Polynomial Nat),
      let tm := driverMachine r.bankFamily
      Nonempty (∀ k, Fintype (tm.Γ k)) ∧
      ∃ runs : ∀ input : Word,
          Turing.TM2OutputsInTime tm input (some [decide p calls input]) (totalTime.eval input.length),
        ∀ input : Word, History r calls setupTime localTime input (runs input).steps

end TopicsUA.CSP.OracleDriverSpec
