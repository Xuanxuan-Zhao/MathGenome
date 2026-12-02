import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.OracleDriver

namespace TopicsUA.CSP.ConsistencyStageSpec

open FiniteDecisionSpec
open TimeModelSpec (Word unary)
open IrreducibilityQueriesSpec (Query FailedPin preparePin)
open Affine.LearningSpec (ExplicitTermination)
open scoped BigOperators

universe u v

section Reference

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- Boundaries in the execution of a single invocation. A local pin block is
charged for all its visits, including cached replies and direct base cases. -/
inductive Event (w : (Fin m → A) → A) where
  | query (raw : Frame.{u,0} w) (reply : Bool)
  | classPins (variableIndex count : ℕ)
  | classPinReply (componentRoot seedVariable : ℕ) (seedLabels : List ℕ)
      (testedVariable : ℕ) (value : A) (reply : Bool)
  | weakenedPins (variableIndex count : ℕ)
  | pinReply (value : A) (reply : Bool)
  | closure (caps : List (List A)) (reply : Bool) (tuples : ℕ)
  | stage (current : Frame.{u,0} w)

abbrev Log (w : (Fin m → A) → A) := List (Event w)

private def scan {X : Type*} (work : X → Bool × Log w) (stop : Bool) :
    List X → Log w
  | [] => []
  | x :: xs =>
    let (b, log) := work x
    if b == stop then log else log ++ scan work stop xs

private def request (call : Frame.{u,0} w → Bool) : Option (Frame.{u,0} w) → Bool × Log w
  | none => (false, [])
  | some raw => let b := call raw; (b, [.query raw b])

private def closureLog (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) : Log w :=
  [.closure (S.vars.map fun x => (S.values x).filterMap fun a =>
      if a ∈ C x then some a.val else none)
    (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))))
    (∑ x, (C x).card ^ m)]

/-- The closure test at a single-coordinate cap checks only its changed
mask. Every unchanged domain is closed by the frame invariant. -/
def capAtClosureEvent (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) : Event w :=
  let caps : ∀ y, Finset (S.D y) := fun y => if e : x = y then e ▸ C else Finset.univ
  .closure (S.vars.map fun y => (S.values y).filterMap fun a =>
      if a ∈ caps y then some a.val else none)
    (decide (Frame.operationClosed (w := w) (Frame.eraseSubtype C))) (C.card ^ m)

omit [Fintype A] in
theorem capAt_operationClosed_iff (S : Frame.{u,0} w) (x : S.Variable)
    (C : Finset (S.D x)) :
    (∀ y, Frame.operationClosed (w := w) (Frame.eraseSubtype
      (if e : x = y then e ▸ C else Finset.univ))) ↔
      Frame.operationClosed (w := w) (Frame.eraseSubtype C) := by
  constructor
  · intro h
    simpa using h x
  · intro h y
    by_cases eq : x = y
    · subst y
      simpa using h
    · rw [dite_eq_right eq, show Frame.eraseSubtype (Finset.univ : Finset (S.D y)) = S.domains y by
        ext a
        simp only [Frame.eraseSubtype, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun ⟨b, hb⟩ => hb ▸ b.property, fun ha => ⟨⟨a, ha⟩, rfl⟩⟩]
      intro input
      exact S.closed y () (fun i => (input i).val) (fun i => (input i).property)

private def capAtLog (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) : Log w :=
  if C.Nonempty ∧ C ⊂ Finset.univ then
    [capAtClosureEvent S x C]
  else []

private def pinLog (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x)
    (call : Frame.{u,0} w → Bool) : Bool × Log w :=
  let C : ∀ y, Finset (S.D y) := fun y => if e : x = y then {e ▸ a} else Finset.univ
  let (b, log) := request call (pinAt S x a)
  (b, closureLog S C ++ log)

private def cachedLog (S : Frame.{u,0} w) (q : Query S.D) (seen : PinCache S)
    (call : Frame.{u,0} w → Bool) : (Bool × PinCache S) × Log w :=
  let oracle := fun q => ((queryFrame S q).map call).getD false
  let answer := cachedReply S oracle q seen
  if (seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q)).isSome then (answer, [])
  else if q.singletonOnly then (answer, [])
  else
    let C := S.retained (fun x : q.retained => x.val) q.tables
    (answer, closureLog C q.caps ++ (request call (queryFrame S q)).2)

private def completeLog (C : Frame.{u,0} w) {d : ℕ} (rec : FailedPin C.D d)
    (seen : PinCache C)
    (call : Frame.{u,0} w → Bool) : Log w :=
  [.classPins (C.vars.idxOf rec.tested.val) (C.values rec.tested.val).length] ++
    (((C.values rec.tested.val).foldl (fun (cache, log) a =>
      let ((b, next), more) := cachedLog C (rec.repin a) cache call
      (next, log ++ more ++ [.pinReply a.val b])) (seen, [])).2)

/-- Identify a prepared initial class pin by the entry component root and
its seed label vector in the carrier order, together with the tested value. -/
def classPinReplyEvent (S : Frame.{u,0} w) (componentRoot : ℕ) {d : ℕ}
    (pin : IrreducibilityQueriesSpec.Pin S.D d) (reply : Bool) : Event w :=
  .classPinReply componentRoot (S.vars.idxOf pin.1.1)
    ((S.values pin.1.1).map fun a => (pin.1.2 a).val)
    (S.vars.idxOf pin.2.1) pin.2.2.val reply

private def firstPinLog (S : Frame.{u,0} w) (d componentRoot : ℕ) (call : Frame.{u,0} w → Bool) :
    List (IrreducibilityQueriesSpec.Pin S.D d) → PinCache S → Log w
  | [], _ => []
  | p :: ps, seen =>
    match IrreducibilityQueriesSpec.preparePin S.vars S.tables p with
    | none => firstPinLog S d componentRoot call ps seen
    | some rec =>
      let ((ok, next), log) := cachedLog S (rec.repin rec.value) seen call
      log ++ classPinReplyEvent S componentRoot p ok ::
        if ok then firstPinLog S d componentRoot call ps next
        else completeLog S rec next call

private def irreducibilityLog (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) : Log w :=
  (scan (fun root =>
    let C := testComponent S root
    let d := Fintype.card A
    let pins := orderedPins C d
    let oracle := fun q => ((queryFrame C q).map call).getD false
    let start := firstPinLog C d (S.vars.idxOf root) call pins []
    match firstFailed C d oracle pins [] with
    | none => (false, start)
    | some (rec, seen) =>
      let allowed := completePin C rec oracle seen
      (true, start ++ capAtLog S rec.tested.val.val allowed)) true (componentRoots S))

private def weakenedLog (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) : Log w :=
  let J := allWeakened S
  scan (fun x =>
    let group := [Event.weakenedPins (S.vars.idxOf x) (S.values x).length]
    let visits := (S.values x).flatMap fun a =>
      let (b, log) := pinLog J x a call
      log ++ [.pinReply a.val b]
    let allowed := Finset.univ.filter fun a => ((pinAt J x a).map call).getD false
    (decide (allowed ≠ Finset.univ),
      group ++ visits ++ capAtLog S x allowed)) true S.vars

/-- The result of a pass before entering the affine stage. A restart stores the
raw restricted frame, which the invocation normalizes before its next pass. -/
inductive Outcome (w : (Fin m → A) → A) where
  | answer (result : Bool)
  | restart (raw : Frame.{u,0} w)
  | affine (current : Frame.{u,0} w)

def restartOutcome (candidate : Option (Frame.{u,0} w)) : Outcome w :=
  match candidate with
  | none => .answer false
  | some raw => .restart raw

def referenceOutcome (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) : Outcome w :=
  match S.baseCase with
  | some b => .answer b
  | none =>
    match PairPropagation.Recipe.test S.tables with
    | .reject => .answer false
    | .restrict allowed =>
      restartOutcome (S.cap fun x => Finset.univ.filter fun a =>
        (⟨x, a⟩ : PairPropagation.Value S.D) ∈ allowed)
    | .certify =>
      match irreducibilityTest S call with
      | some out => restartOutcome out
      | none =>
        match subdirectTest S call with
        | some out => restartOutcome out
        | none =>
          match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
          | some ⟨x, C⟩ => restartOutcome (capAt S x C)
          | none => .affine S

def Outcome.finish (terminate : ExplicitTermination.{u,0}) (data : FixedData w)
    (call : Frame.{u,0} w → Bool) : Outcome w → Action.{u,0} w
  | .answer b => .answer b
  | .restart raw => .restart raw
  | .affine S => .answer (affineStage terminate data S call)

def ControlCorrespondence : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (terminate : ExplicitTermination.{u,0}) (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool),
    (referenceOutcome data S call).finish terminate data call = stage terminate data S call

/-- The chronological part of the invocation log through the non-affine
prefix. A rejected cap and a singleton-only class query consume no callback.
Completion visits still report the reply for each value, including cache hits. -/
def referenceLog (data : FixedData w) (S : Frame.{u,0} w)
    (call : Frame.{u,0} w → Bool) : Log w :=
  [.stage S] ++
    match S.baseCase with
    | some _ => []
    | none =>
      match PairPropagation.Recipe.test S.tables with
      | .reject => []
      | .restrict allowed =>
        closureLog S (fun x => Finset.univ.filter fun a =>
          (⟨x, a⟩ : PairPropagation.Value S.D) ∈ allowed)
      | .certify =>
        irreducibilityLog S call ++
        if (irreducibilityTest S call).isSome then [] else
          weakenedLog S call ++
          if (subdirectTest S call).isSome then [] else
            match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
            | some ⟨x, C⟩ => capAtLog S x C
            | none => []

def rawQueryWord (number : A ≃ Fin (Fintype.card A)) (raw : Frame.{u,0} w) : Word :=
  [false, false, false] ++ FrameEncodingSpec.frameWord number raw

def eventObservations (number : A ≃ Fin (Fintype.card A)) :
    Event w → List OracleDriverSpec.Observation
  | .query _ _ => []
  | .classPins x n => [⟨[false, false, true] ++ unary x ++ unary n, 0⟩]
  | .classPinReply root seed labels x a b =>
    [⟨[true, true, false, b] ++ unary root ++ unary seed ++
      FrameEncodingSpec.writeList unary labels ++ unary x ++ unary (number a).val, 0⟩]
  | .weakenedPins x n => [⟨[false, true, false] ++ unary x ++ unary n, 0⟩]
  | .pinReply a b => [⟨[false, true, true, b] ++ unary (number a).val, 0⟩]
  | .closure caps b n =>
    [⟨[true, false, false] ++
        FrameEncodingSpec.writeList
          (FrameEncodingSpec.writeList fun a => unary (number a).val) caps, n⟩,
     ⟨[true, true, true, b], 0⟩]
  | .stage S => [⟨[true, false, true] ++ FrameEncodingSpec.frameWord number S, 0⟩]

/-- Terminal tags consumed by the stage assembler. Both kinds of frame
outputs use the same canonical record encoding as raw queries. -/
def outcomeWord (number : A ≃ Fin (Fintype.card A)) : Outcome w → Word
  | .answer b => [false, b]
  | .restart raw => [true, false] ++ FrameEncodingSpec.frameWord number raw
  | .affine S => [true, true] ++ FrameEncodingSpec.frameWord number S

end Reference

section Script

variable {A : Type u} {m : Nat} {w : (Fin m → A) → A}

/-- A local computation emits one observation or suspends with room for one
Boolean answer. Each suspension has a continuation for either answer. -/
inductive Script (w : (Fin m → A) → A) (X : Type*) where
  | done (result : X)
  | observe (event : Event w) (localEvent : ∀ raw reply, event ≠ .query raw reply)
      (next : Script w X)
  | ask (raw : Frame.{u,0} w) (next : Bool → Script w X)

def Script.bind {X : Type*} {Y : Type*} (p : Script w X) (k : X → Script w Y) : Script w Y :=
  match p with
  | .done x => k x
  | .observe e localEvent next => .observe e localEvent (next.bind k)
  | .ask raw next => .ask raw (fun b => (next b).bind k)

instance : Monad (Script w) where
  pure := .done
  bind := Script.bind

def Script.run {X : Type*} (call : Frame.{u,0} w → Bool) :
    Script w X → X × Log w
  | .done x => (x, [])
  | .observe e _ next =>
      let (x, es) := next.run call
      (x, e :: es)
  | .ask raw next =>
      let b := call raw
      let (x, es) := (next b).run call
      (x, .query raw b :: es)

def report (event : Event w)
    (localEvent : ∀ raw reply, event ≠ .query raw reply := by
      intro raw reply eq
      cases eq) : Script w PUnit.{1} :=
  .observe event localEvent (.done PUnit.unit)

def requestScript (q : Option (Frame.{u,0} w)) : Script w Bool :=
  match q with
  | none => pure false
  | some raw => .ask raw (fun b => pure b)

/-- Read a reply for each query occurrence, including distinct occurrences
that emit identical words. Local replies never consume a stream position. -/
def Script.runOrdinal {X : Type*} (reply : Nat → Bool) :
    Script w X → Nat → X × Log w
  | .done result, _ => (result, [])
  | .observe event _ next, cursor =>
    let (result, rest) := next.runOrdinal reply cursor
    (result, event :: rest)
  | .ask raw next, cursor =>
    let b := reply cursor
    let (result, rest) := (next b).runOrdinal reply (cursor + 1)
    (result, .query raw b :: rest)

end Script

section Tests

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

def reportCap (S : Frame.{u,0} w) (C : ∀ x, Finset (S.D x)) : Script w PUnit.{1} :=
  report (.closure (S.vars.map fun x => (S.values x).filterMap fun a =>
      if a ∈ C x then some a.val else none)
    (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (C x))))
    (∑ x, (C x).card ^ m))

def reportCapAt (S : Frame.{u,0} w) (x : S.Variable) (C : Finset (S.D x)) :
    Script w PUnit.{1} :=
  if C.Nonempty ∧ C ⊂ Finset.univ then
    report (capAtClosureEvent S x C)
  else pure PUnit.unit

/-- A cache miss either answers the singleton-only query locally, or reports
closure and suspends for the raw capped frame if closure succeeded. -/
def runCachedPin (S : Frame.{u,0} w) (q : Query S.D) (seen : PinCache S) :
    Script w (Bool × PinCache S) :=
  match seen.find? (fun e => FiniteDecisionSpec.Query.same S e.1 q) with
  | some e => pure (e.2, seen)
  | none =>
    if q.singletonOnly then
      let b := q.reply (fun _ => false)
      pure (b, (q, b) :: seen)
    else
      let C := S.retained (fun x : q.retained => x.val) q.tables
      (reportCap C q.caps).bind fun _ =>
        (requestScript (FiniteDecisionSpec.queryFrame S q)).bind fun b =>
          pure (b, (q, b) :: seen)

/-- Complete at the same variable using the saved propagated labels,
projected tables, and the cache from the initial scan. -/
def completeClassPins (S : Frame.{u,0} w) {d : Nat} (rec : FailedPin S.D d)
    (seen : PinCache S) : Script w (Finset (S.D rec.tested.val)) :=
  let values := S.values rec.tested.val
  (report (.classPins (S.vars.idxOf rec.tested.val) values.length)).bind fun _ =>
    (values.foldlM (fun (state : Finset (S.D rec.tested.val) × PinCache S) a =>
      let (allowed, cache) := state
      (runCachedPin S (rec.repin a) cache).bind fun (b, next) =>
        (report (.pinReply a.val b)).bind fun _ =>
          pure (if b then insert a allowed else allowed, next)) (∅, seen)).bind
      fun result => pure result.1

def scanClassPins (S : Frame.{u,0} w) (d componentRoot : Nat) :
    List (IrreducibilityQueriesSpec.Pin S.D d) → PinCache S →
      Script w (Option (Σ x : S.Variable, Finset (S.D x)))
  | [], _ => pure none
  | p :: ps, seen =>
    match preparePin S.vars S.tables p with
    | none => scanClassPins S d componentRoot ps seen
    | some rec =>
      (runCachedPin S (rec.repin rec.value) seen).bind fun (ok, next) =>
        (report (classPinReplyEvent S componentRoot p ok) (by
          intro raw reply impossible
          cases impossible)).bind fun _ =>
          if ok then scanClassPins S d componentRoot ps next
          else (completeClassPins S rec next).bind fun allowed =>
            pure (some ⟨rec.tested.val, allowed⟩)

def scanComponents (S : Frame.{u,0} w) :
    List S.Variable → Script w (Option (Option (Frame.{u,0} w)))
  | [] => pure none
  | root :: roots =>
    let C := testComponent S root
    let d := Fintype.card A
    (scanClassPins C d (S.vars.idxOf root) (orderedPins C d) []).bind fun
      | none => scanComponents S roots
      | some ⟨x, allowed⟩ =>
        (reportCapAt S x.val allowed).bind fun _ => pure (some (capAt S x.val allowed))

def runWeakenedPin (S : Frame.{u,0} w) (x : S.Variable) (a : S.D x) :
    Script w Bool :=
  (reportCap S (fun y => if e : x = y then {e ▸ a} else Finset.univ)).bind fun _ =>
    (requestScript (pinAt S x a)).bind fun b =>
      (report (.pinReply a.val b)).bind fun _ => pure b

def scanWeakened (S : Frame.{u,0} w) :
    List S.Variable → Script w (Option (Option (Frame.{u,0} w)))
  | [] => pure none
  | x :: xs =>
    let J := allWeakened S
    let values := S.values x
    (report (.weakenedPins (S.vars.idxOf x) values.length)).bind fun _ =>
      (values.foldlM (fun acc a => (runWeakenedPin J x a).bind fun b =>
        pure (if b then insert a acc else acc)) ∅).bind fun allowed =>
        if allowed = Finset.univ then scanWeakened S xs
        else (reportCapAt S x allowed).bind fun _ => pure (some (capAt S x allowed))

def stageScript (data : FixedData w) (S : Frame.{u,0} w) : Script w (Outcome w) :=
  (report (.stage S)).bind fun _ =>
    match S.baseCase with
    | some b => pure (.answer b)
    | none =>
      match PairPropagation.Recipe.test S.tables with
      | .reject => pure (.answer false)
      | .restrict allowed =>
        let caps : ∀ x, Finset (S.D x) := fun x => Finset.univ.filter fun a =>
          (⟨x, a⟩ : PairPropagation.Value S.D) ∈ allowed
        (reportCap S caps).bind fun _ => pure (restartOutcome (S.cap caps))
      | .certify =>
        (scanComponents S (componentRoots S)).bind fun
          | some out => pure (restartOutcome out)
          | none =>
            (scanWeakened S S.vars).bind fun
              | some out => pure (restartOutcome out)
              | none =>
                match (nonlinearPin data S false).orElse (fun _ => nonlinearPin data S true) with
                | some ⟨x, caps⟩ =>
                  (reportCapAt S x caps).bind fun _ => pure (restartOutcome (capAt S x caps))
                | none => pure (.affine S)

end Tests

section OrderedReplies

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- The non-affine reference stage consumes raw replies chronologically.
Cache hits use the saved answer, even when an uncached query elsewhere
happens to encode to the same word. -/
def referenceRun (data : FixedData w) (S : Frame.{u,0} w) (reply : Nat → Bool) :
    Outcome w × Log w := (stageScript data S).runOrdinal reply 0

end OrderedReplies

/-- The callback replies in order of occurrence. Local observations, direct
decisions, and cache hits never advance this list. -/
def queryReplies {A : Type u} {m : Nat} {w : (Fin m → A) → A} : Log w → Word
  | [] => []
  | .query _ reply :: tail => reply :: queryReplies tail
  | _ :: tail => queryReplies tail

/-- An ordered stream extending the replies supplied at the raw frames in
the callback trace gives that same trace and the callback's terminal result. -/
def OrderedControlCorrespondence : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    (replies : Nat → Bool),
    (∀ i b, (queryReplies (referenceLog data S call))[i]? = some b → replies i = b) →
    referenceRun data S replies = (referenceOutcome data S call, referenceLog data S call)

/-- The two continuing branches share the driver's observations and
query continuation. The assembler interprets the final stage result. -/
inductive Transition where
  | continue (observations : List OracleDriverSpec.Observation) (saved : Word)
  | query (raw saved : Word)
  | finish (outcome : Word)

def transitionWord : Transition → Word
  | .continue os saved => OracleDriverSpec.transitionWord (.continue os saved)
  | .query raw saved => OracleDriverSpec.transitionWord (.query raw saved)
  | .finish outcome => true :: outcome

structure Program where
  start : Word → Word
  step : Word → Transition
  resume : Bool × Word → Word

/-- Each local routine runs on a finite-alphabet machine and has a checked
halting derivation for every input word, including malformed continuations. -/
structure Installed (p : Program) where
  start : OracleDriver.WordRoutine id id p.start
  step : OracleDriver.WordRoutine id transitionWord p.step
  resume : OracleDriver.WordRoutine OracleDriverSpec.replyArgument id p.resume

abbrev routineCharge (argument result : Word) (work : Nat) : Nat :=
  OracleDriverSpec.callCost argument result work

/-- Charge scans for delivering the encoded observation as well as the actual
wait before the port is reused. -/
def observationCharge (os : List OracleDriverSpec.Observation) : Nat :=
  (os.map fun o => 16 * (o.word.length + 1) + o.delay + 16).sum

section Runs

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

/-- An execution over the exact ordered transcript. A query suspension is
resumed by its next transcript bit, and its child interval is external to this
relation. All step and resume work, including internal pin replies and any
recomputed prefix, is counted using the routines' actual TM2 transition counts. -/
inductive Runs {p : Program} (r : Installed p)
    (number : A ≃ Fin (Fintype.card A)) (size : Nat) :
    Word → List (Event w) → Outcome w → Nat → Prop
  | finish {state out}
      (step : p.step state = .finish (outcomeWord number out))
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (p.step state)).length ≤ size) :
      Runs r number size state [] out
        (routineCharge state (transitionWord (p.step state)) (r.step.work state))
  | observe {state saved event tail out cost}
      (localEvent : ∀ raw reply, event ≠ .query raw reply)
      (step : p.step state = .continue (eventObservations number event) saved)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (p.step state)).length ≤ size)
      (rest : Runs r number size saved tail out cost) :
      Runs r number size state (event :: tail) out
        (routineCharge state (transitionWord (p.step state)) (r.step.work state) +
          observationCharge (eventObservations number event) + cost)
  | query {state saved raw reply tail out cost}
      (step : p.step state = .query (rawQueryWord number raw) saved)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (p.step state)).length ≤ size)
      (rawSize : (rawQueryWord number raw).length ≤ size)
      (replySize : (OracleDriverSpec.replyArgument (reply, saved)).length ≤ size)
      (rest : Runs r number size (p.resume (reply, saved)) tail out cost) :
      Runs r number size state (.query raw reply :: tail) out
        (routineCharge state (transitionWord (p.step state)) (r.step.work state) +
          16 * ((rawQueryWord number raw).length + 1) +
          routineCharge (OracleDriverSpec.replyArgument (reply, saved))
            (p.resume (reply, saved)) (r.resume.work (reply, saved)) + cost)

end Runs

/-- One installation works for every compatible ordered reply history. A
compatible history is the finite prefix of an arbitrary stream consumed by
the reference stage. The stage reads the next bit only on an emitted raw
query and honors its own local replies and cache. Entry size, transition
count, and local bit work are uniform in that stream. -/
def ConsistencyTime : Prop :=
  ∀ {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
    ∃ (p : Program) (r : Installed p) (sizes steps time : Polynomial Nat),
      ∀ (S : Frame.{u,0} w), arityBounded data.arityBound S →
        ∀ replies : Nat → Bool,
          let entry := FrameEncodingSpec.frameWord number S
          let n := entry.length
          let (out, log) := referenceRun data S replies
          entry.length ≤ sizes.eval n ∧
          (p.start entry).length ≤ sizes.eval n ∧
          log.length + 1 ≤ steps.eval n ∧
          ∃ cost, Runs r number (sizes.eval n) (p.start entry) log out cost ∧
            routineCharge entry (p.start entry) (r.start.work entry) + cost ≤ time.eval n

end TopicsUA.CSP.ConsistencyStageSpec
