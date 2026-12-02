import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FieldArithmetic
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.FrameEncoding
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Runtime.OracleDriver

/-! The observed affine pass and its word-machine interface. -/

namespace TopicsUA.CSP.Runtime.AffineStageSpec

open FiniteDecisionSpec WalksSpec
open Affine Affine.BasicSpec Affine.LiftingQueriesSpec
open Affine.LearningSpec (ExplicitTermination ExplicitCapOracle)
open OracleDriverSpec (Observation Transition transitionWord replyArgument callCost)
open OracleDriver (WordRoutine)

set_option maxHeartbeats 800000
open TimeModelSpec (Word unary)
open scoped BigOperators

universe u

variable {A : Type u} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}

inductive Event (w : (Fin m → A) → A) where
  | closure (caps : List (List A)) (answer : Bool) (tuples : Nat)
  | query (raw : Frame.{u,0} w) (answer : Bool)

abbrev Log (w : (Fin m → A) → A) := List (Event w)

/-- The same short-circuit traversal as `List.any`, `List.all`, or `List.find?`,
with the events of every visited entry, including the stopping entry. -/
def scan {X : Type*} (visit : X → Bool × Log w) (stop : Bool) :
    List X → Log w
  | [] => []
  | x :: xs =>
    let (b, events) := visit x
    events ++ if b = stop then [] else scan visit stop xs

def capVisit (S : Frame.{u,0} w) (caps : ∀ x, Finset (S.D x))
    (call : Frame.{u,0} w → Bool) : Bool × Log w :=
  if ∀ x, (caps x).Nonempty then
    let closure := Event.closure
      (S.vars.map fun x => (S.values x).filterMap fun a =>
        if a ∈ caps x then some a.val else none)
      (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (caps x))))
      (∑ x, (caps x).card ^ m)
    match S.cap caps with
    | none => (false, [closure])
    | some raw =>
      let b := call raw
      (b, [closure, .query raw b])
  else (false, [])

def liftVisit (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations))
    (call : Frame.{u,0} w → Bool) (x : F.space.Point) : Bool × Log w :=
  capVisit S (fibers F x) call

def recoveryVisit {P : PrimeSpace} {X : Type} (visit : P.Point → Bool × Log w) :
    MembershipQuerySpec.Program P X → X × Log w
  | .done answer => (answer, [])
  | .ask x next =>
    let (b, events) := visit x
    let (answer, tail) := recoveryVisit visit (next b)
    (answer, events ++ tail)

def projectionLog {P : PrimeSpace}
    (visit : ∀ s : Finset P.Coordinate, (projectionSpace P s).Point → Bool × Log w) :
    List P.Coordinate → Finset P.Coordinate → Log w
  | [], _ => []
  | c :: cs, free =>
    let s := insert c free
    let seeds := MembershipQuerySpec.seeds (projectionSpace P s)
    let visits := scan (visit s) false seeds
    if seeds.all (fun v => (visit s v).1) then visits ++ projectionLog visit cs s
    else
      let (answer, tests) := recoveryVisit (visit s)
        (MembershipQuerySpec.recoveryProgram (projectionSpace P s))
      visits ++ tests ++ if answer.isSome then projectionLog visit cs free else []

/-- This is the lexicographic order for the finite existential test in
`componentQuery`. Each root is visited at most once per scalar query. Distinct
roots in the same value component can result in the same raw query. -/
def componentVisit (C : Frame.{u,0} w)
    (caps : ∀ x, Finset (C.D x)) (call : Frame.{u,0} w → Bool) : Bool × Log w :=
  let roots := C.vars.flatMap fun x => (C.values x).map (Sigma.mk x)
  let visit := fun root => capVisit C (componentCaps C.tables caps root) call
  (roots.any (fun root => (visit root).1), scan visit true roots)

def nonlinkedLog (S : Frame.{u,0} w) (F : ParameterFamily (domainAlgebras S.operations))
    (s : Finset S.Variable) (cs : List (ExplicitTable fun x : s => S.D x.val))
    (call : Frame.{u,0} w → Bool) : Log w :=
  let C := S.retained (fun x : s => x.val) cs
  let P := LearningSpec.componentProduct F s
  let visit := fun r t =>
    componentVisit C (scalarCaps (fun x : s => F.quotients x.val) P r t) call
  let (ok, tests) := visit ∅ 0
  tests ++ if ok then projectionLog visit (MembershipQuerySpec.coordinates P.space.toPrimeSpace) ∅
    else []

def capOracle (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) : ExplicitCapOracle S.D :=
  fun ts caps => ((({S with tables := ts} : Frame.{u,0} w).cap caps).map call).getD false

def retainedOracle (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool)
    (s : Finset S.Variable) : ExplicitCapOracle (fun x : s => S.D x.val) :=
  fun ts caps => (((S.retained (fun x : s => x.val) ts).cap caps).map call).getD false

def weakeningLog (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (call : Frame.{u,0} w → Bool)
    (terminate : ExplicitTermination.{u,0}) (hDom : ∀ x, Nonempty (S.D x)) :
    List (ExplicitTable S.D) × Log w :=
  let order := occurrenceOrder (U := S.domains)
  let oracle := capOracle S call
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  (terminate S.operations order F oracle hDom).fix (fun ts recur =>
    let trial := fun j =>
      let js := LearningSpec.replaceExplicit S.operations order ts j
      let frame := { S with tables := js }
      (seeds.all (liftQuery F (oracle js)), scan (liftVisit frame F call) false seeds)
    let visits := scan trial false (List.finRange ts.length)
    match h : LearningSpec.nextExplicit S.operations order F oracle ts with
    | none => (ts, visits)
    | some next =>
      let (out, rest) := recur next h
      (out, visits ++ rest)) S.tables

def roundLog (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (call : Frame.{u,0} w → Bool)
    (terminate : ExplicitTermination.{u,0}) (hDom : ∀ x, Nonempty (S.D x)) : Log w :=
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  let initial := scan (liftVisit S F call) true seeds
  if seeds.any (liftQuery F (capOracle S call S.tables)) ||
      (Fintype.card F.space.Coordinate == 0) then initial
  else
    let (js, changes) := weakeningLog S F call terminate hDom
    let incumbent := { S with tables := js }
    let checked := scan (liftVisit incumbent F call) false seeds
    let events := initial ++ changes ++ checked
    match seeds.find? (fun x => !liftQuery F (capOracle S call js) x) with
    | none => events
    | some b =>
      let part := fun root =>
        if LearningSpec.uses js root then
          let s := LearningSpec.usedComponent js root
          let C := S.retained (fun x : s => x.val) (LearningSpec.componentRows js root)
          let G := LearningSpec.restrictFamily F (fun x : s => x.val)
          let (ok, visits) := liftVisit C G call b
          (!ok, visits)
        else (false, [])
      let components := scan part true S.vars
      let log := events ++ components
      match LearningSpec.findDeficient F (retainedOracle S call) js b with
      | none => log
      | some root =>
        let s := LearningSpec.usedComponent js root
        let cs := LearningSpec.componentRows js root
        if LearningSpec.linkedTest cs then
          let C := S.retained (fun x : s => x.val) cs
          let G := LearningSpec.restrictFamily F (fun x : s => x.val)
          log ++ (recoveryVisit (liftVisit C G call)
            (MembershipQuerySpec.recoveryProgram F.space.toPrimeSpace)).2
        else log ++ nonlinkedLog S F s cs call

def affineLog (terminate : ExplicitTermination.{u,0}) (data : FixedData w)
    (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) : Log w :=
  if h : ∀ x, (S.domains x).Nonempty then
    let hDom : ∀ x, Nonempty (S.D x) := fun x => ⟨⟨(h x).choose, (h x).choose_spec⟩⟩
    match getQuotients data S with
    | none => []
    | some Q =>
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      match eliminate P.space.toPrimeSpace (initialRows Q P S.tables) with
      | none => []
      | some C =>
        let order := occurrenceOrder (U := S.domains)
        let oracle := capOracle S call
        (measure familyDimension).wf.fix (fun F again =>
          let events := roundLog S F call terminate hDom
          let out := LearningSpec.runRound S.operations order F oracle (retainedOracle S call)
            (terminate S.operations order F oracle hDom) S.tables
          match affineRefinement F out with
          | none => events
          | some smaller =>
            if e : familyDimension smaller < familyDimension F then events ++ again smaller e
            else events) (chartFamily Q P C)
  else []

inductive WordEvent where
  | observe (o : Observation)
  | query (raw : Word) (reply : Bool)

def eventWords (number : A ≃ Fin (Fintype.card A)) : Event w → List WordEvent
  | .closure caps answer tuples =>
    [.observe ⟨[true, false, false] ++ FrameEncodingSpec.writeList
        (FrameEncodingSpec.writeList (fun a => unary (number a).val)) caps, tuples⟩,
      .observe ⟨[true, true, true, answer], 0⟩]
  | .query raw answer =>
    [.query ([false, false, false] ++ FrameEncodingSpec.frameWord number raw) answer]

/-- The affine part uses the driver's local transition and reply interfaces.
The enclosing invocation decides how to route each raw query. -/
structure Machine where
  entry : Word → Word
  step : Word → Transition
  resume : Bool × Word → Word
  entryCode : WordRoutine id id entry
  stepCode : WordRoutine id transitionWord step
  resumeCode : WordRoutine replyArgument id resume

def observationCost (o : Observation) : Nat := 8 * o.word.length + o.delay + 16

/-- Local executions charge the actual steps of all three word routines,
word movement at each call, and the scans scheduling observation and reply
checkpoints. The work of a recursively answered query is charged separately. -/
inductive Runs (M : Machine) (size : Nat) :
    Word → Bool → List WordEvent → Nat → Nat → Prop
  | return {state answer}
      (step : M.step state = .return answer)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.return answer)).length ≤ size) :
      Runs M size state answer [] 1
        (callCost state (transitionWord (.return answer)) (M.stepCode.work state) + 8)
  | continue {state os saved answer rest count work}
      (step : M.step state = .continue os saved)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.continue os saved)).length ≤ size)
      (next : Runs M size saved answer rest count work) :
      Runs M size state answer (os.map WordEvent.observe ++ rest) (count + 1)
        (callCost state (transitionWord (.continue os saved)) (M.stepCode.work state) +
          (os.map observationCost).sum + 8 + work)
  | query {state raw saved reply answer rest count work}
      (step : M.step state = .query raw saved)
      (inputSize : state.length ≤ size)
      (outputSize : (transitionWord (.query raw saved)).length ≤ size)
      (rawSize : raw.length ≤ size)
      (replySize : (replyArgument (reply, saved)).length ≤ size)
      (next : Runs M size (M.resume (reply, saved)) answer rest count work) :
      Runs M size state answer (.query raw reply :: rest) (count + 1)
        (callCost state (transitionWord (.query raw saved)) (M.stepCode.work state) +
          8 * raw.length + 24 +
          callCost (replyArgument (reply, saved)) (M.resume (reply, saved))
            (M.resumeCode.work (reply, saved)) + work)

section FieldAudit

open FieldArithmeticSpec (Dense Dimensions Vector Request encodeChart encodeDense encodeEquation
  encodeList encodeVector)
open UniversalAlgebra

/-- The block of a parameter product with the given prime, or the zero-dimensional
block when that prime is absent. Retained products can omit ambient primes. -/
def blockDimension (P : PrimeSpace) (p : Nat) : Nat :=
  if h : p ∈ P.primes then P.dimension ⟨p, h⟩ else 0

def alignPoint (P Q : PrimeSpace) (x : P.Point) :
    Vector Q (fun p => blockDimension P p.val) :=
  fun p => if h : p.val ∈ P.primes then
    fun j => x ⟨p.val, h⟩ (Fin.cast (dite_eq_left h) j)
  else fun j => Fin.elim0 (Fin.cast (dite_eq_right h) j)

/-- Tabulate an affine map by its value at zero and the difference at each unit.
The codomain only lists the prime blocks needed by the recipient. -/
def tabulate (P Q : PrimeSpace) (b : Dimensions Q)
    (f : P.Point → Vector Q b) :
    Dense Q (fun p => blockDimension P p.val) b :=
  fun p => ⟨f 0 p, fun i =>
    if h : p.val ∈ P.primes then
      fun j => f (unit P ⟨⟨p.val, h⟩, Fin.cast (dite_eq_left h) j⟩) p i - f 0 p i
    else fun j => Fin.elim0 (Fin.cast (dite_eq_right h) j)⟩

def familyMatrix {V : Type} [Fintype V] [LinearOrder V] {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (P : ProductPresentation fun x => (F.quotients x).space) :
    Dense P.space.toPrimeSpace
      (fun p => blockDimension F.space.toPrimeSpace p.val) P.space.dimension :=
  tabulate F.space.toPrimeSpace P.space.toPrimeSpace P.space.dimension
    (fun x => P.coordinateIso (F.parametrization x))

/-- Internal field calls are kept in order with the external events. Their
expected result is the reference value at that point of the calculation. -/
inductive AuditEvent (w : (Fin m → A) → A) where
  | field (request : Request) (expected : Word)
  | external (event : Event w)

private abbrev AuditLog (w : (Fin m → A) → A) := List (AuditEvent w)

private def checkedField (r : Request) : AuditEvent w := .field r r.result

private def auditScan {X : Type*} (visit : X → Bool × AuditLog w) (stop : Bool) :
    List X → AuditLog w
  | [] => []
  | x :: xs =>
    let (b, events) := visit x
    events ++ if b = stop then [] else auditScan visit stop xs

private def auditRecovery {P : PrimeSpace} {X : Type}
    (visit : P.Point → Bool × AuditLog w) :
    MembershipQuerySpec.Program P X → X × AuditLog w
  | .done result => (result, [])
  | .ask x next =>
    let (b, events) := visit x
    let (result, later) := auditRecovery visit (next b)
    (result, events ++ later)

private def capAudit (S : Frame.{u,0} w) (caps : ∀ x, Finset (S.D x))
    (call : Frame.{u,0} w → Bool) : Bool × AuditLog w :=
  let (b, events) := capVisit S caps call
  (b, events.map .external)

private def maskAudit (S : Frame.{u,0} w)
    (Q : ∀ x, LinearQuotient (domainAlgebras S.operations x))
    (P : ProductPresentation fun x => (Q x).space)
    (s : Finset P.space.Coordinate) (x : (projectionSpace P.space.toPrimeSpace s).Point)
    (caps : ∀ v, Finset (S.D v)) : AuditEvent w :=
  let n := Fintype.card S.Variable
  let order : Fin n ≃ S.Variable := (Fintype.orderIsoFinOfCardEq S.Variable rfl).toEquiv
  let owner := fun c : P.space.Coordinate => order.symm (P.coordinates c).1
  let values := fun i : Fin n => (S.values (order i)).map fun a =>
    P.coordinateIso (Function.update (0 : ∀ v, (Q v).space.Point) (order i)
      (quotientMap (Q (order i)) a))
  .field (.masks P.space.toPrimeSpace n owner values s x)
    (true :: (List.finRange n).flatMap (fun i =>
      encodeList (fun a => [decide (a ∈ caps (order i))]) (S.values (order i))))

private def liftAudit (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations))
    (call : Frame.{u,0} w → Bool) (b : F.space.Point) : Bool × AuditLog w :=
  let P := groupQuotients (fun v => (F.quotients v).space) F.space.validArity.1
  let M := familyMatrix F P
  let y := P.coordinateIso (F.parametrization b)
  let caps := fibers F b
  let (ok, events) := capAudit S caps call
  let evaluation := .field (.eval P.space.toPrimeSpace _ M
    (alignPoint F.space.toPrimeSpace P.space.toPrimeSpace b)) (true :: encodeVector y)
  let selectAll := .field (.select P.space.toPrimeSpace Finset.univ y)
    (true :: encodeVector (project Finset.univ y))
  (ok, evaluation :: selectAll ::
    maskAudit S F.quotients P Finset.univ (project Finset.univ y) caps :: events)

private def seedAudit (P : PrimeSpace) : AuditEvent w := checkedField (.seeds P)

private def projectionAudit {P : PrimeSpace}
    (visit : ∀ s : Finset P.Coordinate, (projectionSpace P s).Point → Bool × AuditLog w) :
    List P.Coordinate → Finset P.Coordinate → AuditLog w
  | [], _ => []
  | c :: cs, free =>
    let s := insert c free
    let Q := projectionSpace P s
    let seeds := MembershipQuerySpec.seeds Q
    let visits := auditScan (visit s) false seeds
    seedAudit Q :: (visits ++ if seeds.all (fun x => (visit s x).1) then
      projectionAudit visit cs s
    else
      let (answer, tests) := auditRecovery (visit s) (MembershipQuerySpec.recoveryProgram Q)
      seedAudit Q :: (tests ++ if answer.isSome then projectionAudit visit cs free else []))

private def nonlinkedAudit (S : Frame.{u,0} w) (F : ParameterFamily (domainAlgebras S.operations))
    (s : Finset S.Variable) (cs : List (ExplicitTable fun x : s => S.D x.val))
    (call : Frame.{u,0} w → Bool) : AuditLog w :=
  let C := S.retained (fun x : s => x.val) cs
  let Q := fun x : s => F.quotients x.val
  let P := LearningSpec.componentProduct F s
  let visit := fun r t =>
    let caps := scalarCaps Q P r t
    let roots := C.vars.flatMap fun x => (C.values x).map (Sigma.mk x)
    let visitRoot := fun root => capAudit C (componentCaps C.tables caps root) call
    (roots.any (fun root => (visitRoot root).1),
      maskAudit C Q P r t caps :: auditScan visitRoot true roots)
  let (ok, tests) := visit ∅ 0
  tests ++ if ok then projectionAudit visit (MembershipQuerySpec.coordinates P.space.toPrimeSpace) ∅
    else []

private def weakeningAudit (S : Frame.{u,0} w) (F : ParameterFamily (domainAlgebras S.operations))
    (call : Frame.{u,0} w → Bool) (terminate : ExplicitTermination.{u,0})
    (hDom : ∀ x, Nonempty (S.D x)) : List (ExplicitTable S.D) × AuditLog w :=
  let order := occurrenceOrder (U := S.domains)
  let oracle := capOracle S call
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  (terminate S.operations order F oracle hDom).fix (fun ts recur =>
    let trial := fun j =>
      let js := LearningSpec.replaceExplicit S.operations order ts j
      (seeds.all (liftQuery F (oracle js)), auditScan (liftAudit { S with tables := js } F call)
        false seeds)
    let visits := auditScan trial false (List.finRange ts.length)
    match h : LearningSpec.nextExplicit S.operations order F oracle ts with
    | none => (ts, visits)
    | some next =>
      let (out, rest) := recur next h
      (out, visits ++ rest)) S.tables

private def roundAudit (S : Frame.{u,0} w) (F : ParameterFamily (domainAlgebras S.operations))
    (call : Frame.{u,0} w → Bool) (terminate : ExplicitTermination.{u,0})
    (hDom : ∀ x, Nonempty (S.D x)) : AuditLog w :=
  let seeds := MembershipQuerySpec.seeds F.space.toPrimeSpace
  let initial := seedAudit F.space.toPrimeSpace :: auditScan (liftAudit S F call) true seeds
  if seeds.any (liftQuery F (capOracle S call S.tables)) ||
      (Fintype.card F.space.Coordinate == 0) then initial
  else
    let (js, changes) := weakeningAudit S F call terminate hDom
    let checked := auditScan (liftAudit { S with tables := js } F call) false seeds
    let events := initial ++ changes ++ checked
    match seeds.find? (fun x => !liftQuery F (capOracle S call js) x) with
    | none => events
    | some b =>
      let part := fun root =>
        if LearningSpec.uses js root then
          let s := LearningSpec.usedComponent js root
          let C := S.retained (fun x : s => x.val) (LearningSpec.componentRows js root)
          let G := LearningSpec.restrictFamily F (fun x : s => x.val)
          let (ok, visits) := liftAudit C G call b
          (!ok, visits)
        else (false, [])
      let events := events ++ auditScan part true S.vars
      match LearningSpec.findDeficient F (retainedOracle S call) js b with
      | none => events
      | some root =>
        let s := LearningSpec.usedComponent js root
        let cs := LearningSpec.componentRows js root
        if LearningSpec.linkedTest cs then
          let C := S.retained (fun x : s => x.val) cs
          let G := LearningSpec.restrictFamily F (fun x : s => x.val)
          events ++ [seedAudit F.space.toPrimeSpace] ++
            (auditRecovery (liftAudit C G call)
              (MembershipQuerySpec.recoveryProgram F.space.toPrimeSpace)).2
        else events ++ nonlinkedAudit S F s cs call

private def eliminationAudit (P : PrimeSpace) (rows : List (Equation P)) : AuditEvent w :=
  .field (.eliminate P rows)
    (true :: match eliminate P rows with
      | none => [false]
      | some C => true :: encodeChart C)

private def compositionAudit {V : Type} [Fintype V] [LinearOrder V] {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (C : Chart F.space.toPrimeSpace) : AuditEvent w :=
  let P := groupQuotients (fun v => (F.quotients v).space) F.space.validArity.1
  let Q := P.space.toPrimeSpace
  let R := (selectLinear F.space C.free).toPrimeSpace
  let M := familyMatrix F P
  let N := tabulate R Q (fun p => blockDimension F.space.toPrimeSpace p.val)
    (fun x => alignPoint F.space.toPrimeSpace Q (C.point x))
  let output := tabulate R Q Q.dimension
    (fun x => P.coordinateIso (F.parametrization (chartHom F.space C x)))
  .field (.compose Q _ _ M N) (true :: encodeDense output)

private def refineAudit {V : Type} [Fintype V] [LinearOrder V] {D : V → Type u}
    {B : ∀ x, Algebra (OperationIdentitiesSpec.signature m) (D x)}
    (F : ParameterFamily B) (out : LearningSpec.RoundResult F) : AuditLog w :=
  let finish := fun rows =>
    eliminationAudit F.space.toPrimeSpace rows ::
      ((eliminate F.space.toPrimeSpace rows).map (compositionAudit F)).toList
  match out with
  | .linked e => finish [learnedRow e]
  | .nonlinked s rows =>
    let G := LearningSpec.restrictFamily F (fun x : s => x.val)
    let P := LearningSpec.componentProduct F s
    let hom := P.coordinateIso.toHom.comp G.parametrization
    let M := familyMatrix G P
    let pull := fun e => pullRow hom (embedLearnedEquation e)
    let calls := rows.map fun e => AuditEvent.field
      (.pull P.space.toPrimeSpace _ M (embedLearnedEquation e)) (true :: encodeEquation (pull e))
    calls ++ finish (rows.map pull)
  | _ => []

/-- Reference checkpoints for the initial equations, each concrete fiber or
scalar test, pullback, elimination, and retabulation. A failed lookup has no field
events. Failed elimination has its request and an inconsistent result. -/
noncomputable def affineAudit (terminate : ExplicitTermination.{u,0}) (data : FixedData w)
    (S : Frame.{u,0} w) (call : Frame.{u,0} w → Bool) : List (AuditEvent w) :=
  if h : ∀ x, (S.domains x).Nonempty then
    let hDom : ∀ x, Nonempty (S.D x) := fun x => ⟨⟨(h x).choose, (h x).choose_spec⟩⟩
    match getQuotients data S with
    | none => []
    | some Q =>
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      let rows := initialRows Q P S.tables
      let localRows : List (FieldArithmeticSpec.ScopeRows P.space.toPrimeSpace) :=
        S.tables.map fun (T : ExplicitTable S.D) =>
          @FieldArithmeticSpec.ScopeRows.mk P.space.toPrimeSpace (scopeCoordinates P T.scope)
            ((scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P T).toList.mergeSort
              (fun x y => !(List.lex (encodeVector y) (encodeVector x))))
      let setup := [.field (.scopeRows P.space.toPrimeSpace localRows)
        (true :: encodeList encodeEquation rows), eliminationAudit P.space.toPrimeSpace rows]
      setup ++ match eliminate P.space.toPrimeSpace rows with
      | none => []
      | some C =>
        let order := occurrenceOrder (U := S.domains)
        let oracle := capOracle S call
        (measure familyDimension).wf.fix (fun F again =>
          let out := LearningSpec.runRound S.operations order F oracle (retainedOracle S call)
            (terminate S.operations order F oracle hDom) S.tables
          let events := roundAudit S F call terminate hDom ++ refineAudit F out
          match affineRefinement F out with
          | none => events
          | some smaller =>
            if e : familyDimension smaller < familyDimension F then events ++ again smaller e
            else events) (chartFamily Q P C)
  else []

inductive Checkpoint where
  | field (request : Request) (expected : Word)
  | external (event : WordEvent)

def auditWords (number : A ≃ Fin (Fintype.card A)) : AuditEvent w → List Checkpoint
  | .field request expected => [.field request expected]
  | .external event => (eventWords number event).map .external

/-- The local controller can hand an encoded request to the field subroutine
without sending it to the recursive decision oracle. -/
inductive Control where
  | field (request saved : Word)
  | external (transition : Transition)

def controlWord : Control → Word
  | .field request saved => true :: (OracleDriverSpec.field request ++ saved)
  | .external t => false :: transitionWord t

/-- The field dispatcher is total on bit words and is installed in the local
transition. Its output is consumed by the controller's word continuation. -/
structure FieldMachine (M : Machine) (m bound : Nat) where
  control : Word → Control
  dispatch : Word → Word
  receive : Word × Word → Word
  controlCode : WordRoutine id controlWord control
  dispatchCode : WordRoutine id id dispatch
  receiveCode : WordRoutine TimeModelSpec.separatePair id receive
  dispatchValid : ∀ r : Request, r.valid m bound → dispatch r.encode = r.result
  dispatchInvalid : ∀ bits, (¬ ∃ r : Request, r.valid m bound ∧ r.encode = bits) →
    dispatch bits = []
  installed : ∀ state, M.step state =
    match control state with
    | .external t => t
    | .field req saved => .continue [] (receive (dispatch req, saved))

/-- These checkpoints charge the installed controller, the field call, and
the consumption of its actual output. Field calls have no external observation. -/
inductive AuditedRuns {M : Machine} {m bound : Nat} (F : FieldMachine M m bound)
    (size : Nat) : Word → Bool → List Checkpoint → Nat → Nat → Prop
  | return {state answer}
      (step : F.control state = .external (.return answer))
      (inputSize : state.length ≤ size)
      (outputSize : (controlWord (.external (.return answer))).length ≤ size) :
      AuditedRuns F size state answer [] 1
        (callCost state (controlWord (.external (.return answer))) (F.controlCode.work state) + 8)
  | continue {state os saved answer rest count work}
      (step : F.control state = .external (.continue os saved))
      (inputSize : state.length ≤ size)
      (outputSize : (controlWord (.external (.continue os saved))).length ≤ size)
      (next : AuditedRuns F size saved answer rest count work) :
      AuditedRuns F size state answer (os.map (Checkpoint.external ∘ WordEvent.observe) ++ rest)
        (count + 1)
        (callCost state (controlWord (.external (.continue os saved))) (F.controlCode.work state) +
          (os.map observationCost).sum + 8 + work)
  | query {state raw saved reply answer rest count work}
      (step : F.control state = .external (.query raw saved))
      (inputSize : state.length ≤ size)
      (outputSize : (controlWord (.external (.query raw saved))).length ≤ size)
      (rawSize : raw.length ≤ size)
      (replySize : (replyArgument (reply, saved)).length ≤ size)
      (next : AuditedRuns F size (M.resume (reply, saved)) answer rest count work) :
      AuditedRuns F size state answer (.external (.query raw reply) :: rest) (count + 1)
        (callCost state (controlWord (.external (.query raw saved))) (F.controlCode.work state) +
          8 * raw.length + 24 + callCost (replyArgument (reply, saved)) (M.resume (reply, saved))
            (M.resumeCode.work (reply, saved)) + work)
  | field {state saved answer rest count work} (r : Request) (result : Word)
      (step : F.control state = .field r.encode saved)
      (valid : r.valid m bound)
      (agrees : F.dispatch r.encode = result)
      (inputSize : state.length ≤ size)
      (outputSize : (controlWord (.field r.encode saved)).length ≤ size)
      (requestSize : r.encode.length ≤ size)
      (resultSize : (TimeModelSpec.separatePair (result, saved)).length ≤ size)
      (next : AuditedRuns F size (F.receive (result, saved)) answer rest count work) :
      AuditedRuns F size state answer (.field r result :: rest) (count + 1)
        (callCost state (controlWord (.field r.encode saved)) (F.controlCode.work state) +
          callCost r.encode result (F.dispatchCode.work r.encode) +
          callCost (TimeModelSpec.separatePair (result, saved)) (F.receive (result, saved))
            (F.receiveCode.work (result, saved)) + work)


namespace Interaction

open MembershipQuerySpec (Program recoveryProgram seeds coordinates)
open LearningSpec (RoundResult replaceExplicit uses usedComponent componentRows linkedTest)

universe v v'

/-- A raw reply is supplied at one occurrence, even if an earlier request
used the same frame. Internal field results and closure observations consume
no recursive replies. -/
inductive Visit (w : (Fin m → A) → A) (X : Type v) where
  | done (answer : X)
  | emit (event : AuditEvent w) (next : Visit w X)
  | query (raw : Frame.{u,0} w) (next : Bool → Visit w X)

section Visit
variable {X : Type v} {Y : Type v'}

def Visit.bind (next : X → Visit w Y) : Visit w X → Visit w Y
  | .done answer => next answer
  | .emit event tail => .emit event (bind next tail)
  | .query raw tail => .query raw (fun b => bind next (tail b))

def Visit.run (call : Frame.{u,0} w → Bool) : Visit w X → X × List (AuditEvent w)
  | .done answer => (answer, [])
  | .emit event tail =>
    let (answer, events) := run call tail
    (answer, event :: events)
  | .query raw tail =>
    let b := call raw
    let (answer, events) := run call (tail b)
    (answer, .external (.query raw b) :: events)

omit [Fintype A] [LinearOrder A] in

def Visit.map (f : X → Y) (first : Visit w X) : Visit w Y :=
  first.bind (fun x => .done (f x))

def emitAll (events : List (AuditEvent w)) (p : Visit w X) : Visit w X :=
  events.foldr Visit.emit p

omit [Fintype A] [LinearOrder A] in

/-- Consume replies in order. The frame argument also permits a fixed frame
oracle as a policy. The final cursor counts only actual recursive calls. -/
def Visit.runFrom (replies : Nat → Frame.{u,0} w → Bool) :
    Visit w X → Nat → (X × List (AuditEvent w)) × Nat
  | .done answer, i => ((answer, []), i)
  | .emit event tail, i =>
    let ((answer, events), j) := runFrom replies tail i
    ((answer, event :: events), j)
  | .query raw tail, i =>
    let b := replies i raw
    let ((answer, events), j) := runFrom replies (tail b) (i + 1)
    ((answer, .external (.query raw b) :: events), j)

def Visit.runReplies (replies : Nat → Frame.{u,0} w → Bool)
    (p : Visit w X) (i : Nat) : X × List (AuditEvent w) :=
  (p.runFrom replies i).1

end Visit

def cap (S : Frame.{u,0} w) (caps : ∀ x, Finset (S.D x)) : Visit w Bool :=
  if ∀ x, (caps x).Nonempty then
    let closure := AuditEvent.external (Event.closure
      (S.vars.map fun x => (S.values x).filterMap fun a =>
        if a ∈ caps x then some a.val else none)
      (decide (∀ x, Frame.operationClosed (w := w) (Frame.eraseSubtype (caps x))))
      (∑ x, (caps x).card ^ m))
    .emit closure (match S.cap caps with
      | none => .done false
      | some raw => .query raw .done)
  else .done false

def lift (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) (b : F.space.Point) : Visit w Bool :=
  let P := groupQuotients (fun v => (F.quotients v).space) F.space.validArity.1
  let M := familyMatrix F P
  let y := P.coordinateIso (F.parametrization b)
  let caps := fibers F b
  let evaluation := AuditEvent.field (.eval P.space.toPrimeSpace _ M
    (alignPoint F.space.toPrimeSpace P.space.toPrimeSpace b)) (true :: encodeVector y)
  let selectAll := AuditEvent.field (.select P.space.toPrimeSpace Finset.univ y)
    (true :: encodeVector (project Finset.univ y))
  emitAll [evaluation, selectAll,
    maskAudit S F.quotients P Finset.univ (project Finset.univ y) caps] (cap S caps)

def find (visit : X → Visit w Bool) (stop : Bool) : List X → Visit w (Option X)
  | [] => .done none
  | x :: xs => (visit x).bind fun b =>
    if b = stop then .done (some x) else find visit stop xs

def recover {P : PrimeSpace} {X : Type} (visit : P.Point → Visit w Bool) :
    Program P X → Visit w X
  | .done result => .done result
  | .ask x next => (visit x).bind fun b => recover visit (next b)

def component (C : Frame.{u,0} w) (caps : ∀ x, Finset (C.D x)) : Visit w Bool :=
  let roots := C.vars.flatMap fun x => (C.values x).map (Sigma.mk x)
  let visitRoot := fun root => cap C (componentCaps C.tables caps root)
  (find visitRoot true roots).map Option.isSome

def projectFrom {P : PrimeSpace}
    (visit : ∀ s : Finset P.Coordinate, (projectionSpace P s).Point → Visit w Bool) :
    List P.Coordinate → Finset P.Coordinate → List (ProjectedEquation P) →
      Visit w (Option (List (ProjectedEquation P)))
  | [], _, rows => .done (some rows)
  | c :: cs, free, rows =>
    let s := insert c free
    let Q := projectionSpace P s
    .emit (seedAudit Q) <| (find (visit s) false (seeds Q)).bind fun
      | none => projectFrom visit cs s rows
      | some _ => .emit (seedAudit Q) <| (recover (visit s) (recoveryProgram Q)).bind fun
        | none => .done none
        | some e => projectFrom visit cs free (⟨s, e⟩ :: rows)

/-- Each projected ask first visits the owner-mask checkpoint, then scans
actual value roots. The first ask uses the empty scalar selection. -/
def nonlinked (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations))
    (s : Finset S.Variable) (cs : List (ExplicitTable fun x : s => S.D x.val)) :
    Visit w (Option (List (ProjectedEquation (LearningSpec.componentProduct F s).space.toPrimeSpace))) :=
  let T := S.retained (fun x : s => x.val) cs
  let Q := fun x : s => F.quotients x.val
  let P := LearningSpec.componentProduct F s
  let visit := fun selected x =>
    let caps := scalarCaps Q P selected x
    Visit.emit (maskAudit T Q P selected x caps) (component T caps)
  (visit ∅ 0).bind fun ok =>
    if ok then projectFrom visit (coordinates P.space.toPrimeSpace) ∅ [] else .done none

def weakeningTrial (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations))
    (ts : List (ExplicitTable S.D)) (j : Fin ts.length) : Visit w Bool :=
  let next := replaceExplicit S.operations (occurrenceOrder (U := S.domains)) ts j
  let T := { S with tables := next }
  (find (lift T F) false (seeds F.space.toPrimeSpace)).map (fun miss => miss.isNone)

/-- The fuel limits successful replacements. Even at fuel zero the current
list is tested and can be returned if there is no deficient replacement.
For admissible inputs the initial weighted table count is sufficient. -/
def weaken (S : Frame.{u,0} w)
    (F : ParameterFamily (domainAlgebras S.operations)) :
    Nat → List (ExplicitTable S.D) → Visit w (Option (List (ExplicitTable S.D)))
  | fuel, ts =>
    (find (weakeningTrial S F ts) false (List.finRange ts.length)).bind fun
      | none => .done (some ts)
      | some j =>
        match fuel with
        | 0 => .done none
        | n + 1 => weaken S F n
            (replaceExplicit S.operations (occurrenceOrder (U := S.domains)) ts j)

def deficientRoot (S : Frame.{u,0} w) (F : ParameterFamily (domainAlgebras S.operations))
    (ts : List (ExplicitTable S.D)) (b : F.space.Point) (root : S.Variable) : Visit w Bool :=
  if uses ts root then
    let s := usedComponent ts root
    let T := S.retained (fun x : s => x.val) (componentRows ts root)
    let G := LearningSpec.restrictFamily F (fun x : s => x.val)
    (lift T G b).map not
  else .done false

def round (S : Frame.{u,0} w) (F : ParameterFamily (domainAlgebras S.operations))
    (k : Nat) : Visit w (RoundResult F) :=
  let points := seeds F.space.toPrimeSpace
  .emit (seedAudit F.space.toPrimeSpace) <| (find (lift S F) true points).bind fun
    | some _ => .done .accept
    | none =>
      if Fintype.card F.space.Coordinate = 0 then .done .reject
      else (weaken S F (weight (Fintype.card A) k S.tables) S.tables).bind fun
        | none => .done .reject
        | some ts =>
          let T := { S with tables := ts }
          (find (lift T F) false points).bind fun
            | none => .done .noComponent
            | some b => (find (deficientRoot S F ts b) true S.vars).bind fun
              | none => .done .noComponent
              | some root =>
                let s := usedComponent ts root
                let cs := componentRows ts root
                if linkedTest cs then
                  let T := S.retained (fun x : s => x.val) cs
                  let G := LearningSpec.restrictFamily F (fun x : s => x.val)
                  .emit (seedAudit F.space.toPrimeSpace) <|
                    (recover (lift T G) (recoveryProgram F.space.toPrimeSpace)).map fun
                      | none => .reject
                      | some e => .linked e
                else (nonlinked S F s cs).map (LearningSpec.nonlinkedResult F s)

noncomputable def runRounds (S : Frame.{u,0} w) (k : Nat)
    (F : ParameterFamily (domainAlgebras S.operations)) : Visit w Bool :=
  (measure familyDimension).wf.fix (fun current again =>
    (round S current k).bind fun out =>
      emitAll (refineAudit current out) <|
        match out with
        | .accept => .done true
        | .reject | .noComponent => .done false
        | .linked _ | .nonlinked _ _ =>
          match affineRefinement current out with
          | none => .done false
          | some smaller =>
            if h : familyDimension smaller < familyDimension current then again smaller h
            else .done false) F

/-- The reference pass with one Boolean continuation per raw query.
It never evaluates the same query occurrence a second time to choose a branch. -/
noncomputable def stage (data : FixedData w) (S : Frame.{u,0} w) : Visit w Bool :=
  if ∀ x, (S.domains x).Nonempty then
    match getQuotients data S with
    | none => .done false
    | some Q =>
      let P := groupQuotients (fun x => (Q x).space) data.validArity
      let rows := initialRows Q P S.tables
      let localRows : List (FieldArithmeticSpec.ScopeRows P.space.toPrimeSpace) :=
        S.tables.map fun (T : ExplicitTable S.D) =>
          @FieldArithmeticSpec.ScopeRows.mk P.space.toPrimeSpace (scopeCoordinates P T.scope)
            ((scopeQuotientRows (D := S.D) (A := domainAlgebras S.operations) Q P T).toList.mergeSort
              (fun x y => !(List.lex (encodeVector y) (encodeVector x))))
      .emit (.field (.scopeRows P.space.toPrimeSpace localRows)
        (true :: encodeList encodeEquation rows)) <|
        .emit (eliminationAudit P.space.toPrimeSpace rows) <|
          match eliminate P.space.toPrimeSpace rows with
          | none => .done false
          | some C => runRounds S data.arityBound (chartFamily Q P C)
  else .done false

end Interaction

end FieldAudit

/-- The affinely processed frame is already normalized, and pair propagation
has certified subdirectness. No truth hypothesis on the raw oracle is used.
The input bounds allow any original variable and table counts above those
of the current frame. -/
def FixedAffineStageTime.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
    ∃ (M : Machine)
      (F : FieldMachine M m (data.arityBound * Fintype.card A)) (sizes calls time : Polynomial Nat),
      ∀ (terminate : ExplicitTermination.{a,0}) (S : Frame.{a,0} w)
        (call : Frame.{a,0} w → Bool) (n t : Nat),
        arityBounded data.arityBound S → S.tables.Nodup → subdirectTables S →
        Fintype.card S.Variable ≤ n → S.tables.length ≤ t →
        let input := FrameEncodingSpec.frameWord number S
        let size := sizes.eval (n + t)
        let saved := M.entry input
        input.length ≤ size ∧ saved.length ≤ size ∧
        ∃ count work,
          Runs M size saved (affineStage terminate data S call)
            ((affineLog terminate data S call).flatMap (eventWords number)) count work ∧
          count ≤ calls.eval (n + t) ∧
          callCost input saved (M.entryCode.work input) + work ≤ time.eval (n + t) ∧
          ∃ checkedCount checkedWork,
            AuditedRuns F size saved (affineStage terminate data S call)
              ((affineAudit terminate data S call).flatMap (auditWords number))
              checkedCount checkedWork ∧
            checkedCount ≤ calls.eval (n + t) ∧
            callCost input saved (M.entryCode.work input) + checkedWork ≤ time.eval (n + t)

/-- One machine, with common size and running-time polynomials for all
reply schedules, including arbitrary Boolean tapes and fixed frame oracles. -/
def AffineStageTime.{a} : Prop :=
  ∀ {A : Type a} [Fintype A] [LinearOrder A] {m : Nat} {w : (Fin m → A) → A}
    (data : FixedData w) (number : A ≃ Fin (Fintype.card A)),
    ∃ (M : Machine)
      (F : FieldMachine M m (data.arityBound * Fintype.card A)) (sizes calls time : Polynomial Nat),
      ∀ (S : Frame.{a,0} w) (n t : Nat),
        arityBounded data.arityBound S → S.tables.Nodup → subdirectTables S →
        Fintype.card S.Variable ≤ n → S.tables.length ≤ t →
        let input := FrameEncodingSpec.frameWord number S
        let size := sizes.eval (n + t)
        let saved := M.entry input
        let reference := Interaction.stage data S
        input.length ≤ size ∧ saved.length ≤ size ∧
        (∀ (replies : Nat → Frame.{a,0} w → Bool),
          let (answer, log) := reference.runReplies replies 0
          ∃ count work,
            Runs M size saved answer (log.flatMap fun event => match event with
              | .field _ _ => []
              | .external e => eventWords number e) count work ∧
            count ≤ calls.eval (n + t) ∧
            callCost input saved (M.entryCode.work input) + work ≤ time.eval (n + t) ∧
            ∃ checkedCount checkedWork,
              AuditedRuns F size saved answer (log.flatMap (auditWords number))
                checkedCount checkedWork ∧
              checkedCount ≤ calls.eval (n + t) ∧
              callCost input saved (M.entryCode.work input) + checkedWork ≤ time.eval (n + t)) ∧
        (∀ (terminate : ExplicitTermination.{a,0}) (call : Frame.{a,0} w → Bool),
          reference.runReplies (fun _ => call) 0 =
            (affineStage terminate data S call, affineAudit terminate data S call) ∧
          ((affineAudit terminate data S call).flatMap fun event => match event with
            | .field _ _ => []
            | .external e => eventWords number e) =
          (affineLog terminate data S call).flatMap (eventWords number))

end TopicsUA.CSP.Runtime.AffineStageSpec
