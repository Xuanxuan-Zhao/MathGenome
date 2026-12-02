import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

namespace TopicsUA.CSP.FrameWordScansSpec

open TimeModelSpec (Word unary readUnary readList pairWords unpairWords separatePair polyTime)
open Turing TM2.Stmt
open Function (update)

/-- A finite-label program over Boolean stacks. At a transfer label the
machine spends one transition per source bit and one on the empty-stack test. -/
inductive Instruction (K Label : Type) where
  | push (stack : K) (bit : Bool) (next : Label)
  | pop (stack : K) (next : Option Bool → Label)
  | transfer (source destination : K) (distinct : source ≠ destination) (next : Label)
  | duplicate (source destination buffer : K)
      (sourceNeDest : source ≠ destination) (sourceNeBuffer : source ≠ buffer)
      (destNeBuffer : destination ≠ buffer) (next : Label)
  | discard (stack : K) (next : Label)
  | tagTransfer (source destination : K) (distinct : source ≠ destination) (next : Label)
  | go (next : Label)
  | stop

variable {K Label : Type} [DecidableEq K] [Fintype K] [Fintype Label]

abbrev Config (K Label : Type) := TM2.Cfg (fun _ : K => Bool) Label (Option Bool)

def compile (code : Label → Instruction K Label) (here : Label) :
    TM2.Stmt (fun _ : K => Bool) Label (Option Bool) :=
  match code here with
  | .push k bit next => push k (fun _ => bit) (goto fun _ => next)
  | .pop k next => pop k (fun _ bit => bit) (goto next)
  | .transfer src dst _ next =>
    pop src (fun _ bit => bit)
      (branch Option.isSome
        (push dst (fun bit => bit.getD false) (goto fun _ => here))
        (goto fun _ => next))
  | .duplicate src dst buf _ _ _ next =>
    pop src (fun _ bit => bit)
      (branch Option.isSome
        (push dst (fun bit => bit.getD false) (push buf (fun bit => bit.getD false) (goto fun _ => here)))
        (goto fun _ => next))
  | .discard k next =>
    pop k (fun _ bit => bit) (branch Option.isSome (goto fun _ => here) (goto fun _ => next))
  | .tagTransfer src dst _ next =>
    pop src (fun _ bit => bit)
      (branch Option.isSome
        (push dst (fun bit => bit.getD false) (push dst (fun _ => true) (goto fun _ => here)))
        (goto fun _ => next))
  | .go next => goto fun _ => next
  | .stop => load (fun _ => none) halt

def machine (code : Label → Instruction K Label) (input output : K) (entry : Label) : FinTM2 where
  K := K
  k₀ := input
  k₁ := output
  Γ := fun _ => Bool
  Λ := Label
  main := entry
  σ := Option Bool
  initialState := none
  m := compile code

def Runs (code : Label → Instruction K Label) (start finish : Config K Label) (steps : ℕ) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (TM2.step (compile code)) start (some finish) steps)

/-- Exact elapsed time allows observations to be transferred to the
finite-alphabet machine at the macro boundaries. -/
def ExactRuns (code : Label → Instruction K Label) (a b : Config K Label) (n : ℕ) : Prop :=
  (flip Option.bind (TM2.step (compile code)))^[n] (some a) = some b

/-- Dispatch for the self-delimiting unary tokens used by both the external
encoding and the temporary frame records. -/
def unaryNext (increment done malformed : Label) : Option Bool → Label
  | some true => increment
  | some false => done
  | none => malformed

/-- A scanner realizes a reader's success and residual input. Its temporary
stacks start empty and are restored after a successful scan. A failure
reaches its own continuation within the bound for the full supplied word. -/
def Scans (code : Label → Instruction K Label) (source : K) (scratch : Finset K)
    (entry done malformed : Label) {X : Type} (reader : Word → Option (X × Word))
    (rate : Nat) : Prop :=
  ∀ (stk : K → Word) (reg : Option Bool) (input : Word), (∀ k ∈ scratch, stk k = []) →
    match reader input with
    | some (_, rest) => rest.length < input.length ∧
        ∃ result : Option Bool, Runs code ⟨some entry, reg, update stk source input⟩
          ⟨some done, result, update stk source rest⟩ (rate * (input.length - rest.length))
    | none => ∃ result : Config K Label, result.l = some malformed ∧
        (∀ k, k ≠ source → k ∉ scratch → result.stk k = stk k) ∧
        Runs code ⟨some entry, reg, update stk source input⟩ result (rate * (input.length + 1))

def readThen {X Y Z : Type} (combine : X → Y → Z)
    (left : Word → Option (X × Word)) (right : Word → Option (Y × Word))
    (input : Word) : Option (Z × Word) := do
  let (x, tail) ← left input
  let (y, rest) ← right tail
  pure (combine x y, rest)

def clearEntry (done : Label) (path : List (Label × K)) : Label :=
  (path.head?.map Prod.fst).getD done

def clears (code : Label → Instruction K Label) (done : Label) :
    List (Label × K) → Prop
  | [] => True
  | (here, p) :: rest => code here = .discard p (clearEntry done rest) ∧ clears code done rest


/-- Result of a subroutine that may fail while retaining its input record. -/
def reply : Option Word → Word
  | none => []
  | some output => true :: output

def RetainingTime (f : Word → Word) : Prop :=
  polyTime id id (fun input => separatePair (input, f input))

/-- Each payload is an opaque word whose bit length is an explicit unary field. -/
def writeCounted (records : List Word) : Word :=
  unary records.length ++ records.flatMap (fun w => pairWords w [])

def readCountedWith {X : Type} (reader : Word → Option (X × Word))
    (input : Word) : Option (List X × Word) := do
  let (n, rest) ← readUnary input
  readList reader n rest

def readCounted (input : Word) : Option (List Word × Word) :=
  readCountedWith unpairWords input

def readWhole (input : Word) : Option (List Word) := do
  let (records, []) ← readCounted input | none
  pure records

/-- Read a unary ordinal and a complete counted list. Check the entire list,
including entries after the selected entry. -/
def access (input : Word) : Word := reply do
  let (i, rest) ← readUnary input
  let records ← readWhole rest
  records[i]?

def orderCode : Ordering → Word
  | .lt => [false, false]
  | .eq => [false, true]
  | .gt => [true, false]

def compareWords (input : Word) : Word := reply do
  let (x, y) ← unpairWords input
  pure (orderCode (compare x y))

/-- Compare two consecutive unary identifiers, accepting precisely two fields. -/
def compareIdentifiers (input : Word) : Word := reply do
  let (i, tail) ← readUnary input
  let (j, []) ← readUnary tail | none
  pure (orderCode (compare i j))

private def readStream : Nat → Word → Option (List Word)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, w@(_ :: _) => do
    let (x, tail) ← unpairWords w
    let records ← readStream n tail
    pure (x :: records)

/-- Turn a stream of consecutive length-delimited records into a counted list. -/
def emit (input : Word) : Word :=
  reply ((readStream input.length input).map writeCounted)

/-- Use the order of the surviving last occurrences. -/
def dedup (input : Word) : Word :=
  reply ((readWhole input).map (writeCounted ∘ List.dedup))

def Codec : Prop :=
  (∀ records rest, readCounted (writeCounted records ++ rest) = some (records, rest)) ∧
  (∀ w records rest, readCounted w = some (records, rest) → w = writeCounted records ++ rest) ∧
  (∀ w x y, unpairWords w = some (x, y) ↔ w = pairWords x y)

def AccessTime : Prop := RetainingTime access
def CompareWordsTime : Prop := RetainingTime compareWords
def CompareIdentifiersTime : Prop := RetainingTime compareIdentifiers
def EmitTime : Prop := RetainingTime emit
def DedupTime : Prop := RetainingTime dedup

def readSeparatePair : Word → Option (Word × Word)
  | false :: rest => some ([], rest)
  | true :: b :: rest => (readSeparatePair rest).map fun (x, y) => (b :: x, y)
  | _ => none

def SeparatePairCodec : Prop :=
  ∀ w x y, readSeparatePair w = some (x, y) ↔ w = separatePair (x, y)

variable {K Label : Type} [DecidableEq K] [Fintype K] [Fintype Label]

def StackSizeBound (code : Label → Instruction K Label) : Prop :=
  ∀ {start finish} {t : Nat}, Runs code start finish t →
    ∀ k, (finish.stk k).length ≤ (start.stk k).length + 2 * t

def ClearTime (code : Label → Instruction K Label) : Prop :=
  ∀ (done : Label) (path : List (Label × K)), clears code done path →
    ∀ (stk : K → Word) (reg : Option Bool) (bound : Nat), (∀ k, (stk k).length ≤ bound) →
    ∃ r : Option Bool, Runs code ⟨some (clearEntry done path), reg, stk⟩
      ⟨some done, r, fun k => if k ∈ path.map Prod.snd then [] else stk k⟩
      (path.length * (bound + 1))

/-- All labels belong to the common machine. The first fragment returns a
configuration accepted by the continuation, at a verified intermediate size. -/
def SequenceTime (code : Label → Instruction K Label) : Prop :=
  ∀ {X : Type} (start middle finish : X → Config K Label)
      (inputSize middleSize : X → Nat) (first second size : Polynomial Nat),
    (∀ x, Runs code (start x) (middle x) (first.eval (inputSize x))) →
    (∀ x, middleSize x ≤ size.eval (inputSize x)) →
    (∀ x, Runs code (middle x) (finish x) (second.eval (middleSize x))) →
    ∀ x, Runs code (start x) (finish x) ((first + second.comp size).eval (inputSize x))

/-- The loop state can include accumulators, cursor positions and preserved
words. A body failure stops the loop at the rejecting continuation. -/
def repeatUntil {X : Type} (body : X → Option X) : Nat → X → Option X
  | 0, x => some x
  | n + 1, x => (body x).bind (repeatUntil body n)

/-- A body reads the current physical counter only through the pop at entry.
Its certificate covers its complete actual execution and stacks used, including
copying, parsing and any cleanup necessary before returning to the loop. -/
def CountedLoop (code : Label → Instruction K Label) : Prop :=
  ∀ (counter : K) (entry bodyEntry done reject : Label)
    (_hentry : code entry = .pop counter (unaryNext bodyEntry reject done)),
  ∀ {X : Type} (body : X → Option X) (memory : X → K → Word) (rejected : X → Config K Label)
    (invariant : X → Prop) (initialSize : Nat) (size bodyTime : Polynomial Nat),
    (∀ x, invariant x → ∀ k, k ≠ counter → (memory x k).length ≤ size.eval initialSize) →
    (∀ x y, invariant x → body x = some y → invariant y) →
    (∀ x, invariant x → (rejected x).l = some reject) →
    (∀ x, invariant x → ∀ n ≤ size.eval initialSize,
      ∃ r : Option Bool, Runs code
        ⟨some bodyEntry, some true, update (memory x) counter (List.replicate n true)⟩
        (match body x with
          | none => rejected x
          | some y => ⟨some entry, r, update (memory y) counter (List.replicate n true)⟩)
        (bodyTime.eval (size.eval initialSize))) →
    ∀ x, invariant x → ∀ n ≤ size.eval initialSize, ∀ r : Option Bool,
    let finish := fun y => ⟨some done, none, update (memory y) counter []⟩
    let outcome := fun matchResult =>
      match matchResult with
      | .inl y => finish y
      | .inr y => rejected y
    ∃ result : X ⊕ X,
      (match result with
      | .inl y => repeatUntil body n x = some y
      | .inr _ => repeatUntil body n x = none) ∧
      Runs code ⟨some entry, r, update (memory x) counter (List.replicate n true)⟩
        (outcome result) (n * (bodyTime.eval (size.eval initialSize) + 1) + 1)

def MachineTime (code : Label → Instruction K Label) : Prop :=
  ∀ (input output : K) (entry : Label) (p : Polynomial Nat) (f : Word → Word),
    (∀ w, Runs code (initList (machine code input output entry) w)
      (haltList (machine code input output entry) (f w)) (p.eval w.length)) →
    polyTime id id f


def UnaryScan : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (source : K) (entry done malformed : Label),
    code entry = .pop source (unaryNext entry done malformed) →
    Scans code source ∅ entry done malformed readUnary 1


def CountedScan : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (source counter : K) (_ : source ≠ counter) (scratch : Finset K) (_ : counter ∉ scratch)
    (entry inc loop read done malformed : Label) {X : Type}
    (reader : Word → Option (X × Word)) (rate : Nat),
    code entry = .pop source (unaryNext inc loop malformed) →
    code inc = .push counter true entry →
    code loop = .pop counter (fun b => if b.isSome then read else done) →
    Scans code source scratch read loop malformed reader rate →
    Scans code source (insert counter scratch) entry done malformed
      (readCountedWith reader) (rate + 3)

def CopyTime : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (source destination a b : K)
    (_ : source ≠ destination) (hsa : source ≠ a) (hsb : source ≠ b)
    (_hda : destination ≠ a) (hdb : destination ≠ b) (hab : a ≠ b)
    (start restore emit next : Label),
    code start = .duplicate source a b hsa hsb hab restore →
    code restore = .transfer a source hsa.symm emit →
    code emit = .transfer b destination hdb.symm next →
    ∀ (stk : K → Word), stk a = [] → stk b = [] → ∀ r : Option Bool,
    ExactRuns code ⟨some start, r, stk⟩
      ⟨some next, none, update stk destination (stk source ++ stk destination)⟩
      (3 * ((stk source).length + 1))

/-- Append an already encoded item to a reversed output stream and increment
the unary count. The caller may copy a live item to the supplied item stack
ahead of this fragment. -/
def AccumulateTime : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (item accumulator count : K) (hia : item ≠ accumulator)
    (_ : item ≠ count) (_ : accumulator ≠ count) (entry inc done : Label),
    code entry = .transfer item accumulator hia inc →
    code inc = .push count true done →
    ∀ (stk : K → Word) (r : Option Bool),
    ExactRuns code ⟨some entry, r, stk⟩
      ⟨some done, none, update (update (update stk item []) accumulator
        ((stk item).reverse ++ stk accumulator)) count (true :: stk count)⟩
      ((stk item).length + 2)

/-- Reverse the accumulated stream to output, prepend the unary delimiter, and
prepend the true bits of the count. Both the stream and count are consumed. -/
def FinishCountedTime : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (accumulator count output : K) (_ : accumulator ≠ count)
    (hao : accumulator ≠ output) (hco : count ≠ output)
    (entry delimiter prepend done : Label),
    code entry = .transfer accumulator output hao delimiter →
    code delimiter = .push output false prepend →
    code prepend = .transfer count output hco done →
    ∀ (stk : K → Word) (r : Option Bool),
    ExactRuns code ⟨some entry, r, stk⟩
      ⟨some done, none, update (update (update stk accumulator []) count []) output
        ((stk count).reverse ++ false :: ((stk accumulator).reverse ++ stk output))⟩
      ((stk accumulator).length + (stk count).length + 3)

/-- Store the original word in the result alongside the reply. The register
holding the original is consumed only when it is included in the result. -/
def FinishRetainingTime : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (source scratch output : K) (hsb : source ≠ scratch)
    (_ : source ≠ output) (hbo : scratch ≠ output)
    (entry reverse tag done : Label),
    code entry = .push output false reverse →
    code reverse = .transfer source scratch hsb tag →
    code tag = .tagTransfer scratch output hbo done →
    ∀ (stk : K → Word) (r : Option Bool), stk scratch = [] →
    ExactRuns code ⟨some entry, r, stk⟩
      ⟨some done, none, update (update stk source []) output
        (separatePair (stk source, stk output))⟩ (2 * (stk source).length + 3)

def ConsecutiveScan : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (source : K) (leftScratch rightScratch : Finset K)
    (entry middle done malformed : Label)
    {X Y Z : Type} (left : Word → Option (X × Word)) (right : Word → Option (Y × Word))
    (combine : X → Y → Z) (leftRate rightRate : Nat),
    Scans code source leftScratch entry middle malformed left leftRate →
    Scans code source rightScratch middle done malformed right rightRate →
    Scans code source (leftScratch ∪ rightScratch) entry done malformed
      (readThen combine left right) (leftRate + rightRate)

def StackSizeBoundStatement : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label), StackSizeBound code

def ClearTimeStatement : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label), ClearTime code

def SequenceTimeStatement : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label), SequenceTime code

def CountedLoopStatement : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label), CountedLoop code

def MachineTimeStatement : Prop :=
  ∀ {K Label : Type} [DecidableEq K] [Fintype K] [Fintype Label]
    (code : Label → Instruction K Label), MachineTime code

end TopicsUA.CSP.FrameWordScansSpec

namespace TopicsUA.CSP.FrameWordScansSpec

open Function (update)
open TimeModelSpec (Word)

def SeparatePairDecodeTime : Prop :=
  ∀ {K Label : Type} [DecidableEq K] (code : Label → Instruction K Label)
    (source destination buffer : K) (_ : source ≠ destination)
    (_ : source ≠ buffer) (hbd : buffer ≠ destination)
    (entry read pushFalse pushTrue restore done reject : Label),
    code entry = .pop source (unaryNext read restore reject) →
    code read = .pop source (unaryNext pushTrue pushFalse reject) →
    code pushFalse = .push buffer false entry →
    code pushTrue = .push buffer true entry →
    code restore = .transfer buffer destination hbd done →
    ∀ (stk : K → Word) (reg : Option Bool) (input : Word), stk buffer = [] →
    match readSeparatePair input with
    | some (x, y) => Runs code ⟨some entry, reg, update stk source input⟩
        ⟨some done, none, update (update stk source y) destination (x ++ stk destination)⟩
        (4 * (input.length + 1))
    | none => ∃ result : Config K Label, result.l = some reject ∧
        (∀ k, k ≠ source → k ≠ buffer → result.stk k = stk k) ∧
        Runs code ⟨some entry, reg, update stk source input⟩ result (4 * (input.length + 1))

namespace Scoped

open Turing TM2.Stmt

variable {K L R : Type} {Γ : K → Type}

/-- The two scratch ports keep the reverse copies separate from live data.
A caller port's alphabet can be any type equivalent to Bool. -/
structure Ports (Γ : K → Type) where
  argument : K
  result : K
  saved : K
  buffer : K
  argumentAlphabet : Γ argument ≃ Bool
  resultAlphabet : Γ result ≃ Bool
  savedAlphabet : Γ saved ≃ Bool
  bufferAlphabet : Γ buffer ≃ Bool
  argumentNeResult : argument ≠ result
  argumentNeSaved : argument ≠ saved
  argumentNeBuffer : argument ≠ buffer
  resultNeSaved : result ≠ saved
  resultNeBuffer : result ≠ buffer
  savedNeBuffer : saved ≠ buffer

inductive Phase (Local Caller : Type)
  | caller (label : Caller)
  | copy | restore | send | start
  | localRun (label : Local)
  | receive | finish
  deriving Fintype

abbrev Alphabet (tm : FinTM2) (Γ : K → Type) : tm.K ⊕ K → Type
  | .inl k => tm.Γ k
  | .inr k => Γ k

abbrev State (tm : FinTM2) (R : Type) := tm.σ × R × Option Bool

abbrev Statement (tm : FinTM2) (Γ : K → Type) (L R : Type) :=
  TM2.Stmt (Alphabet tm Γ) (Phase tm.Λ L) (State tm R)

abbrev Configuration (tm : FinTM2) (Γ : K → Type) (L R : Type) :=
  TM2.Cfg (Alphabet tm Γ) (Phase tm.Λ L) (State tm R)

def stackContents (tm : FinTM2) (localStacks : ∀ k, List (tm.Γ k)) (caller : ∀ k, List (Γ k)) :
    ∀ k, List (Alphabet tm Γ k)
  | .inl k => localStacks k
  | .inr k => caller k

/-- Redirect the callee's halt to the caller's result-transfer phase. -/
def liftLocal (tm : FinTM2) : TM2.Stmt tm.Γ tm.Λ tm.σ → Statement tm Γ L R
  | .push k f q => .push (.inl k) (fun s => f s.1) (liftLocal tm q)
  | .peek k f q => .peek (.inl k) (fun s a => (f s.1 a, s.2)) (liftLocal tm q)
  | .pop k f q => .pop (.inl k) (fun s a => (f s.1 a, s.2)) (liftLocal tm q)
  | .load f q => .load (fun s => (f s.1, s.2)) (liftLocal tm q)
  | .branch f q r => .branch (fun s => f s.1) (liftLocal tm q) (liftLocal tm r)
  | .goto f => .goto (fun s => .localRun (f s.1))
  | .halt => .goto (fun _ => .receive)

def liftConfiguration (tm : FinTM2) (c : TM2.Cfg tm.Γ tm.Λ tm.σ) (caller : ∀ k, List (Γ k))
    (state : R) (reg : Option Bool) : Configuration tm Γ L R :=
  ⟨some (c.l.elim .receive .localRun), (c.var, state, reg), stackContents tm c.stk caller⟩

/-- Move one bit per transition, converting the alphabet at the boundary. -/
def move (tm : FinTM2) (source destination : tm.K ⊕ K)
    (fromBit : Alphabet tm Γ source ≃ Bool) (toBit : Alphabet tm Γ destination ≃ Bool)
    (entry done : Phase tm.Λ L) : Statement tm Γ L R :=
  .pop source (fun s b => (s.1, s.2.1, b.map fromBit))
    (.branch (fun s => s.2.2.isSome)
      (.push destination (fun s => toBit.symm (s.2.2.getD false)) (.goto fun _ => entry))
      (.goto fun _ => done))

/-- Produce two reverse copies in one scan. -/
def copy (tm : FinTM2) (source first second : tm.K ⊕ K)
    (a : Alphabet tm Γ source ≃ Bool) (b : Alphabet tm Γ first ≃ Bool)
    (c : Alphabet tm Γ second ≃ Bool)
    (entry done : Phase tm.Λ L) : Statement tm Γ L R :=
  .pop source (fun s x => (s.1, s.2.1, x.map a))
    (.branch (fun s => s.2.2.isSome)
      (.push first (fun s => b.symm (s.2.2.getD false))
        (.push second (fun s => c.symm (s.2.2.getD false)) (.goto fun _ => entry)))
      (.goto fun _ => done))

/-- The caller supplies its own code and the continuation label. -/
def code {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) (p : Ports Γ)
    (caller : L → Statement m.tm Γ L R) (next : L) :
    Phase m.tm.Λ L → Statement m.tm Γ L R
  | .caller l => caller l
  | .copy => copy m.tm (.inr p.argument) (.inr p.saved) (.inr p.buffer)
      p.argumentAlphabet p.savedAlphabet p.bufferAlphabet .copy .restore
  | .restore => move m.tm (.inr p.saved) (.inr p.argument)
      p.savedAlphabet p.argumentAlphabet .restore .send
  | .send => move m.tm (.inr p.buffer) (.inl m.tm.k₀)
      p.bufferAlphabet m.inputAlphabet .send .start
  | .start => .load (fun s => (m.tm.initialState, s.2.1, none)) (.goto fun _ => .localRun m.tm.main)
  | .localRun l => liftLocal m.tm (m.tm.m l)
  | .receive => move m.tm (.inl m.tm.k₁) (.inr p.buffer)
      m.outputAlphabet p.bufferAlphabet .receive .finish
  | .finish => move m.tm (.inr p.buffer) (.inr p.result)
      p.bufferAlphabet p.resultAlphabet .finish (.caller next)

/-- The linked program is a finite machine when the caller also has finite
labels, state, and stack alphabets. Both designated ports are caller ports. -/
def machine {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    [DecidableEq K] [Fintype K] [Fintype L] [Fintype R]
    (m : TM2ComputableInPolyTime ea eb f) (p : Ports Γ)
    (host : L → Statement m.tm Γ L R) (main next : L) (initial : R)
    (input output : K) [Fintype (Γ input)] : FinTM2 := by
  letI := m.tm.kFin
  letI := m.tm.ΛFin
  letI := m.tm.σFin
  exact {
    K := m.tm.K ⊕ K
    k₀ := .inr input
    k₁ := .inr output
    Γ := Alphabet m.tm Γ
    Λ := Phase m.tm.Λ L
    main := .caller main
    σ := State m.tm R
    initialState := (m.tm.initialState, initial, none)
    Γk₀Fin := inferInstanceAs (Fintype (Γ input))
    m := code m p host next }

def LocalSimulation : Prop :=
  ∀ (tm : FinTM2) {K L R : Type} [DecidableEq K] {Γ : K → Type}
    (hostCode : Phase tm.Λ L → Statement tm Γ L R)
    (_ : ∀ l, hostCode (.localRun l) = liftLocal tm (tm.m l))
    (caller : ∀ k, List (Γ k)) (state : R) (reg : Option Bool)
    {start finish : tm.Cfg} {time : Nat},
    Nonempty (StateTransition.EvalsToInTime tm.step start (some finish) time) →
    Nonempty (StateTransition.EvalsToInTime (TM2.step hostCode)
      (liftConfiguration tm start caller state reg)
      (some (liftConfiguration tm finish caller state reg)) time)

/-- Install a checked finite-alphabet subroutine, preserving its argument,
the caller state, and the caller stacks outside the result port. The bound
includes setup and return scans. The result is available to a checked
decoder at the caller's continuation. -/
def CallTime : Prop :=
  ∀ {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (m : TM2ComputableInPolyTime ea eb f) (_ : ∀ k, Fintype (m.tm.Γ k))
    {K L R : Type} [DecidableEq K] {Γ : K → Type} (p : Ports Γ)
    (host : L → Statement m.tm Γ L R) (next : L),
    ∃ bound : Polynomial Nat,
    ∀ (args : α) (caller : ∀ k, List (Γ k)) (state : R),
      caller p.argument = (ea args).map p.argumentAlphabet.symm →
      caller p.saved = [] → caller p.buffer = [] →
      let start : Configuration m.tm Γ L R :=
        ⟨some .copy, (m.tm.initialState, state, none), stackContents m.tm (fun _ => []) caller⟩
      let finish : Configuration m.tm Γ L R :=
        ⟨some (.caller next), (m.tm.initialState, state, none),
          stackContents m.tm (fun _ => [])
            (update caller p.result ((eb (f args)).map p.resultAlphabet.symm ++ caller p.result))⟩
      Nonempty (StateTransition.EvalsToInTime (TM2.step (code m p host next)) start
        (some finish) (bound.eval (ea args).length))

end Scoped
end TopicsUA.CSP.FrameWordScansSpec

namespace TopicsUA.CSP.FrameWordScansSpec

open Turing
open Function (update)

/-- Bounded execution of a fragment of an already linked TM2 program. -/
def ProgramRuns {K L S : Type} [DecidableEq K] {Γ : K → Type}
    (code : L → TM2.Stmt Γ L S) (a b : TM2.Cfg Γ L S) (time : Nat) : Prop :=
  Nonempty (StateTransition.EvalsToInTime (TM2.step code) a (some b) time)

/-- Sequence fragments in the same linked program, using the certified size
of the intermediate argument to evaluate the second bound. -/
def ProgramSequenceTime : Prop :=
  ∀ {K L S X : Type} [DecidableEq K] {Γ : K → Type}
      (code : L → TM2.Stmt Γ L S) (start middle finish : X → TM2.Cfg Γ L S)
      (inputSize middleSize : X → Nat) (first second size : Polynomial Nat),
    (∀ x, ProgramRuns code (start x) (middle x) (first.eval (inputSize x))) →
    (∀ x, middleSize x ≤ size.eval (inputSize x)) →
    (∀ x, ProgramRuns code (middle x) (finish x) (second.eval (middleSize x))) →
    ∀ x, ProgramRuns code (start x) (finish x) ((first + second.comp size).eval (inputSize x))

/-- The success case carries the final state; on rejection retain the
state of the first failing iteration. -/
def loopResult {X : Type} (body : X → Option X) : Nat → X → X ⊕ X
  | 0, x => .inl x
  | n + 1, x => match body x with
    | none => .inr x
    | some y => loopResult body n y

/-- A counted loop over a linked TM2 program, including programs with disjoint
work stacks for checked subroutine calls. Each pop uses the declared test
register. The body returns to the entry with the remaining counter intact or
stops at its own rejecting configuration. -/
def ProgramCountedLoop : Prop :=
  ∀ {K L S X : Type} [DecidableEq K] {Γ : K → Type}
    (code : L → TM2.Stmt Γ L S) (counter : K) (tick : Γ counter)
    (entry bodyEntry done reject : L)
    (recordTest : S → Option (Γ counter) → S) (present : S → Bool)
    (_ : ∀ s a, present (recordTest s a) = a.isSome)
    (_ : code entry = .pop counter recordTest
      (.branch present (.goto fun _ => bodyEntry) (.goto fun _ => done)))
    (body : X → Option X) (memory : X → ∀ k, List (Γ k)) (state : X → S)
    (rejected : X → TM2.Cfg Γ L S) (invariant : X → Prop)
    (inputSize : Nat) (size bodyTime : Polynomial Nat),
    let bound := size.eval inputSize
    let time := bodyTime.eval bound
    let contents := fun x n => update (memory x) counter (List.replicate n tick)
    let start := fun x n => ⟨some entry, state x, contents x n⟩
    let finish := fun y => ⟨some done, recordTest (state y) none, contents y 0⟩
    (∀ x, invariant x → ∀ k, k ≠ counter → (memory x k).length ≤ bound) →
    (∀ x y, invariant x → body x = some y → invariant y) →
    (∀ x, invariant x → (rejected x).l = some reject) →
    (∀ x, invariant x → ∀ n ≤ bound,
      ProgramRuns code ⟨some bodyEntry, recordTest (state x) (some tick), contents x n⟩
        (match body x with | none => rejected x | some y => start y n) time) →
    ∀ x, invariant x → ∀ n ≤ bound, ProgramRuns code (start x n)
      ((loopResult body n x).elim finish rejected) (n * (time + 1) + 1)

end TopicsUA.CSP.FrameWordScansSpec

namespace TopicsUA.CSP.FrameWordScansSpec.Scoped

open Turing

variable {K Label Caller R : Type}

/-- Install Boolean stack instructions on the caller's stacks. The other
components of the state are retained, and label routing is explicit. -/
def liftBoolean (tm : FinTM2) (route : Label → Phase tm.Λ Caller) :
    TM2.Stmt (fun _ : K => Bool) Label (Option Bool) →
    Statement tm (fun _ : K => Bool) Caller R
  | .push k f q => .push (.inr k) (fun s => f s.2.2) (liftBoolean tm route q)
  | .peek k f q => .peek (.inr k) (fun s a => (s.1, s.2.1, f s.2.2 a)) (liftBoolean tm route q)
  | .pop k f q => .pop (.inr k) (fun s a => (s.1, s.2.1, f s.2.2 a)) (liftBoolean tm route q)
  | .load f q => .load (fun s => (s.1, s.2.1, f s.2.2)) (liftBoolean tm route q)
  | .branch f q r => .branch (fun s => f s.2.2) (liftBoolean tm route q) (liftBoolean tm route r)
  | .goto f => .goto (fun s => route (f s.2.2))
  | .halt => .halt

def liftBooleanConfiguration (tm : FinTM2) (route : Label → Phase tm.Λ Caller)
    (localStacks : ∀ k, List (tm.Γ k)) (localState : tm.σ) (callerState : R)
    (cfg : Config K Label) : Configuration tm (fun _ : K => Bool) Caller R :=
  ⟨cfg.l.map route, (localState, callerState, cfg.var), stackContents tm localStacks cfg.stk⟩

/-- A fragment that reaches a labeled continuation can be installed verbatim.
Local `stop` labels can be replaced by the real continuation code because no
such instruction executes in a run that ends at a labeled configuration. -/
def BooleanSimulation : Prop :=
  ∀ (tm : FinTM2) {K Label Caller R : Type} [DecidableEq K]
    (code : Label → Instruction K Label)
    (host : Phase tm.Λ Caller → Statement tm (fun _ : K => Bool) Caller R)
    (route : Label → Phase tm.Λ Caller)
    (_ : ∀ l, code l ≠ .stop → host (route l) = liftBoolean tm route (compile code l))
    (localStacks : ∀ k, List (tm.Γ k)) (localState : tm.σ) (callerState : R)
    {start finish : Config K Label} {time : Nat},
    finish.l.isSome = true →
    Runs code start finish time →
    ProgramRuns host (liftBooleanConfiguration tm route localStacks localState callerState start)
      (liftBooleanConfiguration tm route localStacks localState callerState finish) time

end TopicsUA.CSP.FrameWordScansSpec.Scoped

namespace TopicsUA.CSP.FrameWordScansSpec

open Turing
open TimeModelSpec (Word polyTime)

def ProgramStackSize : Prop :=
  ∀ tm : FinTM2, ∃ writesPerStep : Nat,
    ∀ {start finish : tm.Cfg} {time : Nat}, ProgramRuns tm.m start finish time →
      ∀ k, (finish.stk k).length ≤ (start.stk k).length + writesPerStep * time

def EncodedOutputSize : Prop :=
  ∀ {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}, polyTime ea eb f →
    ∃ size : Polynomial Nat, ∀ x, (eb (f x)).length ≤ size.eval (ea x).length

/-- Discharge the word-time interface from the linked machine's actual
initial-to-final runs, checking finiteness of every stack alphabet. -/
def ProgramMachineTime : Prop :=
  ∀ (tm : FinTM2) (_ : ∀ k, Fintype (tm.Γ k))
    {α β : Type} {ea : α → Word} {eb : β → Word} {f : α → β}
    (inputAlphabet : tm.Γ tm.k₀ ≃ Bool) (outputAlphabet : tm.Γ tm.k₁ ≃ Bool)
    (time : Polynomial Nat),
    (∀ x, ProgramRuns tm.m
      (initList tm ((ea x).map inputAlphabet.symm))
      (haltList tm ((eb (f x)).map outputAlphabet.symm))
      (time.eval (ea x).length)) →
    polyTime ea eb f

end TopicsUA.CSP.FrameWordScansSpec

namespace TopicsUA.CSP.FrameWordScansSpec

open TimeModelSpec (Word polyTime)

/-- Compose finite-alphabet transducers over a common intermediate encoding.
Each transducer may have its own machine and work-stack alphabets. -/
def PolyTimeComposition : Prop :=
  ∀ {α β γ : Type} {ea : α → Word} {em : β → Word} {eb : γ → Word}
    {f : α → β} {g : β → γ},
    polyTime ea em f → polyTime em eb g → polyTime ea eb (g ∘ f)

end TopicsUA.CSP.FrameWordScansSpec
