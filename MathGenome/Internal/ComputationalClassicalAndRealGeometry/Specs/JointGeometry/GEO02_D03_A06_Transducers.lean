import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_BinaryModel
import Mathlib.Data.Fintype.Sum

namespace Specs.JointGeometry.Transducers

open BinaryModel

/-- One operation per work stack, using only its top to choose the operation. -/
inductive StackChange
  | keep | pop | push (bit : Bool)

def StackChange.apply : StackChange → Bits → Bits
  | .keep, xs => xs
  | .pop, xs => xs.tail
  | .push b, xs => b :: xs

/-- The input head moves over the read-only input. Output is appended in order. -/
structure Edit (k : ℕ) where
  stack : Fin k → StackChange
  input : Move
  emit : Option Bool

structure Registers (k : ℕ) where
  head : ℤ
  stack : Fin k → Bits
  reversed : Bits

def Registers.empty (k : ℕ) : Registers k := ⟨0, fun _ => [], []⟩

abbrev View (k : ℕ) := Option Bool × (Fin k → Option Bool)

def Registers.view {k : ℕ} (r : Registers k) (input : Bits) : View k :=
  (if r.head < 0 then none else input[r.head.toNat]?, fun i => (r.stack i).head?)

def Edit.apply {k : ℕ} (op : Edit k) (r : Registers k) : Registers k :=
  ⟨r.head + op.input.offset, fun i => (op.stack i).apply (r.stack i),
    op.emit.elim r.reversed (fun b => b :: r.reversed)⟩

structure StackMachine (k : ℕ) (Q : Type) where
  start : Q
  transition : Q → View k → Option (Q × Edit k)

abbrev StackMachine.Config (k : ℕ) (Q : Type) := Q × Registers k

def StackMachine.step {k : ℕ} {Q : Type} (m : StackMachine k Q) (input : Bits)
    (c : Config k Q) : Option (Config k Q) :=
  (m.transition c.1 (c.2.view input)).map fun (q, op) => (q, op.apply c.2)

def StackMachine.run {k : ℕ} {Q : Type} (m : StackMachine k Q) (input : Bits)
    (c : Config k Q) : ℕ → Config k Q
  | 0 => c
  | n + 1 =>
    let d := m.run input c n
    (m.step input d).getD d

def StackMachine.outputsAt {k : ℕ} {Q : Type} (m : StackMachine k Q)
    (input : Bits) (t : ℕ) (output : Bits) : Prop :=
  let c := m.run input (m.start, Registers.empty k) t
  m.step input c = none ∧ c.2.reversed.reverse = output

/-- Structured scan programs. An operation can inspect only the input symbol and
the work stack tops. The meaning of a test is a finite table on the same view. -/
inductive Program (k : ℕ)
  | edit (op : View k → Edit k)
  | seq (left right : Program k)
  | branch (test : View k → Bool) (yes no : Program k)
  | loop (test : View k → Bool) (body : Program k)

inductive Program.Executes {k : ℕ} (input : Bits) :
    Program k → Registers k → Registers k → ℕ → Prop
  | edit (op : View k → Edit k) (r : Registers k) :
      Executes input (.edit op) r ((op (r.view input)).apply r) 1
  | seq {p q r s z i j} :
      Executes input p r s i → Executes input q s z j →
      Executes input (.seq p q) r z (i + j)
  | yes {test p q r s t} :
      test (r.view input) = true → Executes input p r s t →
      Executes input (.branch test p q) r s (1 + t)
  | no {test p q r s t} :
      test (r.view input) = false → Executes input q r s t →
      Executes input (.branch test p q) r s (1 + t)
  | done {test p r} :
      test (r.view input) = false → Executes input (.loop test p) r r 1
  | next {test p r s z i j} :
      test (r.view input) = true → Executes input p r s i →
      Executes input (.loop test p) s z j →
      Executes input (.loop test p) r z (1 + i + j)

/-- A trace of successive loop-body calls, with a uniform bound per call. -/
inductive Program.LoopTrace {k : ℕ} (input : Bits) (test : View k → Bool)
    (body : Program k) (bound : ℕ) : ℕ → Registers k → Registers k → Prop
  | done {r} : test (r.view input) = false → LoopTrace input test body bound 0 r r
  | next {r s z i j} :
      test (r.view input) = true → i ≤ bound →
      Executes input body r s i → LoopTrace input test body bound j s z →
      LoopTrace input test body bound (j + 1) r z

def OutputLength : Prop :=
  ∀ {k} (m : Machine (k + 2)) (x y : Bits) (t : ℕ),
    m.outputsAt x t y → y.length ≤ t

def ComposeMachines : Prop :=
  ∀ {k l} (m : Machine (k + 2)) (n : Machine (l + 2)),
    ∃ (j : ℕ) (p : Machine (j + 2)), ∀ (x y z : Bits) (s t : ℕ),
      m.outputsAt x s y → n.outputsAt y t z →
      ∃ u ≤ 2 * s + t + 2, p.outputsAt x u z

def PolyTimeComp : Prop :=
  ∀ {f g : Bits → Bits}, PolyTimeComputable f → PolyTimeComputable g →
    PolyTimeComputable (g ∘ f)

def ManyOneTrans : Prop :=
  ∀ {L M N : Language}, PolyTimeManyOne L M → PolyTimeManyOne M N → PolyTimeManyOne L N

def SimulateStack : Prop :=
  ∀ {k} {Q : Type} [Fintype Q] (m : StackMachine k Q),
    ∃ (p : Machine (k + 2)), ∀ (x y : Bits) (s : ℕ),
      m.outputsAt x s y → ∃ t ≤ 2 * s, p.outputsAt x t y

def StructuredPrograms : Prop :=
  ∀ {k} (p : Program k), ∃ m : Machine (k + 2), ∀ (x : Bits) (r : Registers k) (s : ℕ),
    p.Executes x (Registers.empty k) r s →
    ∃ t ≤ 2 * s, m.outputsAt x t r.reversed.reverse

def LoopTime : Prop :=
  ∀ {k} (input : Bits) (test : View k → Bool) (body : Program k) (bound j : ℕ) (r z : Registers k),
    body.LoopTrace input test bound j r z →
    ∃ t ≤ j * (bound + 1) + 1, (Program.loop test body).Executes input r z t

/-- A decreasing bounded counter certifies termination and time at each
nesting level. The body may itself be a loop with its own bound. -/
def RankedLoop : Prop :=
  ∀ {k} (input : Bits) (test : View k → Bool) (body : Program k)
    (rank : Registers k → ℕ) (invariant : Registers k → Prop) (bound : ℕ),
    (∀ r, invariant r → test (r.view input) = true →
      ∃ s t, invariant s ∧ rank s < rank r ∧ t ≤ bound ∧ body.Executes input r s t) →
    ∀ r, invariant r →
      ∃ s t, invariant s ∧ test (s.view input) = false ∧ t ≤ rank r * (bound + 1) + 1 ∧
        (Program.loop test body).Executes input r s t

def PolynomialPrograms : Prop :=
  ∀ {k} (p : Program k) (f : Bits → Bits) (bound : Polynomial ℕ),
    (∀ x, ∃ (r : Registers k) (s : ℕ), s ≤ bound.eval x.length ∧
      p.Executes x (Registers.empty k) r s ∧ r.reversed.reverse = f x) →
    PolyTimeComputable f

def nonemptyStack {k : ℕ} (src : Fin k) (v : View k) : Bool :=
  (v.2 src).isSome

def scanEdit {k : ℕ} (changeStack : Fin k → StackChange) (move : Move := .stay)
    (emit : Option Bool := none) : Program k :=
  .edit fun _ => ⟨changeStack, move, emit⟩

def emitBit {k : ℕ} (b : Bool) : Program k :=
  scanEdit (fun _ => .keep) .stay (some b)

def discardTop {k : ℕ} (src : Fin k) : Program k :=
  scanEdit (fun j => if j = src then .pop else .keep)

def popPush {k : ℕ} (src dst : Fin k) (b : Bool) : Edit k :=
  ⟨fun j => if j = src then .pop else if j = dst then .push b else .keep, .stay, none⟩

def scanTransfer {k : ℕ} (src dst : Fin k) (emit : Bool) : Program k :=
  .loop (nonemptyStack src)
    (.edit fun v => { popPush src dst ((v.2 src).getD false) with
      emit := if emit then v.2 src else none })

def transferStack {k : ℕ} (src dst : Fin k) : Program k :=
  scanTransfer src dst false

/-- Append a copy of the record at the source and restore its stack contents. -/
def copyRecord {k : ℕ} (src scratch : Fin k) : Program k :=
  .seq (scanTransfer src scratch true) (transferStack scratch src)

def emitStack {k : ℕ} (src : Fin k) : Program k :=
  .loop (nonemptyStack src)
    (.edit fun v => ⟨fun i => if i = src then .pop else .keep, .stay, v.2 src⟩)

def walkInput {k : ℕ} (src : Fin k) (move : Move) : Program k :=
  .loop (nonemptyStack src) (scanEdit (fun i => if i = src then .pop else .keep) move)

/-- Drain a unary stack in pairs and form the unary quotient. On a positive
input the last pair or singleton emits the remainder bit. -/
def halveBody {k : ℕ} (src scratch : Fin k) : Program k :=
  .seq (discardTop src)
      (.branch (nonemptyStack src)
        (.seq (.edit fun _ => popPush src scratch true)
          (.branch (nonemptyStack src) (scanEdit fun _ => .keep) (emitBit false)))
        (emitBit true))

def halveUnary {k : ℕ} (src scratch : Fin k) : Program k :=
  .loop (nonemptyStack src) (halveBody src scratch)

/-- Emit the adopted framed little-endian encoding, using an empty scratch stack. -/
def emitNatBody {k : ℕ} (src scratch : Fin k) : Program k :=
  .seq (emitBit true) (.seq (halveUnary src scratch) (transferStack scratch src))

def emitUnaryAsNat {k : ℕ} (src scratch : Fin k) : Program k :=
  .seq (.loop (nonemptyStack src) (emitNatBody src scratch)) (emitBit false)

def TransferStack : Prop :=
  ∀ {k} (x : Bits) (src dst : Fin k) (r : Registers k), src ≠ dst →
    (transferStack src dst).Executes x r
      { r with stack := Function.update (Function.update r.stack src []) dst ((r.stack src).reverse ++ r.stack dst) } (2 * (r.stack src).length + 1)

def CopyRecord : Prop :=
  ∀ {k} (x : Bits) (src scratch : Fin k) (r : Registers k), src ≠ scratch → r.stack scratch = [] →
    (copyRecord src scratch).Executes x r { r with reversed := (r.stack src).reverse ++ r.reversed }
      (4 * (r.stack src).length + 2)

def EmitStack : Prop :=
  ∀ {k} (x : Bits) (src : Fin k) (r : Registers k),
    (emitStack src).Executes x r
      { r with
        stack := Function.update r.stack src []
        reversed := (r.stack src).reverse ++ r.reversed } (2 * (r.stack src).length + 1)

def WalkInput : Prop :=
  ∀ {k} (x : Bits) (src : Fin k) (move : Move) (r : Registers k),
    (walkInput src move).Executes x r
      { r with
        stack := Function.update r.stack src []
        head := r.head + ((r.stack src).length : ℤ) * move.offset } (2 * (r.stack src).length + 1)

def EmitUnaryAsNat : Prop :=
  ∀ {k} (x : Bits) (src scratch : Fin k) (r : Registers k) (n : ℕ),
    src ≠ scratch → r.stack src = List.replicate n true → r.stack scratch = [] →
    ∃ t ≤ 12 * n + 2, (emitUnaryAsNat src scratch).Executes x r
      { r with
        stack := Function.update r.stack src []
        reversed := (encodeNat n).reverse ++ r.reversed } t

end Specs.JointGeometry.Transducers
