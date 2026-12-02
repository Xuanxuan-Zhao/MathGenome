import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel

/-!
# Counted bit-stack programs for equality elimination

The register layout, programs, and execution rules are shared by the class
enumeration and scope rewriting stages. Every primitive action and every test
costs one TM2 transition.
-/

namespace TopicsUA.CSP.StackProgram

open Turing.TM2
open Turing.TM2.Stmt

abbrev Word := TimeModelSpec.Word

/-- Every register is a stack of bits. The machine can inspect or move only
one top symbol at a time. -/
abbrev Register := Fin 32
abbrev Memory := Register → Word

inductive Operation
  | push (k : Register) (b : Bool)
  | pop (k : Register)
  | move (source dest : Register)
  | copyTop (source dest : Register)

def Operation.run : Operation → Memory → Memory
  | .push k b, s => Function.update s k (b :: s k)
  | .pop k, s => Function.update s k (s k).tail
  | .move a b, s =>
    match s a with
    | [] => s
    | x :: xs =>
      let t := Function.update s a xs
      Function.update t b (x :: t b)
  | .copyTop a b, s =>
    match s a with
    | [] => s
    | x :: _ => Function.update s b (x :: s b)

inductive Test
  | nonempty (k : Register)
  | bit (k : Register) (b : Bool)
  | empty (k : Register)

def Test.reg : Test → Register
  | .nonempty k | .bit k _ | .empty k => k

def Test.accept : Test → Option Bool → Bool
  | .nonempty _, v => v.isSome
  | .bit _ b, v => v == some b
  | .empty _, v => v.isNone

def Test.run (t : Test) (s : Memory) : Bool :=
  t.accept (s t.reg).head?

inductive Program
  | operation (op : Operation)
  | seq (first second : Program)
  | branch (test : Test) (yes no : Program)
  | loop (test : Test) (body : Program)

def Program.Address : Program → Type
  | .operation _ => Unit
  | .seq p q => p.Address ⊕ q.Address
  | .branch _ p q => Unit ⊕ (p.Address ⊕ q.Address)
  | .loop _ p => Unit ⊕ p.Address

@[instance_reducible] def Program.finiteAddress : ∀ p : Program, Fintype p.Address
  | .operation _ => inferInstanceAs (Fintype Unit)
  | .seq p q => @instFintypeSum _ _ p.finiteAddress q.finiteAddress
  | .branch _ p q =>
    @instFintypeSum _ _ (inferInstanceAs (Fintype Unit))
      (@instFintypeSum _ _ p.finiteAddress q.finiteAddress)
  | .loop _ p => @instFintypeSum _ _ (inferInstanceAs (Fintype Unit)) p.finiteAddress

def Program.entry : (p : Program) → p.Address
  | .operation _ => ()
  | .seq p _ => .inl p.entry
  | .branch .. | .loop .. => .inl ()

abbrev Statement (Λ : Type) := Stmt (fun _ : Register => Bool) Λ (Option Bool)
abbrev Configuration (Λ : Type) := Cfg (fun _ : Register => Bool) Λ (Option Bool)

def jump {Λ : Type} : Option Λ → Statement Λ
  | none => halt
  | some a => goto (fun _ => a)

def Operation.compile {Λ : Type} (op : Operation) (exit : Option Λ) : Statement Λ :=
  match op with
  | .push k b => Stmt.push k (fun _ => b) (jump exit)
  | .pop k => Stmt.pop k (fun v _ => v) (jump exit)
  | .move a b => Stmt.pop a (fun _ v => v)
      (branch Option.isSome
        (Stmt.push b (fun v => v.getD false) (load (fun _ => none) (jump exit)))
        (jump exit))
  | .copyTop a b => peek a (fun _ v => v)
      (branch Option.isSome
        (Stmt.push b (fun v => v.getD false) (load (fun _ => none) (jump exit)))
        (jump exit))

def Test.compile {Λ : Type} (t : Test) (yes no : Λ) : Statement Λ :=
  peek t.reg (fun _ v => v)
    (branch t.accept (load (fun _ => none) (jump (some yes)))
      (load (fun _ => none) (jump (some no))))

def loopTest {Λ : Type} (t : Test) (yes : Λ) (no : Option Λ) : Statement Λ :=
  peek t.reg (fun _ v => v)
    (branch t.accept (load (fun _ => none) (jump (some yes)))
      (load (fun _ => none) (jump no)))

def Program.compile {Λ : Type} :
    (p : Program) → (p.Address → Λ) → Option Λ → p.Address → Statement Λ
  | .operation op, _, exit, _ => op.compile exit
  | .seq p q, inject, _, .inl a =>
    p.compile (inject ∘ Sum.inl) (some (inject (.inr q.entry))) a
  | .seq _ q, inject, exit, .inr a => q.compile (inject ∘ Sum.inr) exit a
  | .branch t p q, inject, _, .inl _ =>
    t.compile (inject (.inr (.inl p.entry))) (inject (.inr (.inr q.entry)))
  | .branch _ p _, inject, exit, .inr (.inl a) =>
    p.compile (fun b => inject (.inr (.inl b))) exit a
  | .branch _ _ q, inject, exit, .inr (.inr a) =>
    q.compile (fun b => inject (.inr (.inr b))) exit a
  | .loop t p, inject, exit, .inl _ => loopTest t (inject (.inr p.entry)) exit
  | .loop _ p, inject, _, .inr a =>
    p.compile (inject ∘ Sum.inr) (some (inject (.inl ()))) a

/-- Execution time counts exactly one TM2 transition per primitive operation
or test, including the last unsuccessful test of a loop. -/
inductive Executes : Program → Memory → Memory → Nat → Prop
  | operation (op : Operation) (s : Memory) : Executes (.operation op) s (op.run s) 1
  | seq {p q s t w i j} : Executes p s t i → Executes q t w j → Executes (.seq p q) s w (i + j)
  | yes {test p q s w i} : test.run s = true → Executes p s w i →
      Executes (.branch test p q) s w (1 + i)
  | no {test p q s w i} : test.run s = false → Executes q s w i →
      Executes (.branch test p q) s w (1 + i)
  | done {test p s} : test.run s = false → Executes (.loop test p) s s 1
  | next {test p s t w i j} : test.run s = true → Executes p s t i →
      Executes (.loop test p) t w j → Executes (.loop test p) s w ((1 + i) + j)

/-- Registers read or written by a primitive action. -/
def Operation.registers : Operation → List Register
  | .push k _ | .pop k => [k]
  | .move a b | .copyTop a b => [a, b]

/-- Registers that a program can inspect or modify. -/
def Program.registers : Program → List Register
  | .operation op => op.registers
  | .seq p q => p.registers ++ q.registers
  | .branch t p q => t.reg :: (p.registers ++ q.registers)
  | .loop t p => t.reg :: p.registers

/-- The actual option-valued TM2 transition iterated exactly n times. -/
def Runs {Λ : Type} (M : Λ → Statement Λ)
    (a b : Configuration Λ) (n : Nat) : Prop :=
  (fun c : Option (Configuration Λ) => c.bind (step M))^[n] (some a) = some b

def input (w : Word) : Memory := Function.update (fun _ => []) 0 w
def output (w : Word) : Memory := Function.update (fun _ => []) 1 w

abbrev Program.machine (p : Program) : Turing.FinTM2 where
  K := Register
  k₀ := 0
  k₁ := 1
  Γ _ := Bool
  Λ := p.Address
  main := p.entry
  ΛFin := p.finiteAddress
  σ := Option Bool
  initialState := none
  m := p.compile id none

def ExecutesWithin (p : Program) (s t : Memory) (n : Nat) : Prop :=
  ∃ i ≤ n, Executes p s t i

def clear (k : Register) : Program :=
  .loop (.nonempty k) (.operation (.pop k))

/-- Consume the part accepted by a top test, moving its symbols in reverse order. -/
def transfer (test : Test) (dst : Register) : Program :=
  .loop test (.operation (.move test.reg dst))

def reverseOnto (src dst : Register) : Program :=
  transfer (.nonempty src) dst

def readUnary (src dst : Register) : Program :=
  .seq (transfer (.bit src true) dst) (.operation (.pop src))

def pushUnary (src dst : Register) : Program :=
  .seq (.operation (.push dst false)) (reverseOnto src dst)

scoped infixr:60 " ;;ₛ " => Program.seq
abbrev pushBit (k : Register) (b : Bool) : Program := .operation (.push k b)
abbrev popBit (k : Register) : Program := .operation (.pop k)
abbrev moveBit (a b : Register) : Program := .operation (.move a b)
abbrev copyBit (a b : Register) : Program := .operation (.copyTop a b)

def copyOnto (src dst scratch : Register) : Program :=
  reverseOnto src scratch ;;ₛ
    .loop (.nonempty scratch) (copyBit scratch dst ;;ₛ moveBit scratch src)

def skipUnary (src : Register) : Program :=
  .loop (.bit src true) (popBit src) ;;ₛ popBit src

def reverseNumerals (src dst scratch : Register) : Program :=
  .loop (.nonempty src) (readUnary src scratch ;;ₛ pushUnary scratch dst)

def emitUnary (src dst : Register) : Program :=
  reverseOnto src dst ;;ₛ pushBit dst false

-- Registers shared by the two equality-elimination stages.
abbrev source : Register := 0
abbrev destination : Register := 1
abbrev reverseEdges : Register := 2
abbrev edges : Register := 3
abbrev edgeCount : Register := 4
abbrev varCount : Register := 5
abbrev table : Register := 6
abbrev reverseTable : Register := 7
abbrev representativesTape : Register := 8
abbrev relationCount : Register := 9
abbrev coordinateCount : Register := 10
abbrev numeral : Register := 11
abbrev leftLabel : Register := 12
abbrev rightLabel : Register := 13
abbrev lookupIndex : Register := 14
abbrev label : Register := 15
abbrev scanNumeral : Register := 16
abbrev found : Register := 17
abbrev mismatch : Register := 18
abbrev soughtCopy : Register := 19
abbrev repCount : Register := 20
abbrev reverseResult : Register := 21
abbrev scanTape : Register := 22
abbrev copyBuffer : Register := 23
abbrev preservedCopy : Register := 24
abbrev skip : Register := 25

abbrev noAction : Program := popBit skip

def copy (a b : Register) : Program :=
  copyOnto a b copyBuffer

/-- Locate a table entry by consuming the unary position, with the table
preserved on its original stack. -/
def skipPositions : Program :=
  .loop (.nonempty lookupIndex) (popBit lookupIndex ;;ₛ skipUnary scanTape)

def getLabel (dst : Register) : Program :=
  copy table scanTape ;;ₛ skipPositions ;;ₛ readUnary scanTape dst ;;ₛ clear scanTape

def consumeComparison (a b : Register) : Program :=
  .loop (.nonempty a)
    (popBit a ;;ₛ .branch (.nonempty b) (popBit b) (clear a ;;ₛ pushBit mismatch true))

/-- Destructively compare two unary numbers. The mismatch stack is used
only as an empty/nonempty flag. -/
def compare (a b : Register) : Program :=
  consumeComparison a b ;;ₛ
  .branch (.nonempty b) (clear b ;;ₛ pushBit mismatch true) noAction

def readAndCompare : Program :=
  readUnary scanTape scanNumeral ;;ₛ copy label soughtCopy ;;ₛ compare soughtCopy scanNumeral

def searchStep : Program :=
  readAndCompare ;;ₛ
  .branch (.empty mismatch)
    (pushBit found true ;;ₛ clear scanTape)
    (clear mismatch ;;ₛ pushBit lookupIndex true)

/-- The search starts with an empty found stack. A successful match pushes
one bit. An empty found stack after the search signals absence. -/
def notFound : Test := .empty found

def searchTape : Program := .loop (.nonempty scanTape) searchStep

def findLabel (src : Register) : Program := copy src scanTape ;;ₛ searchTape

def moveNumeral (src dst scratch : Register) : Program :=
  readUnary src scratch ;;ₛ pushUnary scratch dst

def readLabel (src dst : Register) : Program :=
  readUnary src lookupIndex ;;ₛ getLabel dst

def loadNat (dst : Register) : Nat → Program
  | 0 => noAction
  | n + 1 => pushBit dst true ;;ₛ loadNat dst n

/-- The signature is fixed. This finite branch tree consumes the unary
symbol number and writes the selected arity in unary. -/
def selectArity : List Nat → Program
  | [] => clear numeral
  | a :: as => .branch (.empty numeral) (loadNat coordinateCount a)
      (popBit numeral ;;ₛ selectArity as)

def numerals (ns : List Nat) : Word := ns.flatMap TimeModelSpec.unary

def emptyOutside (s : Memory) (occupied : List Register) : Prop :=
  ∀ k ∉ occupied, s k = []

def takeNumber : Word → Nat × Word
  | [] => (0, [])
  | false :: w => (0, w)
  | true :: w => let (n, r) := takeNumber w; (n + 1, r)

/-- A polynomial bound applies to every bit word, with clean input and output memories. -/
def HasPolynomialExecution (p : Program) (f : Word → Word) (bound : Polynomial Nat) : Prop :=
  ∀ w, ExecutesWithin p (input w) (output (f w)) (bound.eval w.length)

end TopicsUA.CSP.StackProgram

namespace TopicsUA.CSP.UnaryStackProgramsSpec

open StackProgram
set_option linter.unusedVariables false -- The quantified hypotheses are part of the contracts.

def Compiled : Prop :=
  ∀ {p s w n}, Executes p s w n → ∀ {Λ : Type}
    (M : Λ → Statement Λ) (inject : p.Address → Λ) (exit : Option Λ),
    (∀ a, M (inject a) = p.compile inject exit a) →
    Runs M ⟨some (inject p.entry), none, s⟩ ⟨exit, none, w⟩ n

def PolynomialTime : Prop :=
  ∀ (program : Program) (f : Word → Word) (bound : Polynomial Nat),
    HasPolynomialExecution program f bound → TimeModelSpec.polyTime id id f

def Frame : Prop :=
  ∀ {p s w n}, Executes p s w n →
    ∀ {k : Register}, k ∉ p.registers → w k = s k

def BoundedFrame : Prop :=
  ∀ {p s w n}, ExecutesWithin p s w n →
    ∀ {k : Register}, k ∉ p.registers → w k = s k

def TakeNumber : Prop :=
  ∀ w, takeNumber w = (TimeModelSpec.readUnary w).getD (w.length, [])

def PushBit : Prop :=
  ∀ k b s, Executes (pushBit k b) s (Function.update s k (b :: s k)) 1

def PopBit : Prop :=
  ∀ k s, Executes (popBit k) s (Function.update s k (s k).tail) 1

def MoveBit : Prop :=
  ∀ a b s,
    let t := match s a with
      | [] => s
      | x :: xs =>
        let u := Function.update s a xs
        Function.update u b (x :: u b)
    Executes (moveBit a b) s t 1

def CopyBit : Prop :=
  ∀ a b s,
    let t := match s a with
      | [] => s
      | x :: _ => Function.update s b (x :: s b)
    Executes (copyBit a b) s t 1

def FindLabelMissing : Prop :=
  ∀ (src : Register) (_ : src ≠ scanTape) (_ : src ≠ copyBuffer)
    (s : Memory) (a : Nat) (xs : List Nat),
    s src = numerals xs → s label = List.replicate a true → a ∉ xs →
    (∀ k ∈ [scanTape, scanNumeral, soughtCopy, found, mismatch, copyBuffer, skip], s k = []) →
    ∃ t, notFound.run t = true ∧ t lookupIndex = List.replicate xs.length true ++ s lookupIndex ∧
      ExecutesWithin (findLabel src) s t
        ((9 * a + 20) * xs.length + 9 * (numerals xs).length + 5)

def BoundExactExecution : Prop :=
  ∀ {p s t i} (h : Executes p s t i),
    ExecutesWithin p s t i

def WeakenBound : Prop :=
  ∀ {p s t i j} (h : ExecutesWithin p s t i) (hij : i ≤ j),
    ExecutesWithin p s t j

def SequenceBound : Prop :=
  ∀ {p q s t w i j} (h : ExecutesWithin p s t i)
    (h' : ExecutesWithin q t w j),
    ExecutesWithin (.seq p q) s w (i + j)

def LoopBound : Prop :=
  ∀ {body : Program} {test : Test} {P : Memory → Prop}
    {rank : Memory → Nat} {c : Nat} {s : Memory} (hs : P s)
    (runBody : ∀ x, P x → test.run x = true →
      ∃ y, P y ∧ rank y < rank x ∧ ExecutesWithin body x y c),
    ∃ t, P t ∧ test.run t = false ∧
      ExecutesWithin (.loop test body) s t ((1 + c) * rank s + 1)

def Clear : Prop :=
  ∀ (k : Register) (s : Memory),
    Executes (clear k) s (Function.update s k []) (2 * (s k).length + 1)

def Transfer : Prop :=
  ∀ (test : Test) (dst : Register) (hreg : test.reg ≠ dst)
    (s : Memory) (front rest : Word) (hs : s test.reg = front ++ rest)
    (run : ∀ b ∈ front, test.accept (some b) = true)
    (stop : test.accept rest.head? = false),
    Executes (transfer test dst) s
      (Function.update (Function.update s test.reg rest) dst (front.reverse ++ s dst))
      (2 * front.length + 1)

def Reverse : Prop :=
  ∀ {src dst : Register} (hne : src ≠ dst) (s : Memory),
    Executes (reverseOnto src dst) s
      (Function.update (Function.update s src []) dst ((s src).reverse ++ s dst))
      (2 * (s src).length + 1)

def ReadUnaryDelimited : Prop :=
  ∀ {src dst : Register} (hne : src ≠ dst) (s : Memory)
    (n : Nat) (rest : Word) (hs : s src = TimeModelSpec.unary n ++ rest),
    Executes (readUnary src dst) s
      (Function.update (Function.update s src rest) dst (List.replicate n true ++ s dst))
      (2 * n + 2)

def PushUnary : Prop :=
  ∀ {src dst : Register} (hne : src ≠ dst) (s : Memory)
    (n : Nat) (h : s src = List.replicate n true),
    Executes (pushUnary src dst) s
      (Function.update (Function.update s src []) dst (TimeModelSpec.unary n ++ s dst))
      (2 * n + 2)

def Copy : Prop :=
  ∀ {src dst scratch : Register}
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch)
    (s : Memory) (hs : s scratch = []),
    Executes (copyOnto src dst scratch) s (Function.update s dst (s src ++ s dst))
      (5 * (s src).length + 2)

def EmitUnary : Prop :=
  ∀ {src dst : Register} (hne : src ≠ dst) (s : Memory)
    (n : Nat) (h : s src = List.replicate n true),
    Executes (emitUnary src dst) s
      (Function.update (Function.update s src []) dst
        ((TimeModelSpec.unary n).reverse ++ s dst)) (2 * n + 2)

def ReverseNumerals : Prop :=
  ∀ {src dst scratch : Register}
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch)
    (s : Memory) (ns : List Nat) (hsrc : s src = numerals ns) (hs : s scratch = []),
    Executes (reverseNumerals src dst scratch) s
      (Function.update (Function.update s src []) dst (numerals ns.reverse ++ s dst))
      (4 * (numerals ns).length + ns.length + 1)

def MoveNumeral : Prop :=
  ∀ {src dst scratch : Register}
    (hsd : src ≠ dst) (hss : src ≠ scratch) (hds : dst ≠ scratch)
    (s : Memory) (n : Nat) (rest : Word) (hsrc : s src = TimeModelSpec.unary n ++ rest)
    (hs : s scratch = []),
    Executes (moveNumeral src dst scratch) s
      (Function.update (Function.update s src rest) dst (TimeModelSpec.unary n ++ s dst))
      (4 * n + 4)

def SkipUnary : Prop :=
  ∀ (src : Register) (s : Memory) (n : Nat) (rest : Word)
    (hs : s src = TimeModelSpec.unary n ++ rest),
    Executes (skipUnary src) s (Function.update s src rest) (2 * n + 2)

def Compare : Prop :=
  ∀ {a b : Register}
    (hab : a ≠ b) (ham : a ≠ mismatch) (hbm : b ≠ mismatch) (hbs : b ≠ skip)
    (has : a ≠ skip) (s : Memory) (x y : Nat)
    (ha : s a = List.replicate x true) (hb : s b = List.replicate y true)
    (hm : s mismatch = []) (hs : s skip = []),
    ExecutesWithin (compare a b) s
      (Function.update (Function.update (Function.update s a []) b [])
        mismatch (if x = y then [] else [true]))
      (4 * x + 2 * y + 6)

def LoadNat : Prop :=
  ∀ (dst : Register) (hd : dst ≠ skip) (n : Nat) (s : Memory)
    (hs : s skip = []),
    Executes (loadNat dst n) s (Function.update s dst (List.replicate n true ++ s dst))
      (n + 1)

def SelectArity : Prop :=
  ∀ (arities : List Nat) (s : Memory) (j : Nat)
    (hi : s numeral = List.replicate j true) (hs : s skip = []),
    let a := arities[j]?.getD 0
    ExecutesWithin (selectArity arities) s
      (Function.update (Function.update s numeral []) coordinateCount
        (List.replicate a true ++ s coordinateCount))
      (2 * j + a + 2)

def YesBound : Prop :=
  ∀ {p q : Program} {test : Test} {s t : Memory} {n : Nat}
    (h : test.run s = true) (hr : ExecutesWithin p s t n),
    ExecutesWithin (.branch test p q) s t (1 + n)

def NoBound : Prop :=
  ∀ {p q : Program} {test : Test} {s t : Memory} {n : Nat}
    (h : test.run s = false) (hr : ExecutesWithin q s t n),
    ExecutesWithin (.branch test p q) s t (1 + n)

def NextBound : Prop :=
  ∀ {p : Program} {test : Test} {s t w : Memory} {i j : Nat}
    (h : test.run s = true) (hr : ExecutesWithin p s t i) (ht : ExecutesWithin (.loop test p) t w j),
    ExecutesWithin (.loop test p) s w (1 + i + j)

def FindLabel : Prop :=
  ∀ (src : Register) (hd₁ : src ≠ scanTape) (hd₂ : src ≠ copyBuffer)
    (s : Memory) (a : Nat) (xs : List Nat)
    (hp : s src = numerals xs) (hscan : s scanTape = [])
    (hkey : s label = List.replicate a true)
    (hn : s scanNumeral = []) (hq : s soughtCopy = [])
    (hf : s found = []) (hm : s mismatch = []) (hb : s copyBuffer = []) (hs : s skip = []),
    ExecutesWithin (findLabel src) s
      (Function.update (Function.update s found (if a ∈ xs then [true] else []))
        lookupIndex (List.replicate (xs.idxOf a) true ++ s lookupIndex))
      ((9 * a + 20) * xs.length + 9 * (numerals xs).length + 5)

def NumeralsLength : Prop :=
  ∀ (xs : List Nat) (n : Nat) (h : ∀ x ∈ xs, x ≤ n),
    (numerals xs).length ≤ (n + 1) * xs.length

def TakeNumberLength : Prop :=
  ∀ (w : Word),
    (takeNumber w).1 + (takeNumber w).2.length ≤ w.length

def TakeNumberEncode : Prop :=
  ∀ (n : Nat) (rest : Word),
    takeNumber (TimeModelSpec.unary n ++ rest) = (n, rest)

def ReadUnary : Prop :=
  ∀ {src dst : Register} (hne : src ≠ dst) (s : Memory),
    let (n, rest) := takeNumber (s src)
    Executes (readUnary src dst) s
      (Function.update (Function.update s src rest) dst (List.replicate n true ++ s dst))
      (2 * n + 2)

def GetLabel : Prop :=
  ∀ (dst : Register) (hd₂ : dst ≠ scanTape)
    (hd₃ : dst ≠ lookupIndex) (i : Nat) (xs : List Nat) (s : Memory)
    (hi : s lookupIndex = List.replicate i true) (htab : s table = numerals xs)
    (hscan : s scanTape = []) (hbuf : s copyBuffer = []),
    ExecutesWithin (getLabel dst) s
      (Function.update (Function.update s lookupIndex []) dst
        (List.replicate (xs[i]?.getD 0) true ++ s dst))
      (11 * (s table).length + 4 * i + 6)

def ReadLabel : Prop :=
  ∀ {src dst : Register}
    (hs₁ : src ≠ lookupIndex) (hs₂ : src ≠ table) (hs₃ : src ≠ scanTape)
    (hs₄ : src ≠ copyBuffer) (hsd : src ≠ dst) (hd₁ : dst ≠ scanTape) (hd₂ : dst ≠ lookupIndex)
    (s : Memory) (xs : List Nat) (i : Nat) (rest : Word) (hi : takeNumber (s src) = (i, rest))
    (htab : s table = numerals xs) (hidx : s lookupIndex = []) (hscan : s scanTape = [])
    (hbuf : s copyBuffer = []),
    ExecutesWithin (readLabel src dst) s
      (Function.update (Function.update s src rest) dst
        (List.replicate (xs[i]?.getD 0) true ++ s dst))
      (11 * (numerals xs).length + 6 * i + 8)

end TopicsUA.CSP.UnaryStackProgramsSpec
