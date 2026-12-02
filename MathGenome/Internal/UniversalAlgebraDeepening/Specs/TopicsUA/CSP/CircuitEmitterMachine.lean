import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import Mathlib.Data.Finset.Powerset

namespace TopicsUA.CSP.EmitterSpec

open TimeModelSpec (Word)
open Function (update)

abbrev Registers (R : Type) := R → Word

/-- A sweep either moves the actual bits or writes one true bit for each bit scanned. -/
inductive BitMap where
  | keep
  | ones
  deriving DecidableEq

def BitMap.apply : BitMap → Bool → Bool
  | .keep => id
  | .ones => fun _ => true

abbrev Sink (R : Type) := Option (R × BitMap)

def Sink.target (d : Sink R) : Option R := d.map Prod.fst

def disjoint [DecidableEq R] (s : R) (a b : Sink R) : Bool :=
  a.target != some s && b.target != some s &&
    (a.target.isNone || a.target != b.target)

def Sink.write [DecidableEq R] (d : Sink R) (w : Word) (s : Registers R) : Registers R :=
  match d with
  | none => s
  | some (r, f) => update s r (w.map f.apply ++ s r)

/-- Each instruction is over finitely many named stacks. A sweep reverses the
source into up to two destinations, preserving their old tails. Aliasing sweeps
and cancellations are defined as no-ops. -/
inductive Action (R : Type) where
  | push (r : R) (b : Bool)
  | sweep (source : R) (first second : Sink R)
  | cancel (first second : R)

def Action.apply [DecidableEq R] : Action R → Registers R → Registers R
  | .push r b, s => update s r (b :: s r)
  | .sweep r a b, s =>
    if disjoint r a b then b.write (s r).reverse (a.write (s r).reverse (update s r [])) else s
  | .cancel r u, s =>
    if r = u then s else
      let n := min (s r).length (s u).length
      update (update s r ((s r).drop n)) u ((s u).drop n)

/-- A sweep charges a step for each consumed bit plus its empty-stack test.
Cancellation consumes one pair per step until an empty stack is detected. -/
def Action.cost [DecidableEq R] : Action R → Registers R → Nat
  | .push .., _ => 1
  | .sweep r a b, s => if disjoint r a b then (s r).length + 1 else 1
  | .cancel r u, s => if r = u then 1 else min (s r).length (s u).length + 1

inductive Instruction (R L : Type) where
  | jump (next : L)
  | act (action : Action R) (next : L)
  | inspect (r : R) (remove : Bool) (empty zero one : L)
  | halt

structure Program (R L : Type) where
  entry : L
  input : R
  output : R
  code : L → Instruction R L

structure Configuration (R L : Type) where
  label : L
  regs : Registers R

def initial [DecidableEq R] (p : Program R L) (w : Word) : Configuration R L :=
  ⟨p.entry, update (fun _ => []) p.input w⟩

def select (empty zero one : L) : Option Bool → L
  | none => empty
  | some false => zero
  | some true => one

/-- One instruction at a program point, with its scan cost. A halt triggers
cleanup and has no successor in the program. -/
def transition [DecidableEq R] (p : Program R L) (c : Configuration R L) :
    Option (Configuration R L × Nat) :=
  match p.code c.label with
  | .jump next => some (⟨next, c.regs⟩, 1)
  | .act action next => some (⟨next, action.apply c.regs⟩, action.cost c.regs)
  | .inspect r remove empty zero one =>
    let next := select empty zero one (c.regs r).head?
    let regs := if remove then update c.regs r (c.regs r).tail else c.regs
    some (⟨next, regs⟩, 1)
  | .halt => none

/-- Clear each non-output stack by popping its bits and testing for the end, then
halt with the output stack intact. The two extra steps enter and leave cleanup. -/
def cleanupCost [Fintype R] [DecidableEq R] (output : R) (s : Registers R) : Nat :=
  2 + ∑ r ∈ Finset.univ.erase output, ((s r).length + 1)

inductive Execution [Fintype R] [DecidableEq R] (p : Program R L) :
    Configuration R L → Word → Nat → Prop where
  | halt {c} (h : p.code c.label = .halt) :
      Execution p c (c.regs p.output) (cleanupCost p.output c.regs)
  | step {c c' w k t} (h : transition p c = some (c', k)) (rest : Execution p c' w t) :
      Execution p c w (k + t)

/-- A polynomial bound counts the full weighted execution on every bit input. -/
def Simulation : Prop :=
  ∀ {R L : Type} [Fintype R] [DecidableEq R] [Fintype L]
    (p : Program R L) (f : Word → Word) (bound : Polynomial Nat),
    (∀ w, ∃ t ≤ bound.eval w.length, Execution p (initial p w) (f w) t) →
      TimeModelSpec.polyTime id id f

/-- The straight-line part of a routine can be spliced into a finite program.
The same action semantics and cost are used at every enclosing program point. -/
def runActions [DecidableEq R] (s : Registers R) (code : List (Action R)) : Registers R :=
  code.foldl (fun regs op => op.apply regs) s

def actionsCost [DecidableEq R] (s : Registers R) : List (Action R) → Nat
  | [] => 0
  | a :: code => a.cost s + actionsCost (a.apply s) code

/-- A finite portion of a control-flow trace, before the cleanup at halt. -/
inductive Path [DecidableEq R] (p : Program R L) :
    Configuration R L → Configuration R L → Nat → Prop where
  | refl (c) : Path p c c 0
  | step {c c' c'' k t} (h : transition p c = some (c', k)) (rest : Path p c' c'' t) :
      Path p c c'' (k + t)

/-- Certifies which labels contain the consecutive actions of a routine. -/
inductive ActionsAt (p : Program R L) : L → List (Action R) → L → Prop where
  | nil (l) : ActionsAt p l [] l
  | cons {l next done a code} (h : p.code l = .act a next) (rest : ActionsAt p next code done) :
      ActionsAt p l (a :: code) done

def ActionsAtCorrect : Prop :=
  ∀ {R L : Type} [DecidableEq R] {p : Program R L} {l done : L} {code : List (Action R)},
    ActionsAt p l code done → ∀ s,
    Path p ⟨l, s⟩ ⟨done, runActions s code⟩ (actionsCost s code)

/-- Unit-cost execution with an explicit register length bound at every program point. -/
inductive BoundedExecution [DecidableEq R] (p : Program R L) (size : Nat) :
    Configuration R L → Word → Nat → Prop where
  | halt {c} (h : p.code c.label = .halt) (hsize : ∀ r, (c.regs r).length ≤ size) :
      BoundedExecution p size c (c.regs p.output) 0
  | step {c c' w k t} (h : transition p c = some (c', k))
      (hsize : ∀ r, (c.regs r).length ≤ size) (rest : BoundedExecution p size c' w t) :
      BoundedExecution p size c w (t + 1)

def BoundedSimulation : Prop :=
  ∀ {R L : Type} [Fintype R] [DecidableEq R] [Fintype L]
    (p : Program R L) (f : Word → Word) (steps size : Polynomial Nat),
    (∀ w, ∃ t ≤ steps.eval w.length,
      BoundedExecution p (size.eval w.length) (initial p w) (f w) t) →
      TimeModelSpec.polyTime id id f

/-- Three temporary registers suffice for the derived word operations. -/
inductive Register (R : Type) where
  | user (r : R)
  | first
  | second
  | third
  deriving DecidableEq

def Register.equiv (R : Type) : Register R ≃ R ⊕ Fin 3 where
  toFun
    | .user r => .inl r
    | .first => .inr 0
    | .second => .inr 1
    | .third => .inr 2
  invFun
    | .inl r => .user r
    | .inr i => if i = 0 then .first else if i = 1 then .second else .third
  left_inv r := by cases r <;> rfl
  right_inv r := by
    cases r with
    | inl r => rfl
    | inr i =>
      have h : i = 0 ∨ i = 1 ∨ i = 2 := by
        have h₀ : (0 : Fin 3).val = 0 := rfl
        have h₁ : (1 : Fin 3).val = 1 := rfl
        have h₂ : (2 : Fin 3).val = 2 := rfl
        rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega) with h | h | h
        · exact Or.inl (Fin.ext (h.trans h₀.symm))
        · exact Or.inr (Or.inl (Fin.ext (h.trans h₁.symm)))
        · exact Or.inr (Or.inr (Fin.ext (h.trans h₂.symm)))
      rcases h with rfl | rfl | rfl <;> rfl

instance [Fintype R] : Fintype (Register R) :=
  Fintype.ofEquiv (R ⊕ Fin 3) (Register.equiv R).symm

namespace Routine

open Register

abbrev Code (R : Type) := List (Action (Register R))

def clear (r : Register R) : Action (Register R) := .sweep r none none

def move (r d : Register R) (f : BitMap := .keep) : Action (Register R) :=
  .sweep r (some (d, f)) none

/-- Read a user word into a temporary register, preserving the user word. -/
def clone (r : R) (toThird : Bool) : Code R :=
  let dst : Register R := if toThird then third else second
  [clear first, clear dst, move (user r) first,
    .sweep first (some (user r, .keep)) (some (dst, .keep))]

def restore (d : R) (f : BitMap) : Code R :=
  [move second first f, move first (user d)]

def copy (r d : R) : Code R :=
  clone r false ++ [clear (user d)] ++ restore d .keep

def length (r d : R) : Code R :=
  clone r false ++ [clear (user d)] ++ restore d .ones

/-- Unary addition in place. A unary natural is represented by a word of true bits. -/
def add (r d : R) : Code R := clone r false ++ restore d .ones

def emitBits (d : R) (bits : Word) : Code R := bits.map (Action.push (user d))

/-- Append a field to a reversed output buffer. -/
def emitUnary (r d : R) : Code R := add r d ++ [.push (user d) false]

def reverse (r : R) : Code R :=
  [clear first, clear second, move (user r) first, move first second, move second (user r)]

/-- Cancel marked positions against a copy of the word. Inspect the second
temporary for zero, one or absence. For comparison, inspect both temporaries. -/
def cancelCopies (r n : R) : Code R :=
  clone r false ++ clone n true ++ [.cancel second third]

def subtract (r n d : R) : Code R :=
  cancelCopies r n ++ [clear (user d)] ++ restore d .keep

def AgreementExcept [DecidableEq R] (d : R) (s t : Registers (Register R)) : Prop :=
  ∀ k, k ≠ d → t (user k) = s (user k)

def CopiesCorrect : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r d : R),
    let copyOut := runActions s (copy r d)
    let lenOut := runActions s (length r d)
    copyOut (user d) = s (user r) ∧ AgreementExcept d s copyOut ∧
    lenOut (user d) = List.replicate (s (user r)).length true ∧ AgreementExcept d s lenOut

def WritesCorrect : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r d : R) (bits : Word),
    let bitsOut := runActions s (emitBits d bits)
    let unaryOut := runActions s (emitUnary r d)
    let reversed := runActions s (reverse d)
    bitsOut (user d) = bits.reverse ++ s (user d) ∧ AgreementExcept d s bitsOut ∧
    unaryOut (user d) = (TimeModelSpec.unary (s (user r)).length).reverse ++ s (user d) ∧
    AgreementExcept d s unaryOut ∧
    reversed (user d) = (s (user d)).reverse ∧ AgreementExcept d s reversed

def AddCorrect : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r d : R),
    let out := runActions s (add r d)
    out (user d) = List.replicate (s (user r)).length true ++ s (user d) ∧
    AgreementExcept d s out

/-- Addition scans its source four times and clears two temporary registers.
The accumulator is extended by pushes, so its old length does not affect the cost. -/
def AddCost : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r d : R),
    actionsCost s (add r d) =
      (s first).length + (s second).length + 4 * (s (user r)).length + 6

def CancelCorrect : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r n : R),
    let out := runActions s (cancelCopies r n)
    out second = (s (user r)).drop (s (user n)).length ∧
    out third = (s (user n)).drop (s (user r)).length ∧
    (∀ k, out (user k) = s (user k))

def SubtractCorrect : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r n d : R),
    let out := runActions s (subtract r n d)
    out (user d) = (s (user r)).drop (s (user n)).length ∧ AgreementExcept d s out

def IndexedRead : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r n : R),
    ((runActions s (cancelCopies r n)) second).head? = (s (user r))[(s (user n)).length]?

def Comparison : Prop :=
  ∀ {R : Type} [DecidableEq R] (s : Registers (Register R)) (r n : R),
    let out := runActions s (cancelCopies r n)
    (out second = [] ↔ (s (user r)).length ≤ (s (user n)).length) ∧
    (out third = [] ↔ (s (user n)).length ≤ (s (user r)).length)

/-- Preserve one factor in a user register and consume a dedicated counter.
Both branches for a present bit lead to the same addition routine. -/
structure ProductLoop (p : Program (Register R) L) (loop work done : L)
    (left counter out : R) : Prop where
  test : p.code loop = .inspect (user counter) true done work work
  body : ActionsAt p work (add left out) loop

/-- The counter can start as a copy of any word. Each iteration adds the
length of the left word to the accumulator in unary. -/
def ProductCorrect : Prop :=
  ∀ {R L : Type} [DecidableEq R] {p : Program (Register R) L} {loop work done : L}
    {left counter out : R},
    left ≠ counter → left ≠ out → counter ≠ out → ProductLoop p loop work done left counter out →
    ∀ s, ∃ u t, Path p ⟨loop, s⟩ ⟨done, u⟩ t ∧
      t ≤ 1 + (s (user counter)).length *
        ((s first).length + (s second).length + 4 * (s (user left)).length + 7) ∧
      u (user out) = List.replicate ((s (user left)).length * (s (user counter)).length) true
        ++ s (user out) ∧
      u (user counter) = [] ∧
      (∀ k, k ≠ counter → k ≠ out → u (user k) = s (user k))

end Routine
end TopicsUA.CSP.EmitterSpec
