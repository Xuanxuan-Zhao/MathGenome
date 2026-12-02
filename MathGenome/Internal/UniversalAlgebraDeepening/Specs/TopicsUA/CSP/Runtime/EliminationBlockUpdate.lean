import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Fintype.Option

namespace TopicsUA.CSP.Runtime.EliminationBlockSpec

open scoped BigOperators

/-- A chart keeps all ambient column positions, including unused ones. -/
structure Block (p d : Nat) where
  free : Fin d → Bool
  offset : Fin d → ZMod p
  column : Fin d → Fin d → ZMod p

def dot {p d : Nat} (a x : Fin d → ZMod p) : ZMod p :=
  ∑ i, a i * x i

def firstPivot {p d : Nat} (B : Block p d) (a : Fin d → ZMod p) : Option (Fin d) :=
  (List.finRange d).find? (fun j => B.free j && decide (dot a (B.column j) ≠ 0))

def erase {d : Nat} (free : Fin d → Bool) (j k : Fin d) : Bool :=
  free k && decide (k ≠ j)

structure Outcome (p d : Nat) where
  inconsistent : Bool
  block : Block p d

/-- The pivot vector and all dot products come from the same input block. -/
def update {p d : Nat} [Fact p.Prime] (B : Block p d) (a : Fin d → ZMod p) (rhs : ZMod p) :
    Outcome p d :=
  let r := rhs - dot a B.offset
  match firstPivot B a with
  | none => ⟨decide (r ≠ 0), B⟩
  | some j =>
    let g := dot a (B.column j)
    let free := erase B.free j
    ⟨false, ⟨free,
      fun i => B.offset i + (r / g) * B.column j i,
      fun k i => if free k then
        B.column k i - (dot a (B.column k) / g) * B.column j i
      else 0⟩⟩

theorem prime_lt {m p : Nat} (hm : 3 ≤ m) (hd : p ∣ m - 1) : p < m :=
  Nat.lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd) (by omega)

def residue {m p : Nat} (hm : 3 ≤ m) (hp : p.Prime) (hd : p ∣ m - 1)
    (x : ZMod p) : Fin m :=
  letI : NeZero p := ⟨hp.ne_zero⟩
  ⟨x.val, (ZMod.val_lt x).trans (prime_lt hm hd)⟩

def columnWord {m p d : Nat} (encode : ZMod p → Fin m) (x : Fin d → ZMod p) :
    List (Option (Fin m)) :=
  (List.ofFn (fun i => some (encode (x i)))) ++ [none]

def matrixWord {m p d : Nat} (encode : ZMod p → Fin m) (B : Block p d) :
    List (Option (Fin m)) :=
  columnWord encode B.offset ++ (List.ofFn B.column).flatMap (columnWord encode)

inductive Stack (K : Type)
  | mask
  | matrix
  | coefficients
  | scratch (k : K)
  deriving DecidableEq

def Alphabet (m : Nat) {K : Type} (Γ : K → Type) : Stack K → Type
  | .mask => Bool
  | .matrix => Option (Fin m)
  | .coefficients => Fin m
  | .scratch k => Γ k

abbrev Registers (m : Nat) (R : Type) := (Fin m × Bool) × R

/-- A callable TM2 program with its exact dependent alphabet and scratch layout. -/
structure Kernel (m : Nat) where
  Work : Type
  workFinite : Fintype Work
  workDecidable : DecidableEq Work
  Γ : Work → Type
  alphabetFinite : ∀ k, Fintype (Γ k)
  Label : Type
  labelsFinite : Fintype Label
  Private : Type
  registersFinite : Fintype Private
  reset : Private
  entry : Label
  program : Label → Turing.TM2.Stmt (Alphabet m Γ) Label (Registers m Private)

attribute [instance] Kernel.workFinite Kernel.workDecidable Kernel.labelsFinite
  Kernel.registersFinite Kernel.alphabetFinite

abbrev Kernel.Config {m : Nat} (K : Kernel m) :=
  Turing.TM2.Cfg (Alphabet m K.Γ) K.Label (Registers m K.Private)

def tapes {m p d : Nat} {K : Type} {Γ : K → Type} (encode : ZMod p → Fin m)
    (B : Block p d) (coefficients : List (Fin m)) : ∀ k, List (Alphabet m Γ k)
  | .mask => List.ofFn B.free
  | .matrix => matrixWord encode B
  | .coefficients => coefficients
  | .scratch _ => []

def Kernel.input {m p d : Nat} (K : Kernel m) (encode : ZMod p → Fin m)
    (B : Block p d) (a : Fin d → ZMod p) (rhs : ZMod p) : K.Config :=
  ⟨some K.entry, ((encode rhs, false), K.reset), tapes encode B (List.ofFn (encode ∘ a))⟩

def Kernel.output {m p d : Nat} (K : Kernel m) (encode : ZMod p → Fin m)
    (result : Outcome p d) : K.Config :=
  ⟨none, ((encode 0, result.inconsistent), K.reset), tapes encode result.block []⟩

def Kernel.step {m : Nat} (K : Kernel m) (c : K.Config) : Option K.Config :=
  Turing.TM2.step K.program c

/-- The space bound holds for every reached configuration, including the local halt. -/
def KernelCorrect {m p : Nat} (hm : 3 ≤ m) (hp : p.Prime) (hd : p ∣ m - 1)
    (K : Kernel m) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  let encode := residue hm hp hd
  ∃ time space : Polynomial Nat, ∀ (d : Nat) (B : Block p d)
      (a : Fin d → ZMod p) (rhs : ZMod p),
    let start := K.input encode B a rhs
    let stop := K.output encode (update B a rhs)
    Nonempty (StateTransition.EvalsToInTime K.step start (some stop) (time.eval d)) ∧
    ∀ (n : Nat) (c : K.Config),
      (flip bind K.step)^[n] (some start) = some c →
      ∀ k : K.Work, (c.stk (.scratch k)).length ≤ space.eval d

def BlockUpdate : Prop :=
  ∀ (m : Nat) (hm : 3 ≤ m) (p : Nat) (hp : p.Prime) (hd : p ∣ m - 1),
    ∃ K : Kernel m, KernelCorrect hm hp hd K

def OutputShape : Prop :=
  ∀ (m p d : Nat) (hm : 3 ≤ m) (hp : p.Prime) (hd : p ∣ m - 1)
    (B : Block p d) (a : Fin d → ZMod p) (rhs : ZMod p),
    letI : Fact p.Prime := ⟨hp⟩
    let encode := residue hm hp hd
    let result := (update B a rhs).block
    (List.ofFn result.free).length = d ∧
    (columnWord encode result.offset).length = d + 1 ∧
    (∀ j, (columnWord encode (result.column j)).length = d + 1) ∧
    (matrixWord encode result).length = (d + 1) * (d + 1)

end TopicsUA.CSP.Runtime.EliminationBlockSpec
