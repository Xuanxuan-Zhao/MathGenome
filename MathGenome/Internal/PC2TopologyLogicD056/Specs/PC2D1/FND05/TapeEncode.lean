import Mathlib.Computability.Primrec.List
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FieldShifts

namespace PC2D1.FND05.TapeEncode
open Tape Symbol FieldShifts
open Register (Program Instr Registers)

def reg : Instr → Nat
  | .halt => 0
  | .inc r _ | .dec r _ _ => r

def up : Instr → Bool
  | .inc .. => true
  | _ => false

def target : Instr → Fin 2 → Nat
  | .halt, _ => 0
  | .inc _ i, _ => i
  | .dec _ i j, z => if z = 0 then i else j

def extra (p : Program) := (p.map reg).sum

inductive Label where
  | boot | mark | scan | fill (n : Nat) | home
  | fetch (op : Option Instr)
  | sub (op : Instr) (j : Nat)
  deriving DecidableEq
open Label

def labels (p : Program) :=
  [boot, mark, scan, home, fetch none] ++
  (List.range (extra p + 1)).map fill ++
  p.flatMap fun o => fetch (some o) :: (List.range (16 + reg o)).map (sub o)

abbrev Q (p : Program) := State (labels p).length 1

def work (p : Program) (q : Label) : Q p :=
  .work (if h : (labels p).idxOf q < (labels p).length then ⟨_,h⟩
    else ⟨0, by simp [labels]⟩)

def jump (p : Program) (i : Nat) := work p (fetch p[i]?)

def liftState (p : Program) (o : Instr) : State (16 + reg o) 2 → Q p
  | .work j => work p (sub o j.val)
  | .halt z => jump p (target o z)

def row (p : Program) (q : Label) (a : Symbol) : Action (labels p).length 1 :=
  match q with
  | boot => ⟨a, .left, work p mark⟩
  | mark => ⟨leftMarker, .right, work p scan⟩
  | scan => if a = stroke then ⟨a, .right, work p scan⟩
            else ⟨a, .stay, work p (fill (extra p))⟩
  | fill 0 => ⟨rightMarker, .left, work p home⟩
  | fill (n+1) => ⟨separator, .right, work p (fill n)⟩
  | home => if a = leftMarker then ⟨a, .stay, jump p 0⟩ else ⟨a, .left, work p home⟩
  | fetch none => ⟨a, .stay, work p (fetch none)⟩
  | fetch (some .halt) => ⟨a, .right, .halt 0⟩
  | fetch (some o) => ⟨a, .stay, work p (sub o 0)⟩
  | sub o j =>
    if h : j < 16 + reg o then
      let act := (routine (reg o) (up o)).table ⟨j,h⟩ a
      ⟨act.write, act.move, liftState p o act.next⟩
    else ⟨a, .stay, work p (fetch none)⟩

def compile (p : Program) : Machine :=
  ⟨(labels p).length, 1, work p boot, fun i => row p (labels p)[i.val]⟩

def record (p : Program) (v : Registers) (b : Nat) :=
  marked [] (v 0) ((List.range' 1 (extra p)).map v) 0 b

def boundary (p : Program) (c : Register.Config) (b : Nat) : Config (compile p) :=
  let d := record p c.regs b
  match c.tag with
  | .running => ⟨jump p c.pc, d⟩
  | .looping => ⟨work p (fetch none), d⟩
  | .halted => ⟨.halt (0 : Fin 1), writeMove d leftMarker .right⟩

def compilerType := Program → Machine
def InitCorrect : Prop := ∀ p x, ∃ t, run (compile p) (initial (compile p) x) t =
  boundary p (Register.initial x) 0
def StepCorrect : Prop := ∀ p c b, ∃ t b', 0 < t ∧
  run (compile p) (boundary p c b) t = boundary p (Register.step p c) b'
def Correct : Prop := ∀ p x, eval (compile p) x = Register.eval p x
def Divergence : Prop := ∀ p x, (¬ (eval (compile p) x).Dom) ↔ ¬ (Register.eval p x).Dom
def Effective : Prop := Primrec (fun e => Tape.encode (compile (Register.decodeProgram e)))
end PC2D1.FND05.TapeEncode
