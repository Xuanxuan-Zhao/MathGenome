import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.StringCodes
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Nat.Find
import Mathlib.Data.Part

namespace PC2D1.FND05.Register
open PC2D1.FND04.PairData
noncomputable section

inductive Instr where
  | halt
  | inc (r i : Nat)
  | dec (r i j : Nat)
  deriving DecidableEq

abbrev Program := List Instr
abbrev Registers := Nat →₀ Nat

inductive Tag where
  | running
  | halted
  | looping
  deriving DecidableEq

structure Config where
  pc : Nat
  regs : Registers
  tag : Tag

def encodeInstr : Instr → Nat
  | .halt => 0
  | .inc r i => 2 * pairT r i + 1
  | .dec r i j => 2 * pairT r (pairT i j) + 2

def decodeInstr (n : Nat) : Instr :=
  if n = 0 then .halt
  else if n % 2 = 1 then .inc (fstT (n / 2)) (sndT (n / 2))
  else
    let u := (n - 2) / 2
    .dec (fstT u) (fstT (sndT u)) (sndT (sndT u))

def encodeProgram (p : Program) (tag : Nat) : Nat :=
  pairT (StringCodes.code (p.map encodeInstr)) tag

def decodeProgram (e : Nat) : Program :=
  (StringCodes.decode (fstT e)).map decodeInstr

def start (pc : Nat) (regs : Registers) : Config := ⟨pc, regs, .running⟩

def initial (x : Nat) : Config := start 0 (Finsupp.single 0 x)

/-- Fetch by address before interpreting the instruction. -/
def step (p : Program) (c : Config) : Config :=
  match c.tag with
  | .halted | .looping => c
  | .running =>
    match p[c.pc]? with
    | none => { c with tag := .looping }
    | some .halt => { c with tag := .halted }
    | some (.inc r i) => start i (c.regs.update r (c.regs r + 1))
    | some (.dec r i j) =>
      if c.regs r = 0 then start j c.regs
      else start i (c.regs.update r (c.regs r - 1))

def run (p : Program) (c : Config) : Nat → Config
  | 0 => c
  | s + 1 => step p (run p c s)

def haltsAt (p : Program) (c : Config) (s : Nat) : Prop :=
  (run p c s).tag = .halted

/-- Full final state, defined precisely when the halted tag is reached. -/
def finish (p : Program) (c : Config) : Part Config :=
  ⟨∃ s, haltsAt p c s, fun h => run p c (by classical exact Nat.find h)⟩

def evalFrom (p : Program) (pc : Nat) (regs : Registers) : Part Nat :=
  Part.map (fun c => c.regs 0) (finish p (start pc regs))

def eval (p : Program) (x : Nat) : Part Nat :=
  Part.map (fun c => c.regs 0) (finish p (initial x))

def phi (e x : Nat) : Part Nat := eval (decodeProgram e) x

def phiTuple (e : Nat) (xs : List Nat) : Part Nat := phi e (tupleT xs)

namespace Types
def ProgramType : Type 1 := Type
def RegistersType : Type 1 := Type
def encodeInstrType : Type := Instr → Nat
def decodeInstrType : Type := Nat → Instr
def encodeProgramType : Type := Program → Nat → Nat
def decodeProgramType : Type := Nat → Program
def startType : Type := Nat → Registers → Config
def initialType : Type := Nat → Config
def stepType : Type := Program → Config → Config
def runType : Type := Program → Config → Nat → Config
def haltsAtType : Type := Program → Config → Nat → Prop
def finishType : Type := Program → Config → Part Config
def evalFromType : Type := Program → Nat → Registers → Part Nat
def evalType : Type := Program → Nat → Part Nat
def phiType : Type := Nat → Nat → Part Nat
def phiTupleType : Type := Nat → List Nat → Part Nat
end Types
end
end PC2D1.FND05.Register
