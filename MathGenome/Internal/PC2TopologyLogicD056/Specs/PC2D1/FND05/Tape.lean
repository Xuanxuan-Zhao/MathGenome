import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register

namespace PC2D1.FND05.Tape

inductive Symbol where
  | blank | stroke | leftMarker | separator | rightMarker
  deriving DecidableEq

inductive Motion where
  | left | right | stay
  deriving DecidableEq

inductive State (n h : Nat) where
  | work (i : Fin n)
  | halt (i : Fin h)
  deriving DecidableEq

structure Action (n h : Nat) where
  write : Symbol
  move : Motion
  next : State n h

/-- Only working states have rows. Even the initial state may be a halt. -/
structure Machine where
  n : Nat
  h : Nat
  start : State n h
  table : Fin n → Symbol → Action n h

def symbolCode : Symbol → Nat
  | .blank => 0
  | .stroke => 1
  | .leftMarker => 2
  | .separator => 3
  | .rightMarker => 4

def symbolOf : Nat → Symbol
  | 0 => .blank
  | 1 => .stroke
  | 2 => .leftMarker
  | 3 => .separator
  | _ => .rightMarker

def motionCode : Motion → Nat
  | .left => 0
  | .right => 1
  | .stay => 2

def motionOf : Nat → Motion
  | 0 => .left
  | 1 => .right
  | _ => .stay

def stateCode {n h : Nat} : State n h → Nat
  | .work i => i.val
  | .halt i => n + i.val

def stateOf (n h : Nat) (pos : 0 < n + h) (u : Nat) : State n h :=
  let j := u % (n + h)
  have hj : j < n + h := Nat.mod_lt _ pos
  if w : j < n then .work ⟨j, w⟩ else .halt ⟨j - n, by omega⟩

def actionCode {n h : Nat} (a : Action n h) : Nat :=
  15 * stateCode a.next + 5 * motionCode a.move + symbolCode a.write

def actionOf (n h : Nat) (pos : 0 < n + h) (u : Nat) : Action n h :=
  ⟨symbolOf (u % 5), motionOf (u / 5 % 3), stateOf n h pos (u / 15)⟩

/-- A three-entry header followed by five actions per working state. -/
def encode (m : Machine) : Nat :=
  StringCodes.code (m.n :: m.h :: stateCode m.start ::
    (List.finRange m.n).flatMap fun i =>
      [Symbol.blank, .stroke, .leftMarker, .separator, .rightMarker].map
        fun a => actionCode (m.table i a))

/-- Reject an empty state space. On noncanonical codes use the record
reader's zero default and reduce state indices modulo the state count. -/
def decode (e : Nat) : Option Machine :=
  let n := StringCodes.read e 0
  let h := StringCodes.read e 1
  if pos : 0 < n + h then
    some ⟨n, h, stateOf n h pos (StringCodes.read e 2), fun i a =>
      actionOf n h pos (StringCodes.read e (3 + 5 * i.val + symbolCode a))⟩
  else none

/-- Both sides are nearest first, implicitly continued by blanks. -/
structure Cells where
  left : List Symbol
  head : Symbol
  right : List Symbol
  deriving DecidableEq

structure Config (m : Machine) where
  state : State m.n m.h
  cells : Cells

def input : Nat → Cells
  | 0 => ⟨[], .blank, []⟩
  | x + 1 => ⟨[], .stroke, List.replicate x .stroke⟩

def output (c : Cells) : Nat :=
  ((c.head :: c.right).takeWhile (· == Symbol.stroke)).length

def writeMove (c : Cells) (a : Symbol) : Motion → Cells
  | .left => ⟨c.left.tail, c.left.headD .blank, a :: c.right⟩
  | .right => ⟨a :: c.left, c.right.headD .blank, c.right.tail⟩
  | .stay => { c with head := a }

def initial (m : Machine) (x : Nat) : Config m := ⟨m.start, input x⟩

def step (m : Machine) (c : Config m) : Option (Config m) :=
  match c.state with
  | .halt _ => none
  | .work i =>
    let a := m.table i c.cells.head
    some ⟨a.next, writeMove c.cells a.write a.move⟩

/-- Bounded observation retains the last configuration after stopping. -/
def run (m : Machine) (c : Config m) : Nat → Config m
  | 0 => c
  | s + 1 =>
    let d := run m c s
    (step m d).getD d

def haltsAt (m : Machine) (c : Config m) (s : Nat) : Prop :=
  step m (run m c s) = none

noncomputable def finish (m : Machine) (c : Config m) : Part (Config m) :=
  ⟨∃ s, haltsAt m c s, fun h => run m c (by classical exact Nat.find h)⟩

noncomputable def eval (m : Machine) (x : Nat) : Part Nat :=
  Part.map (fun c => output c.cells) (finish m (initial m x))

namespace Types
def symbolCodeType : Type := Symbol → Nat
def symbolOfType : Type := Nat → Symbol
def motionCodeType : Type := Motion → Nat
def motionOfType : Type := Nat → Motion
def stateCodeType : Type := {n h : Nat} → State n h → Nat
def stateOfType : Type := (n h : Nat) → 0 < n + h → Nat → State n h
def actionCodeType : Type := {n h : Nat} → Action n h → Nat
def actionOfType : Type := (n h : Nat) → 0 < n + h → Nat → Action n h
def encodeType : Type := Machine → Nat
def decodeType : Type := Nat → Option Machine
def inputType : Type := Nat → Cells
def outputType : Type := Cells → Nat
def writeMoveType : Type := Cells → Symbol → Motion → Cells
def initialType : Type := (m : Machine) → Nat → Config m
def stepType : Type := (m : Machine) → Config m → Option (Config m)
def runType : Type := (m : Machine) → Config m → Nat → Config m
def haltsAtType : Type := (m : Machine) → Config m → Nat → Prop
def finishType : Type := (m : Machine) → Config m → Part (Config m)
def evalType : Type := Machine → Nat → Part Nat
end Types
end PC2D1.FND05.Tape
