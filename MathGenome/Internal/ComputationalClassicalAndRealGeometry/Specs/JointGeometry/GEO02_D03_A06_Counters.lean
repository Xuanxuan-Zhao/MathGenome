import Mathlib.Data.Fintype.Fin
import Mathlib.Logic.Function.Basic

/-! Three-counter programs for GEO02-D03-A06. -/

namespace JointGeometry.CounterMachine

universe u

/-- An instruction acts on one of the three counters. A branch reads the counter
and chooses a successor without modifying any count. -/
inductive Instruction (Q : Type u) where
  | increment (counter : Fin 3) (successor : Q)
  | decrement (counter : Fin 3) (successor : Q)
  | branch (counter : Fin 3) (ifZero ifPositive : Q)

/-- A configuration consists of the control state and the three natural counts. -/
structure Configuration (Q : Type u) where
  state : Q
  counts : Fin 3 → Nat

/-- A finite control table with a designated accepting halt. An absent instruction
at any other state also halts, so rejecting halts need no extra instruction. -/
structure Program (Q : Type u) [Finite Q] where
  initial : Q
  accepting : Q
  initial_ne_accepting : initial ≠ accepting
  instruction : Q → Option (Instruction Q)
  accepting_halts : instruction accepting = none

namespace Spec

variable {Q : Type u}

def boundedType := ∀ {Q : Type u}, Configuration Q → Nat → Prop

def bounded (c : Configuration Q) (E : Nat) : Prop :=
  ∀ i, c.counts i ≤ E

/-- The optional bound, when present, applies to all three counters. -/
def valid (bound : Option Nat) (c : Configuration Q) : Prop :=
  match bound with
  | none => True
  | some E => bounded c E

instance (bound : Option Nat) (c : Configuration Q) : Decidable (valid bound c) := by
  cases bound <;> unfold valid bounded <;> infer_instance

/-- The increment gate is automatic without a bound. -/
def canIncrement (bound : Option Nat) (v : Nat) : Prop :=
  match bound with
  | none => True
  | some E => v < E

instance (bound : Option Nat) (v : Nat) : Decidable (canIncrement bound v) := by
  cases bound <;> unfold canIncrement <;> infer_instance

variable [Finite Q]

def endpointType := ∀ {Q : Type u} [Finite Q], Program Q → Configuration Q

def initialConfig (p : Program Q) : Configuration Q :=
  ⟨p.initial, fun _ => 0⟩

def acceptingConfig (p : Program Q) : Configuration Q :=
  ⟨p.accepting, fun _ => 0⟩

def nextType :=
  ∀ {Q : Type u} [Finite Q], Program Q → Option Nat → Configuration Q → Option (Configuration Q)

/-- The expected value of the partial successor function. -/
def next (p : Program Q) (bound : Option Nat) (c : Configuration Q) :
    Option (Configuration Q) :=
  if valid bound c then
    match p.instruction c.state with
    | none => none
    | some (.increment i q) =>
        if canIncrement bound (c.counts i) then
          some ⟨q, Function.update c.counts i (c.counts i + 1)⟩
        else none
    | some (.decrement i q) =>
        if 0 < c.counts i then
          some ⟨q, Function.update c.counts i (c.counts i - 1)⟩
        else none
    | some (.branch i q₀ qPos) =>
        some ⟨if c.counts i = 0 then q₀ else qPos, c.counts⟩
  else none

def stepType :=
  ∀ {Q : Type u} [Finite Q], Program Q → Option Nat → Configuration Q → Configuration Q → Prop

/-- Declarative legal transitions, including the positive and zero branch
outcomes as separate cases. -/
def step (p : Program Q) (bound : Option Nat) (c d : Configuration Q) : Prop :=
  valid bound c ∧
    match p.instruction c.state with
    | none => False
    | some (.increment i q) =>
        canIncrement bound (c.counts i) ∧
          d = ⟨q, Function.update c.counts i (c.counts i + 1)⟩
    | some (.decrement i q) =>
        0 < c.counts i ∧ d = ⟨q, Function.update c.counts i (c.counts i - 1)⟩
    | some (.branch i q₀ qPos) =>
        (c.counts i = 0 ∧ d = ⟨q₀, c.counts⟩) ∨
          (0 < c.counts i ∧ d = ⟨qPos, c.counts⟩)

def next_eq_some : Prop :=
  ∀ {Q : Type u} [Finite Q] (p : Program Q) bound c d,
    next p bound c = some d ↔ step p bound c d

def step_deterministic : Prop :=
  ∀ {Q : Type u} [Finite Q] (p : Program Q) bound c d e,
    step p bound c d → step p bound c e → d = e

def step_preserves_bound : Prop :=
  ∀ {Q : Type u} [Finite Q] (p : Program Q) E c d, step p (some E) c d → bounded d E

def next_of_halt : Prop :=
  ∀ {Q : Type u} [Finite Q] (p : Program Q) bound c,
    p.instruction c.state = none → next p bound c = none

end Spec

end JointGeometry.CounterMachine
