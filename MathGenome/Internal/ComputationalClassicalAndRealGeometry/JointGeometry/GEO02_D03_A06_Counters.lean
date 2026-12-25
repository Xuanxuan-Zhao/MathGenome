import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Counters

namespace JointGeometry.CounterMachine

universe u

variable {Q : Type u}

namespace Configuration

/-- All three counts are at most the common bound. -/
def IsBounded (c : Configuration Q) (E : Nat) : Prop :=
  ∀ i, c.counts i ≤ E

private theorem bounded_update {c : Configuration Q} {E : Nat} (hc : c.IsBounded E)
    (i : Fin 3) {v : Nat} (hv : v ≤ E) (q : Q) :
    (Configuration.mk q (Function.update c.counts i v)).IsBounded E := by
  intro j
  change Function.update c.counts i v j ≤ E
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using hv
  · simpa only [Function.update_of_ne h] using hc j

end Configuration

namespace Program

variable [Finite Q]

def initialConfig (p : Program Q) : Configuration Q :=
  ⟨p.initial, fun _ => 0⟩

def acceptingConfig (p : Program Q) : Configuration Q :=
  ⟨p.accepting, fun _ => 0⟩

private def changeCounter (c : Configuration Q) (i : Fin 3) (v : Nat) (q : Q) :
    Configuration Q :=
  ⟨q, Function.update c.counts i v⟩

/-- The executable partial successor. Pass no bound for the unbounded machine. -/
def next (p : Program Q) (bound : Option Nat) (c : Configuration Q) :
    Option (Configuration Q) :=
  if Spec.valid bound c then
    match p.instruction c.state with
    | none => none
    | some (.increment i q) =>
        if Spec.canIncrement bound (c.counts i) then
          some (changeCounter c i (c.counts i + 1) q)
        else none
    | some (.decrement i q) =>
        if 0 < c.counts i then
          some (changeCounter c i (c.counts i - 1) q)
        else none
    | some (.branch i qZero qPos) =>
        some ⟨if c.counts i = 0 then qZero else qPos, c.counts⟩
  else none

/-- Directed legal transitions of the program. -/
def Step (p : Program Q) (bound : Option Nat) (c d : Configuration Q) : Prop :=
  Spec.step p bound c d

theorem next_eq_some (p : Program Q) (bound : Option Nat) (c d : Configuration Q) :
    p.next bound c = some d ↔ p.Step bound c d := by
  by_cases valid : Spec.valid bound c
  · cases hi : p.instruction c.state with
    | none => simp [next, Step, Spec.step, valid, hi]
    | some instr =>
      cases instr with
      | increment i q =>
        by_cases h : Spec.canIncrement bound (c.counts i) <;>
          simp [next, Step, Spec.step, valid, hi, h, changeCounter, eq_comm]
      | decrement i q =>
        by_cases h : 0 < c.counts i <;>
          simp [next, Step, Spec.step, valid, hi, h, changeCounter, eq_comm]
      | branch i qZero qPos =>
        by_cases h : c.counts i = 0
        · simp [next, Step, Spec.step, valid, hi, h, eq_comm]
        · simp [next, Step, Spec.step, valid, hi, h, Nat.pos_of_ne_zero h, eq_comm]
  · simp [next, Step, Spec.step, valid]

theorem step_deterministic (p : Program Q) (bound : Option Nat) (c d e : Configuration Q)
    (hd : p.Step bound c d) (he : p.Step bound c e) : d = e := by
  have hd' := (p.next_eq_some bound c d).mpr hd
  have he' := (p.next_eq_some bound c e).mpr he
  exact Option.some.inj (hd'.symm.trans he')

theorem step_preserves_bound (p : Program Q) (E : Nat) (c d : Configuration Q)
    (h : p.Step (some E) c d) : d.IsBounded E := by
  rcases h with ⟨hc, h⟩
  change c.IsBounded E at hc
  cases hi : p.instruction c.state with
  | none => simp [hi] at h
  | some instr =>
    cases instr with
    | increment i q =>
      simp only [hi, Spec.canIncrement] at h
      obtain ⟨hinc, rfl⟩ := h
      exact Configuration.bounded_update hc i (Nat.succ_le_of_lt hinc) q
    | decrement i q =>
      simp only [hi] at h
      obtain ⟨_, rfl⟩ := h
      exact Configuration.bounded_update hc i ((Nat.sub_le _ _).trans (hc i)) q
    | branch i qZero qPos =>
      simp only [hi] at h
      rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hc

theorem next_of_halt (p : Program Q) (bound : Option Nat) (c : Configuration Q)
    (h : p.instruction c.state = none) : p.next bound c = none := by
  simp [next, h]

end Program

end JointGeometry.CounterMachine
