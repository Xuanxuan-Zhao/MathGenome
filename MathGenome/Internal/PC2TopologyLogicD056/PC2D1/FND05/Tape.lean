import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Tape

namespace PC2D1.FND05.Tape.Impl
noncomputable section

abbrev symbolCode : Symbol → Nat := @Tape.symbolCode
abbrev symbolOf : Nat → Symbol := @Tape.symbolOf
abbrev motionCode : Motion → Nat := @Tape.motionCode
abbrev motionOf : Nat → Motion := @Tape.motionOf
abbrev stateCode : {n h : Nat} → State n h → Nat := @Tape.stateCode
abbrev stateOf : (n h : Nat) → 0 < n + h → Nat → State n h := @Tape.stateOf
abbrev actionCode : {n h : Nat} → Action n h → Nat := @Tape.actionCode
abbrev actionOf : (n h : Nat) → 0 < n + h → Nat → Action n h := @Tape.actionOf
abbrev encode : Machine → Nat := @Tape.encode
abbrev decode : Nat → Option Machine := @Tape.decode
abbrev input : Nat → Cells := @Tape.input
abbrev output : Cells → Nat := @Tape.output
abbrev writeMove : Cells → Symbol → Motion → Cells := @Tape.writeMove
abbrev initial : (m : Machine) → Nat → Config m := @Tape.initial
abbrev step : (m : Machine) → Config m → Option (Config m) := @Tape.step
abbrev run : (m : Machine) → Config m → Nat → Config m := @Tape.run
abbrev haltsAt : (m : Machine) → Config m → Nat → Prop := @Tape.haltsAt
abbrev finish : (m : Machine) → Config m → Part (Config m) := @Tape.finish
abbrev eval : Machine → Nat → Part Nat := @Tape.eval

end
end PC2D1.FND05.Tape.Impl

namespace PC2D1.FND05.Tape

@[simp] theorem output_input (x : Nat) : output (input x) = x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    cases x with
    | zero => rfl
    | succ x =>
      change ((Symbol.stroke :: List.replicate x Symbol.stroke).takeWhile
        (· == Symbol.stroke)).length = x + 1 at ih
      change ((Symbol.stroke :: List.replicate (x+1) Symbol.stroke).takeWhile
        (· == Symbol.stroke)).length = x + 2
      rw [List.replicate_succ (n := x)]
      exact congrArg Nat.succ ih

theorem output_nonstroke (c : Cells) (h : c.head ≠ .stroke) : output c = 0 := by
  cases c with
  | mk l a r => cases a <;> first | rfl | exact (h rfl).elim

theorem run_of_halt (m : Machine) (c : Config m) (h : step m c = none)
    (s : Nat) : run m c s = c := by
  induction s with
  | zero => rfl
  | succ s ih => simp [run, ih, h]

theorem eval_start_halt (m : Machine) (i : Fin m.h) (h : m.start = .halt i)
    (x : Nat) : eval m x = Part.some x := by
  have hs : step m (initial m x) = none := by simp [step, initial, h]
  have hd : ∃ s, haltsAt m (initial m x) s := ⟨0, hs⟩
  apply Part.ext
  intro y
  have hx : output (initial m x).cells = x := output_input x
  simp [eval, finish, run_of_halt m _ hs, hx, hd, eq_comm]

end PC2D1.FND05.Tape
