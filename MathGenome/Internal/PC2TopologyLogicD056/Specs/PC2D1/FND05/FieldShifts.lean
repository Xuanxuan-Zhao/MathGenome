import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Tape

namespace PC2D1.FND05.FieldShifts
open Tape Symbol

def strokes (x : Nat) := List.replicate x stroke
def before (xs : List Nat) := xs.flatMap fun x => strokes x ++ [separator]
def afterFields (ys : List Nat) := ys.flatMap fun y => separator :: strokes y

/-- Split a nonempty register list at the selected field. -/
def body (xs : List Nat) (x : Nat) (ys : List Nat) :=
  before xs ++ strokes x ++ afterFields ys

def marked (xs : List Nat) (x : Nat) (ys : List Nat) (l b : Nat) : Cells :=
  ⟨List.replicate l blank, leftMarker,
    body xs x ys ++ rightMarker :: List.replicate b blank⟩

/-- State 0 enters, 1 and 2 return, 3 reads a neighbor, 4 advances
the hole, 5..9 copy back, 10..14 carry right, 15+j seeks past j fields.
Exit 1 denotes a zero decrement. -/
def routine (r : Nat) (inc : Bool) : Machine where
  n := 16 + r
  h := 2
  start := .work ⟨0, by omega⟩
  table i a :=
    let w (j : Nat) (hj : j < 16 + r) : State (16+r) 2 := .work ⟨j,hj⟩
    let code := symbolCode a
    have hc : code < 5 := by unfold code; cases a <;> decide
    match i.val with
    | 0 => ⟨a, .right, w (r+15) (by omega)⟩
    | 1 => if a = leftMarker then ⟨a, .stay, .halt 0⟩ else ⟨a, .left, w 1 (by omega)⟩
    | 2 => if a = leftMarker then ⟨a, .stay, .halt 1⟩ else ⟨a, .left, w 2 (by omega)⟩
    | 3 => ⟨a, .left, w (5+code) (by omega)⟩
    | 4 => ⟨a, .right, w 3 (by omega)⟩
    | j =>
      if j < 10 then
        if j = 5 then ⟨blank, .left, w 1 (by omega)⟩
        else ⟨symbolOf (j-5), .right, w 4 (by omega)⟩
      else if j < 15 then
        if a = blank then ⟨symbolOf (j-10), .left, w 1 (by omega)⟩
        else ⟨symbolOf (j-10), .right, w (10+code) (by omega)⟩
      else if j = 15 then
        if inc then ⟨stroke, .right, w (10+code) (by omega)⟩
        else if a = stroke then ⟨a, .right, w 3 (by omega)⟩
        else ⟨a, .left, w 2 (by omega)⟩
      else if a = separator then ⟨a, .right, w (i.val-1) (by omega)⟩
      else ⟨a, .right, .work i⟩

def routineType := Nat → Bool → Machine

/-- k = xs.length + 1 + ys.length, r = xs.length. Explicit blank
padding on either side may vary without changing the infinite tape. -/
def Correct : Prop :=
  ∀ (xs : List Nat) (x : Nat) (ys : List Nat) (inc : Bool) (l b : Nat),
    let m := routine xs.length inc
    let dest : Fin 2 := if inc then 0 else if x = 0 then 1 else 0
    ∃ t b' : Nat, 0 < t ∧ t ≤ 5 * ((body xs x ys).length + 2) ∧
      run m ⟨m.start, marked xs x ys l b⟩ t =
        ⟨.halt dest, marked xs (if inc then x+1 else x-1) ys l b'⟩

end PC2D1.FND05.FieldShifts
