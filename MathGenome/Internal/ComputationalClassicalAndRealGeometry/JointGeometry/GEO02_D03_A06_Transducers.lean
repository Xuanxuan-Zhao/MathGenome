import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BinaryModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Transducers
import Mathlib.Algebra.Polynomial.Eval.Coeff

namespace JointGeometry.Transducers

open Specs.JointGeometry.BinaryModel Specs.JointGeometry.Transducers

private theorem tape_ext {w} {a b : Tape w} (hh : a.head = b.head)
    (hc : a.cell = b.cell) : a = b := by
  cases a; cases b; congr

private theorem write_current {w} (a : Tape w) (d : Move) :
    a.writeMove (a.cell a.head) d = ⟨a.head + d.offset, a.cell⟩ := by
  apply tape_ext (show a.head + d.offset = a.head + d.offset from rfl)
  funext i
  by_cases hi : i = a.head <;> simp [Tape.writeMove, hi]

private theorem stay_current {w} (a : Tape w) :
    a.writeMove (a.cell a.head) .stay = a := by
  rw [write_current]
  cases a
  simp [Move.offset]

private theorem run_add {k} (m : Machine k) (a : m.Cfg) (s t : ℕ) :
    m.run a (s + t) = m.run (m.run a s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (m.step (m.run a (s + t))).getD (m.run a (s + t)) = _
    rw [ih]
    rfl

private theorem tape_untouched {k} (m : Machine k) (a : m.Cfg) (j : Fin k)
    (i : ℤ) (t : ℕ) (hi : (a.tape j).head + t ≤ i) :
    ((m.run a t).tape j).cell i = (a.tape j).cell i := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have bound : ∀ s, ((m.run a s).tape j).head ≤ (a.tape j).head + s := by
      intro s
      induction s with
      | zero => simp [Machine.run]
      | succ s ihs =>
        simp only [Machine.run, Machine.step]
        generalize h : m.instruction (m.run a s) = action
        cases action with
        | halt => simp only [Option.getD_none, Nat.cast_succ]; omega
        | next q write move =>
          have hm : (move j).offset ≤ 1 := by cases move j <;> decide
          simp only [Option.getD_some, Tape.writeMove, Nat.cast_succ]
          omega
    have hn : i ≠ ((m.run a t).tape j).head := by
      have := bound t
      omega
    simp only [Machine.run, Machine.step]
    generalize h : m.instruction (m.run a t) = action
    cases action <;> simp [Tape.writeMove, hn, ih (by omega)]

private theorem bitSymbol_ne_blank {w} (b : Bool) : (bitSymbol b : Symbol w) ≠ 0 := by
  cases b <;> simp [bitSymbol, Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < w + 3)]

theorem outputLength : OutputLength := by
  intro k m x y t h
  by_contra! ht
  let j := Fin.last (k + 1)
  have hj : j.val ≠ 0 := by simp [j]
  have blank : ((m.run (m.initial x) t).tape j).cell (t : ℤ) = 0 := by
    rw [tape_untouched]
    · simp [Machine.initial, show j ≠ 0 from fun h => hj (congrArg Fin.val h)]
    · simp [Machine.initial]
  rw [h.2] at blank
  exact bitSymbol_ne_blank y[t] (by simpa [bitCells, List.getElem?_eq_getElem ht] using blank)

theorem loopTime : LoopTime := by
  intro k input test body bound j r z h
  induction h with
  | done h => exact ⟨1, by simp, .done h⟩
  | next h hi run _ ih =>
    obtain ⟨t, ht, exec⟩ := ih
    exact ⟨_, by rw [Nat.succ_mul]; omega, .next h run exec⟩

/-- Convert an arbitrary finite set of control states to the required initial segment. -/
private noncomputable def stateCode {Q : Type} [Fintype Q] (start : Q) :
    Q ≃ Fin (Fintype.card Q - 1 + 1) :=
  (Fintype.equivFin Q).trans (finCongr (Nat.sub_add_cancel
    (Fintype.card_pos_iff.mpr ⟨start⟩)).symm)

private abbrev Next (k w : ℕ) (Q : Type) :=
  Option (Q × (Fin k → Symbol w) × (Fin k → Move))

private noncomputable abbrev realize {k w : ℕ} {Q : Type} [Fintype Q]
    (start : Q) (f : Q → (Fin k → Symbol w) → Next k w Q) : Machine k :=
  ⟨_, w, stateCode start start, fun q read =>
    match f ((stateCode start).symm q) read with
    | none => .halt true
    | some (state, write, move) => .next (stateCode start state) write move⟩

private noncomputable def cfg {k w : ℕ} {Q : Type} [Fintype Q]
    (start : Q) (q : Q) (ts : Fin k → Tape w) :
    Configuration k (Fintype.card Q - 1) w :=
  ⟨stateCode start q, ts⟩

private theorem realize_step {k w : ℕ} {Q : Type} [Fintype Q]
    {start : Q} {f : Q → (Fin k → Symbol w) → Next k w Q}
    {q q' : Q} {ts : Fin k → Tape w} {write move}
    (h : f q (fun j => (ts j).cell (ts j).head) = some (q', write, move)) :
    (realize start f).step (cfg start q ts) =
      some (cfg start q' (fun j => (ts j).writeMove (write j) (move j))) := by
  simp [Machine.step, Machine.instruction, realize, cfg, h]

private theorem realize_halt {k w : ℕ} {Q : Type} [Fintype Q]
    {start : Q} {f : Q → (Fin k → Symbol w) → Next k w Q}
    {q : Q} {ts : Fin k → Tape w}
    (h : f q (fun j => (ts j).cell (ts j).head) = none) :
    (realize start f).instruction (cfg start q ts) = .halt true := by
  simp [Machine.instruction, realize, cfg, h]

private def blankTape {w} : Tape w := ⟨0, fun _ => 0⟩

private def bitCode {w} : Option Bool → Symbol w
  | none => 0
  | some b => bitSymbol b

private def decodeBit {w} (s : Symbol w) : Option Bool :=
  if s.val = 1 then some false else if s.val = 2 then some true else none

private theorem decode_code {w} (b : Option Bool) : decodeBit (bitCode (w := w) b) = b := by
  rcases b with _ | (_ | _) <;> rfl

private theorem bitCells_code {w} (x : Bits) (i : ℤ) :
    bitCells (work := w) x i = bitCode (if i < 0 then none else x[i.toNat]?) := by
  grind [bitCells, bitCode]

private def layout {α : Type} {k : ℕ} (inp : α) (work : Fin k → α) (out : α) :
    Fin (k + 2) → α :=
  Fin.cases inp (Fin.lastCases out work)

private theorem layout_zero {α : Type} {k : ℕ} (a : α) (b : Fin k → α) (c : α) :
    layout a b c 0 = a := rfl

private theorem layout_work {α : Type} {k : ℕ} (a : α) (b : Fin k → α) (c : α)
    (i : Fin k) : layout a b c i.castSucc.succ = b i := by
  simp only [layout, Fin.cases_succ, Fin.lastCases_castSucc]

private theorem layout_last {α : Type} {k : ℕ} (a : α) (b : Fin k → α) (c : α) :
    layout a b c (Fin.last (k + 1)) = c := by
  change layout a b c (Fin.last k).succ = c
  simp only [layout, Fin.cases_succ, Fin.lastCases_last]

private theorem layout_congr {α β : Type} {k : ℕ}
    (f : α → β → Prop) (a : α) (b : β) (x : Fin k → α) (y : Fin k → β) (c : α) (d : β)
    (hin : f a b) (hw : ∀ i, f (x i) (y i)) (hout : f c d)
    (i : Fin (k + 2)) : f (layout a x c i) (layout b y d i) := by
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i
  · simpa [layout] using hin
  · change f (layout a x c (Fin.last (k + 1))) (layout b y d (Fin.last (k + 1)))
    rw [layout_last, layout_last]
    exact hout
  · simpa [layout] using hw j

/-- A work tape has its head on the stack top, with the blank at the origin
representing an empty stack. A push moves right and then writes its bit. -/
private def pushTape (b : Bool) (t : Tape 0) : Tape 0 :=
  (t.writeMove (t.cell t.head) .right).writeMove (bitSymbol b) .stay

private def stackTape : Bits → Tape 0
  | [] => blankTape
  | b :: bs => pushTape b (stackTape bs)

private theorem stack_head (bs : Bits) : (stackTape bs).head = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [stackTape, pushTape, Tape.writeMove, Move.offset, ih]

private theorem stack_above (bs : Bits) (i : ℤ) (h : (stackTape bs).head < i) :
    (stackTape bs).cell i = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [stackTape, pushTape, write_current]
    have hn : i ≠ (stackTape bs).head + 1 := by simp [stack_head] at h ⊢; omega
    exact (ite_eq_right hn).trans (ih (by simp [stack_head] at h ⊢; omega))

private theorem stack_top (bs : Bits) :
    (stackTape bs).cell (stackTape bs).head = bitCode bs.head? := by
  cases bs with
  | nil => rfl
  | cons b bs => simp [stackTape, pushTape, Tape.writeMove, Move.offset, bitCode]

private theorem stack_pop (b : Bool) (bs : Bits) :
    (stackTape (b :: bs)).writeMove 0 .left = stackTape bs := by
  apply tape_ext
  · simp [Tape.writeMove, stack_head, Move.offset]
  · funext i
    rw [stackTape, pushTape, write_current]
    change (if i = (stackTape bs).head + 1 + 0 then 0
      else if i = (stackTape bs).head + 1 then bitSymbol b else (stackTape bs).cell i) = _
    by_cases hi : i = (stackTape bs).head + 1
    · rw [hi, add_zero, ite_eq_left rfl, stack_above _ _ (by omega)]
    · simp [hi]

private def inputTape (x : Bits) (h : ℤ) : Tape 0 := ⟨h, bitCells x⟩
private def outputTape (xs : Bits) : Tape 0 := ⟨xs.length, bitCells xs⟩

private theorem output_append (xs : Bits) (b : Bool) :
    (outputTape xs).writeMove (bitSymbol b) .right = outputTape (xs ++ [b]) := by
  apply tape_ext
  · simp [outputTape, Tape.writeMove, Move.offset]
  · funext i
    change (if i = (xs.length : ℤ) then bitSymbol b else bitCells xs i) =
      bitCells (xs ++ [b]) i
    split
    · rename_i h; subst i
      simp [bitCells]
    · rename_i h
      by_cases hi : i < 0
      · simp [bitCells, hi]
      have ht : (i.toNat : ℤ) = i := Int.toNat_of_nonneg (by omega)
      by_cases hl : i.toNat < xs.length
      · simp [bitCells, hi, List.getElem?_append_left hl]
      have hs : xs.length + 1 ≤ i.toNat := by omega
      have ha : (xs ++ [b])[i.toNat]? = none :=
        List.getElem?_eq_none (by simpa only [List.length_append, List.length_cons, List.length_nil,
          Nat.zero_add] using hs)
      have hb : xs[i.toNat]? = none := List.getElem?_eq_none (by omega)
      simp [bitCells, hi, ha, hb]

private theorem write_layout {k w : ℕ} (a : Tape w) (b : Fin k → Tape w) (c : Tape w)
    (x : Symbol w) (y : Fin k → Symbol w) (z : Symbol w)
    (u : Move) (v : Fin k → Move) (s : Move) :
    (fun i => (layout a b c i).writeMove (layout x y z i) (layout u v s i)) =
      layout (a.writeMove x u) (fun j => (b j).writeMove (y j) (v j))
        (c.writeMove z s) := by
  funext i
  refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i
  · simp [layout]
  · change (layout a b c (Fin.last (k + 1))).writeMove
      (layout x y z (Fin.last (k + 1))) (layout u v s (Fin.last (k + 1))) = _
    rw [layout_last, layout_last, layout_last]
    exact (layout_last _ _ _).symm
  · simp [layout]

private abbrev StackState (k : ℕ) (Q : Type) :=
  Q ⊕ (Q × (Fin k → Option Bool))

private def stackTapes {k : ℕ} (x : Bits) (r : Registers k) : Fin (k + 2) → Tape 0 :=
  layout (inputTape x r.head) (fun i => stackTape (r.stack i)) (outputTape r.reversed.reverse)

private def stackRead {k : ℕ} (read : Fin (k + 2) → Symbol 0) : View k :=
  (decodeBit (read 0), fun j => decodeBit (read j.castSucc.succ))

private theorem stack_read {k} (x : Bits) (r : Registers k) :
    stackRead (fun i => (stackTapes x r i).cell (stackTapes x r i).head) = r.view x := by
  simp only [stackRead, stackTapes, layout, Fin.cases_zero, Fin.cases_succ,
    Fin.lastCases_castSucc, Registers.view, inputTape, bitCells_code, decode_code,
    stack_top]

private def prepareSymbol (top : Symbol 0) (op : StackChange) : Symbol 0 :=
  match op with
  | .pop => 0
  | _ => top

private def prepareMove (top : Symbol 0) : StackChange → Move
  | .keep => .stay
  | .push _ => .right
  | .pop => if top = 0 then .stay else .left

private def pendingSymbol : StackChange → Option Bool
  | .push b => some b
  | _ => none

private def preparedStack (op : StackChange) (bs : Bits) : Tape 0 :=
  let t := stackTape bs
  t.writeMove (prepareSymbol (t.cell t.head) op) (prepareMove (t.cell t.head) op)

private theorem finish_stack (op : StackChange) (bs : Bits) :
    let t := preparedStack op bs
    t.writeMove ((pendingSymbol op).elim (t.cell t.head) bitSymbol) .stay =
      stackTape (op.apply bs) := by
  cases op with
  | keep =>
    simp [preparedStack, prepareSymbol, prepareMove, pendingSymbol, StackChange.apply, stay_current]
  | push b => rfl
  | pop =>
    cases bs with
    | nil =>
      have h : (stackTape []).cell (stackTape []).head = 0 := rfl
      simp [preparedStack, prepareSymbol, prepareMove, pendingSymbol, StackChange.apply,
        ← h, stay_current]
    | cons b bs =>
      have h := stack_top (b :: bs)
      have hn : (stackTape (b :: bs)).cell (stackTape (b :: bs)).head ≠ 0 := by
        rw [h]
        exact bitSymbol_ne_blank b
      simp [preparedStack, prepareSymbol, prepareMove, pendingSymbol, StackChange.apply,
        hn, stack_pop, stay_current]

private def stackTransition {k : ℕ} {Q : Type} (m : StackMachine k Q) :
    StackState k Q → (Fin (k + 2) → Symbol 0) → Next (k + 2) 0 (StackState k Q)
  | .inl q, read => (m.transition q (stackRead read)).map fun (q', op) =>
      (Sum.inr (q', fun j => pendingSymbol (op.stack j)),
        layout (read 0) (fun j => prepareSymbol (read j.castSucc.succ) (op.stack j))
          (op.emit.elim (read (Fin.last (k + 1))) bitSymbol),
        layout op.input (fun j => prepareMove (read j.castSucc.succ) (op.stack j))
          (op.emit.elim .stay (fun _ => .right)))
  | .inr (q, pending), read =>
      some (Sum.inl q,
        layout (read 0) (fun j => (pending j).elim (read j.castSucc.succ) bitSymbol)
          (read (Fin.last (k + 1))), fun _ => .stay)

private theorem stack_two_steps {k : ℕ} {Q : Type} [Fintype Q] (m : StackMachine k Q)
    (x : Bits) (q q' : Q) (r : Registers k) (op : Edit k)
    (h : m.transition q (r.view x) = some (q', op)) :
    let p := realize (Sum.inl m.start) (stackTransition m)
    p.run (cfg (Sum.inl m.start) (Sum.inl q) (stackTapes x r)) 2 =
      cfg (Sum.inl m.start) (Sum.inl q') (stackTapes x (op.apply r)) := by
  let inp := inputTape x (r.head + op.input.offset)
  let work := fun j => preparedStack (op.stack j) (r.stack j)
  let out := outputTape (op.apply r).reversed.reverse
  let a : StackState k Q := .inl m.start
  have h₁ : (realize a (stackTransition m)).step (cfg a (.inl q) (stackTapes x r)) =
      some (cfg a (.inr (q', fun j => pendingSymbol (op.stack j))) (layout inp work out)) := by
    have ht := realize_step (start := a) (f := stackTransition m)
      (ts := stackTapes x r) (q := .inl q)
      (by simp only [stackTransition, stack_read, h, Option.map_some]; rfl)
    rw [ht]
    apply congrArg some
    apply congrArg (cfg a _)
    simp only [stackTapes, layout_last, layout_zero, layout_work]
    -- Re-express the layout to use the componentwise write lemma.
    change (fun i => (layout (inputTape x r.head) (fun j => stackTape (r.stack j))
      (outputTape r.reversed.reverse) i).writeMove
        (layout ((inputTape x r.head).cell r.head)
          (fun j => prepareSymbol ((stackTape (r.stack j)).cell (stackTape (r.stack j)).head)
            (op.stack j))
          (op.emit.elim ((outputTape r.reversed.reverse).cell (outputTape r.reversed.reverse).head)
            bitSymbol) i)
        (layout op.input
          (fun j => prepareMove ((stackTape (r.stack j)).cell (stackTape (r.stack j)).head)
            (op.stack j))
          (op.emit.elim .stay (fun _ => .right)) i)) = layout inp work out
    rw [write_layout, show ((inputTape x r.head).writeMove ((inputTape x r.head).cell r.head)
      op.input) = inp from write_current _ _]
    congr 1
    cases he : op.emit with
    | none => simp [he, out, Edit.apply, stay_current]
    | some b => simp [he, out, Edit.apply, output_append]
  have h₂ : (realize a (stackTransition m)).step
      (cfg a (.inr (q', fun j => pendingSymbol (op.stack j))) (layout inp work out)) =
      some (cfg a (.inl q') (stackTapes x (op.apply r))) := by
    rw [realize_step (f := stackTransition m) (start := a)
      (q := .inr (q', fun j => pendingSymbol (op.stack j)))
      (ts := layout inp work out) (by rfl)]
    apply congrArg some
    apply congrArg (cfg a _)
    change (fun i => (layout inp work out i).writeMove
      (layout _ _ _ i) .stay) = _
    have hs : (fun _ : Fin (k + 2) => Move.stay) =
        layout .stay (fun _ : Fin k => .stay) .stay := by
      funext i
      exact layout_congr (fun (_ : Unit) b => Move.stay = b) () .stay (fun _ => ()) (fun _ => .stay)
        () .stay rfl (fun _ => rfl) rfl i
    simp only [layout_zero, layout_work, layout_last]
    change (fun i => (layout inp work out i).writeMove (layout (inp.cell inp.head)
      (fun j => (pendingSymbol (op.stack j)).elim ((work j).cell (work j).head) bitSymbol)
      (out.cell out.head) i) .stay) = _
    change (fun i => (layout inp work out i).writeMove _ ((fun _ : Fin (k + 2) => Move.stay) i)) = _
    rw [hs]
    rw [write_layout, stay_current, stay_current]
    apply congrArg (fun w => layout inp w out)
    funext j
    exact finish_stack (op.stack j) (r.stack j)
  change (realize a (stackTransition m)).run (cfg a (.inl q) (stackTapes x r)) 2 = _
  change ((realize a (stackTransition m)).step
    (((realize a (stackTransition m)).step (cfg a (.inl q) (stackTapes x r))).getD
      (cfg a (.inl q) (stackTapes x r)))).getD _ = _
  rw [h₁]
  change ((realize a (stackTransition m)).step
    (cfg a (.inr (q', fun j => pendingSymbol (op.stack j))) (layout inp work out))).getD _ = _
  rw [h₂]
  rfl

theorem simulateStack : SimulateStack := by
  intro k Q inst m
  let a : StackState k Q := .inl m.start
  let p := realize a (stackTransition m)
  refine ⟨p, ?_⟩
  intro x y s h
  have initial : p.initial x = cfg a (.inl m.start) (stackTapes x (Registers.empty k)) := by
    change cfg a a (fun j => ⟨0, if j.val = 0 then bitCells x else fun _ => 0⟩) =
      cfg a a (stackTapes x (Registers.empty k))
    apply congrArg (cfg a a)
    funext i
    refine Fin.cases ?_ (fun i => Fin.lastCases ?_ (fun j => ?_) i) i
    · rfl
    · change (⟨0, if (Fin.last (k + 1)).val = 0 then bitCells x else fun _ => 0⟩ : Tape 0) =
        stackTapes x (Registers.empty k) (Fin.last (k + 1))
      simp only [stackTapes, layout_last]
      change (⟨0, if (Fin.last (k + 1)).val = 0 then bitCells x else fun _ => 0⟩ : Tape 0) =
        outputTape []
      simp only [Fin.val_last, Nat.succ_ne_zero, ite_false, outputTape, List.length_nil, Nat.cast_zero]
      apply congrArg (Tape.mk 0)
      funext j
      by_cases hj : j < 0 <;> simp [bitCells, hj]
    · simp only [stackTapes, layout_work]
      change (⟨0, if j.castSucc.succ.val = 0 then bitCells x else fun _ => 0⟩ : Tape 0) =
        stackTape []
      simp [stackTape, blankTape]
  have run : ∀ t, p.run (p.initial x) (2 * t) =
      cfg a (.inl (m.run x (m.start, Registers.empty k) t).1)
        (stackTapes x (m.run x (m.start, Registers.empty k) t).2) := by
    intro t
    induction t with
    | zero => exact initial
    | succ t ih =>
      rw [Nat.mul_succ, run_add, ih]
      generalize hc : m.run x (m.start, Registers.empty k) t = c at *
      rcases c with ⟨q, r⟩
      cases hs : m.transition q (r.view x) with
      | none =>
        have halted := realize_halt (start := a) (f := stackTransition m)
          (q := .inl q) (ts := stackTapes x r) (by simp [stackTransition, stack_read, hs])
        have step : p.step (cfg a (.inl q) (stackTapes x r)) = none := by
          change (realize a (stackTransition m)).step _ = _
          simp [Machine.step, halted]
        simp only [StackMachine.run, hc, StackMachine.step, hs, Option.map_none, Option.getD_none]
        have step' : p.run (cfg a (.inl q) (stackTapes x r)) 1 =
            cfg a (.inl q) (stackTapes x r) := by
          change (p.step (cfg a (.inl q) (stackTapes x r))).getD
            (cfg a (.inl q) (stackTapes x r)) = _
          rw [step]
          rfl
        change (p.step (p.run _ 1)).getD (p.run _ 1) = _
        rw [step', step]
        rfl
      | some pair =>
        rcases pair with ⟨q', op⟩
        simpa [StackMachine.run, hc, StackMachine.step, hs] using stack_two_steps m x q q' r op hs
  refine ⟨2 * s, le_rfl, ?_, ?_⟩
  · refine ⟨true, ?_⟩
    unfold Machine.haltsAt
    rw [run]
    apply realize_halt
    have ht := h.1
    dsimp [StackMachine.step] at ht
    rw [stackTransition, stack_read]
    cases hm : m.transition _ _ <;> simp_all
  · rw [run]
    change (stackTapes x _ (Fin.last (k + 1))).cell = _
    rw [stackTapes, layout_last]
    exact congrArg bitCells h.2

private abbrev Address {k : ℕ} : Program k → Type
  | .edit _ => Unit
  | .seq p q => Address p ⊕ Address q
  | .branch _ p q => Unit ⊕ (Address p ⊕ Address q)
  | .loop _ p => Unit ⊕ Address p

private noncomputable instance addressFinite {k : ℕ} (p : Program k) : Fintype (Address p) := by
  induction p <;> unfold Address <;> infer_instance

private def entry {k : ℕ} : (p : Program k) → Address p
  | .edit _ => ()
  | .seq p _ => .inl (entry p)
  | .branch _ _ _ | .loop _ _ => .inl ()

private def doNothing {k : ℕ} : Edit k := ⟨fun _ => .keep, .stay, none⟩

@[simp] private theorem idle_edit {k : ℕ} (r : Registers k) :
    (doNothing : Edit k).apply r = r := by
  cases r
  simp [doNothing, Edit.apply, StackChange.apply, Move.offset]

private def compile {k : ℕ} {Q : Type} : (p : Program k) → (Address p → Q) → Q →
    Address p → View k → Option (Q × Edit k)
  | .edit op, _, exit, _, read => some (exit, op read)
  | .seq p q, addr, _, .inl a, read =>
    compile p (addr ∘ Sum.inl) (addr (.inr (entry q))) a read
  | .seq _ q, addr, exit, .inr a, read => compile q (addr ∘ Sum.inr) exit a read
  | .branch test p q, addr, _, .inl _, read =>
    some (addr (.inr (if test read then .inl (entry p) else .inr (entry q))), doNothing)
  | .branch _ p _, addr, exit, .inr (.inl a), read =>
    compile p (addr ∘ Sum.inr ∘ Sum.inl) exit a read
  | .branch _ _ q, addr, exit, .inr (.inr a), read =>
    compile q (addr ∘ Sum.inr ∘ Sum.inr) exit a read
  | .loop test p, addr, exit, .inl _, read =>
    some ((if test read then addr (.inr (entry p)) else exit), doNothing)
  | .loop _ p, addr, _, .inr a, read =>
    compile p (addr ∘ Sum.inr) (addr (.inl ())) a read

private theorem stack_run_add {k : ℕ} {Q : Type} (m : StackMachine k Q)
    (x : Bits) (c : StackMachine.Config k Q) (s t : ℕ) :
    m.run x c (s + t) = m.run x (m.run x c s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (m.step x (m.run x c (s + t))).getD (m.run x c (s + t)) = _
    rw [ih]
    rfl

private theorem compile_correct {k : ℕ} {Q : Type} (m : StackMachine k Q) (x : Bits)
    {p : Program k} {r z : Registers k} {t : ℕ} (h : p.Executes x r z t) :
    ∀ (addr : Address p → Q) (exit : Q),
      (∀ a, m.transition (addr a) = compile p addr exit a) →
      m.run x (addr (entry p), r) t = (exit, z) := by
  induction h with
  | edit op r =>
    intro addr exit hm
    simp only [StackMachine.run, StackMachine.step, entry, hm (), compile, Option.map_some]; rfl
  | seq hp hq ihp ihq =>
    intro addr exit hm
    rw [stack_run_add]
    have hrun := ihp (addr ∘ Sum.inl) (addr (.inr (entry _))) (fun a => hm (.inl a))
    rw [show m.run x (addr (entry (Program.seq _ _)), _) _ = _ from hrun]
    exact ihq (addr ∘ Sum.inr) exit (fun a => hm (.inr a))
  | @yes test p q r s t ht he ih =>
    intro addr exit hm
    rw [stack_run_add]
    have jump : m.run x (addr (.inl ()), r) 1 = (addr (.inr (.inl (entry p))), r) := by
      simp [StackMachine.run, StackMachine.step, hm (.inl ()), compile, ht]
    rw [entry, jump]
    exact ih (addr ∘ Sum.inr ∘ Sum.inl) exit (fun a => hm (.inr (.inl a)))
  | @no test p q r s t ht he ih =>
    intro addr exit hm
    rw [stack_run_add]
    have jump : m.run x (addr (.inl ()), r) 1 = (addr (.inr (.inr (entry q))), r) := by
      simp [StackMachine.run, StackMachine.step, hm (.inl ()), compile, ht]
    rw [entry, jump]
    exact ih (addr ∘ Sum.inr ∘ Sum.inr) exit (fun a => hm (.inr (.inr a)))
  | done ht =>
    intro addr exit hm
    simp only [StackMachine.run, StackMachine.step, entry, hm (.inl ()), compile, ht,
      Bool.false_eq_true, ite_false, Option.map_some, idle_edit]; rfl
  | @next test p r s z i j ht hp hl ihp ihl =>
    intro addr exit hm
    rw [stack_run_add, stack_run_add]
    have jump : m.run x (addr (.inl ()), r) 1 = (addr (.inr (entry p)), r) := by
      simp [StackMachine.run, StackMachine.step, hm (.inl ()), compile, ht]
    rw [entry, jump]
    have hrun := ihp (addr ∘ Sum.inr) (addr (.inl ())) (fun a => hm (.inr a))
    rw [show m.run x (addr (.inr (entry p)), r) i = _ from hrun]
    exact ihl addr exit hm

theorem structuredPrograms : StructuredPrograms := by
  intro k p
  let m : StackMachine k (Address p ⊕ Unit) :=
    ⟨.inl (entry p), Sum.elim (compile p Sum.inl (.inr ())) (fun _ _ => none)⟩
  obtain ⟨M, hM⟩ := simulateStack m
  refine ⟨M, fun x r s h => hM x _ s ?_⟩
  have hr := compile_correct m x h Sum.inl (.inr ()) (fun _ => rfl)
  unfold StackMachine.outputsAt
  change (m.step x (m.run x (Sum.inl (entry p), Registers.empty k) s) = none) ∧ _
  rw [hr]
  exact ⟨rfl, rfl⟩

theorem polynomialPrograms : PolynomialPrograms := by
  intro k p f bound h
  obtain ⟨m, hm⟩ := structuredPrograms p
  refine ⟨k, m, bound + bound, fun x => ?_⟩
  obtain ⟨r, s, hs, hr, he⟩ := h x
  obtain ⟨t, ht, ho⟩ := hm x r s hr
  exact ⟨t, by rw [Polynomial.eval_add]; omega, he ▸ ho⟩

private abbrev joinedWork (u v : ℕ) := max u v + 1

private theorem leftWork (u v : ℕ) : u ≤ joinedWork u v :=
  Nat.le_succ_of_le (Nat.le_max_left u v)

private theorem rightWork (u v : ℕ) : v ≤ joinedWork u v :=
  Nat.le_succ_of_le (Nat.le_max_right u v)

private def liftSymbol {u v : ℕ} (h : u ≤ v) : Symbol u → Symbol v :=
  Fin.castLE (by omega)

private def lowerSymbol (u : ℕ) {v : ℕ} (a : Symbol v) : Symbol u :=
  if h : a.val < u + 3 then ⟨a.val, h⟩ else 0

private theorem lower_lift {u v : ℕ} (h : u ≤ v) (a : Symbol u) :
    lowerSymbol u (liftSymbol h a) = a := by
  simp [liftSymbol, lowerSymbol, a.isLt]

private def liftTape {u v : ℕ} (h : u ≤ v) (a : Tape u) : Tape v :=
  ⟨a.head, liftSymbol h ∘ a.cell⟩

private theorem lift_write {u v : ℕ} (h : u ≤ v) (a : Tape u) (s : Symbol u) (d : Move) :
    (liftTape h a).writeMove (liftSymbol h s) d = liftTape h (a.writeMove s d) := by
  apply tape_ext
  · rfl
  · funext i
    by_cases hi : i = a.head <;> simp [Tape.writeMove, liftTape, hi]

private theorem lift_bitCells {u v : ℕ} (h : u ≤ v) (x : Bits) (i : ℤ) :
    liftSymbol h (bitCells x i) = bitCells x i := by
  rw [bitCells_code, bitCells_code]
  rcases (if i < 0 then none else x[i.toNat]?) with _ | (_ | _) <;> rfl

private def moveCode {v : ℕ} : Move → Symbol (v + 1)
  | .left => 1
  | .right => 2
  | .stay => 3

private def readMove {v : ℕ} (s : Symbol (v + 1)) : Option Move :=
  if s.val = 1 then some .left else if s.val = 2 then some .right
  else if s.val = 3 then some .stay else none

private def opposite : Move → Move
  | .left => .right
  | .right => .left
  | .stay => .stay

private theorem opposite_offset (d : Move) : (opposite d).offset = -d.offset := by
  cases d <;> decide

/-- Log the moves of the first output head to return it to the origin
before the second machine takes over that tape as its input. -/
private def historyTape {v : ℕ} : List Move → Tape (v + 1)
  | [] => blankTape
  | d :: ds => (historyTape ds).writeMove (moveCode d) .right

private def rewindTape {v : ℕ} (ds : List Move) : Tape (v + 1) :=
  ⟨(historyTape (v := v) ds).head - 1, (historyTape ds).cell⟩

private theorem history_blank {v : ℕ} (ds : List Move) (i : ℤ)
    (hi : (historyTape (v := v) ds).head ≤ i) : (historyTape (v := v) ds).cell i = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    have h : (historyTape (v := v) ds).head + 1 ≤ i := hi
    exact (ite_eq_right (by omega)).trans (ih (by omega))

private theorem rewind_read {v : ℕ} (d : Move) (ds : List Move) :
    readMove ((rewindTape (v := v) (d :: ds)).cell (rewindTape (v := v) (d :: ds)).head) =
      some d := by
  have he : (rewindTape (v := v) (d :: ds)).head = (historyTape (v := v) ds).head := by
    simp [rewindTape, historyTape, Tape.writeMove, Move.offset]
  rw [he]
  simp only [rewindTape, historyTape, Tape.writeMove]
  cases d <;> rfl

private theorem rewind_pop {v : ℕ} (d : Move) (ds : List Move) :
    (rewindTape (v := v) (d :: ds)).writeMove 0 .left = rewindTape ds := by
  have he : (rewindTape (v := v) (d :: ds)).head = (historyTape (v := v) ds).head := by
    simp [rewindTape, historyTape, Tape.writeMove, Move.offset]
  apply tape_ext
  · change (rewindTape (v := v) (d :: ds)).head - 1 = _
    rw [he]
    rfl
  · funext i
    change (if i = (rewindTape (v := v) (d :: ds)).head then 0
      else (rewindTape (v := v) (d :: ds)).cell i) = _
    rw [he]
    by_cases hi : i = (historyTape (v := v) ds).head
    · simp only [hi, ite_true, rewindTape]
      exact (history_blank ds _ le_rfl).symm
    · simp [rewindTape, historyTape, Tape.writeMove, hi]

private abbrev DuoState (a b : ℕ) := Fin (a + 1) ⊕ (Unit ⊕ Fin (b + 1))
private abbrev firstState {a b : ℕ} (q : Fin (a + 1)) : DuoState a b := .inl q
private abbrev rewindState {a b : ℕ} : DuoState a b := .inr (.inl ())
private abbrev secondState {a b : ℕ} (q : Fin (b + 1)) : DuoState a b := .inr (.inr q)

private def joinTapes {a b : ℕ} {α : Type} (left : Fin a → α) (middle : α)
    (right : Fin b → α) : Fin (a + (b + 1)) → α :=
  Fin.addCases left (Fin.cases middle right)

private abbrev leftSlot {a b : ℕ} (i : Fin a) : Fin (a + (b + 1)) := i.castAdd _
private abbrev middleSlot (a b : ℕ) : Fin (a + (b + 1)) := (0 : Fin (b + 1)).natAdd a
private abbrev rightSlot {a b : ℕ} (i : Fin b) : Fin (a + (b + 1)) := i.succ.natAdd a

private theorem join_left {a b : ℕ} {α : Type} {f : Fin a → α} {m : α} {g : Fin b → α}
    (i : Fin a) : joinTapes f m g (leftSlot i) = f i := by
  simp [joinTapes]

private theorem join_middle {a b : ℕ} {α : Type} {f : Fin a → α} {m : α} {g : Fin b → α} :
    joinTapes f m g (middleSlot a b) = m := by
  simp [joinTapes]

private theorem join_right {a b : ℕ} {α : Type} {f : Fin a → α} {m : α} {g : Fin b → α}
    (i : Fin b) : joinTapes f m g (rightSlot i) = g i := by
  simp [joinTapes]

private theorem join_write {a b w : ℕ}
    (lt : Fin a → Tape w) (mt : Tape w) (rt : Fin b → Tape w)
    (lw : Fin a → Symbol w) (mw : Symbol w) (rw : Fin b → Symbol w)
    (ld : Fin a → Move) (md : Move) (rd : Fin b → Move) :
    (fun i => (joinTapes lt mt rt i).writeMove (joinTapes lw mw rw i) (joinTapes ld md rd i)) =
      joinTapes (fun j => (lt j).writeMove (lw j) (ld j))
        (mt.writeMove mw md) (fun j => (rt j).writeMove (rw j) (rd j)) := by
  funext i
  refine Fin.addCases ?_ (fun h => Fin.cases ?_ (fun j => ?_) h) i
  · intro j
    simp only [join_left]
  · simp only [join_middle]
  · simp only [join_right]

private def joinedTransition {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2)) :
    DuoState m.states n.states → (Fin (k + 2 + (l + 2)) → Symbol (joinedWork m.work n.work)) →
      Next (k + 2 + (l + 2)) (joinedWork m.work n.work) (DuoState m.states n.states)
  | .inl q, read =>
    let left := fun i => read (leftSlot i)
    let mid := read (middleSlot (k + 2) (l + 1))
    let right := fun i => read (rightSlot i)
    match m.transition q (lowerSymbol m.work ∘ left) with
    | .halt _ => some (rewindState, joinTapes left mid right,
        joinTapes (fun _ => .stay) .left (fun _ => .stay))
    | .next q' write move =>
      some (firstState q', joinTapes (liftSymbol (leftWork m.work n.work) ∘ write)
        (moveCode (move (Fin.last (k + 1)))) right,
        joinTapes move .right (fun _ => .stay))
  | .inr (.inl _), read =>
    let mid := read (middleSlot (k + 2) (l + 1))
    match readMove mid with
    | none => some (secondState n.start, read, fun _ => .stay)
    | some d => some (rewindState,
        joinTapes (fun i => read (leftSlot i)) 0 (fun i => read (rightSlot i)),
        joinTapes (Fin.lastCases (opposite d) (fun _ => .stay)) .left (fun _ => .stay))
  | .inr (.inr q), read =>
    let left := fun i => read (leftSlot i)
    let mid := read (middleSlot (k + 2) (l + 1))
    let right := fun i => read (rightSlot i)
    match n.transition q (Fin.cases
      (lowerSymbol n.work (left (Fin.last (k + 1)))) (lowerSymbol n.work ∘ right)) with
    | .halt _ => none
    | .next q' write move =>
      some (secondState q',
        joinTapes (Fin.lastCases (liftSymbol (rightWork m.work n.work) (write 0)) (left ∘ Fin.castSucc))
          mid (liftSymbol (rightWork m.work n.work) ∘ write ∘ Fin.succ),
        joinTapes (Fin.lastCases (move 0) (fun _ => .stay)) .stay (move ∘ Fin.succ))

private noncomputable abbrev joinedMachine {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2)) :=
  realize (firstState m.start) (joinedTransition m n)

private theorem joined_left_next {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (c : m.Cfg) (q : Fin (m.states + 1)) (write : Fin (k + 2) → Symbol m.work)
    (move : Fin (k + 2) → Move) (ds : List Move)
    (h : m.instruction c = .next q write move) :
    (joinedMachine m n).step (cfg (firstState m.start) (firstState c.state)
      (joinTapes (liftTape (leftWork m.work n.work) ∘ c.tape) (historyTape ds)
        (fun _ : Fin (l + 1) => blankTape))) =
      some (cfg (firstState m.start) (firstState q)
        (joinTapes (fun i => liftTape (leftWork m.work n.work) ((c.tape i).writeMove (write i) (move i)))
          (historyTape (move (Fin.last (k + 1)) :: ds))
          (fun _ : Fin (l + 1) => blankTape))) := by
  let ts := joinTapes (liftTape (leftWork m.work n.work) ∘ c.tape) (historyTape ds)
    (fun _ : Fin (l + 1) => blankTape)
  have ht : (lowerSymbol m.work ∘ fun i => (ts (leftSlot i)).cell (ts (leftSlot i)).head) =
      (fun i => (c.tape i).cell (c.tape i).head) := by
    funext i
    simp [ts, join_left, liftTape, lower_lift]
  have H := realize_step (f := joinedTransition m n) (start := firstState m.start)
    (q := firstState c.state) (ts := ts)
    (by
      simp only [joinedTransition, ht, show m.transition c.state _ = .next q write move from h]
      rfl)
  change (joinedMachine m n).step (cfg (firstState m.start) (firstState c.state) ts) = _
  rw [H]
  apply congrArg some
  apply congrArg (cfg (firstState m.start) (firstState q))
  simp only [ts, join_right, join_write, Function.comp_apply, lift_write, stay_current, historyTape]

private theorem joined_left_halt {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (c : m.Cfg) (answer : Bool) (ds : List Move) (h : m.instruction c = .halt answer) :
    let left := liftTape (leftWork m.work n.work) ∘ c.tape
    (joinedMachine m n).step (cfg (firstState m.start) (firstState c.state)
      (joinTapes left (historyTape ds) (fun _ : Fin (l + 1) => blankTape))) =
      some (cfg (firstState m.start) rewindState
        (joinTapes left (rewindTape ds) (fun _ : Fin (l + 1) => blankTape))) := by
  intro left
  let ts := joinTapes left (historyTape ds) (fun _ : Fin (l + 1) => blankTape)
  have ht : (lowerSymbol m.work ∘ fun i => (ts (leftSlot i)).cell (ts (leftSlot i)).head) =
      (fun i => (c.tape i).cell (c.tape i).head) := by
    funext i
    simp [ts, left, join_left, liftTape, lower_lift]
  have H := realize_step (f := joinedTransition m n) (start := firstState m.start)
    (q := firstState c.state) (ts := ts)
    (by
      simp only [joinedTransition, ht, show m.transition c.state _ = .halt answer from h]
      rfl)
  change (joinedMachine m n).step (cfg (firstState m.start) (firstState c.state) ts) = _
  rw [H]
  apply congrArg some
  apply congrArg (cfg (firstState m.start) rewindState)
  simp only [ts, join_left, join_middle, join_right, join_write, stay_current,
    write_current (historyTape ds) Move.left]
  rfl

private def shiftHead {w : ℕ} (a : Tape w) (i : ℤ) : Tape w := ⟨i, a.cell⟩

private def replaceLast {k : ℕ} {α : Type} (f : Fin (k + 1) → α) (x : α) :
    Fin (k + 1) → α := Fin.lastCases x (f ∘ Fin.castSucc)

private theorem replaceLast_self {k : ℕ} {α : Type} (f : Fin (k + 1) → α) :
    replaceLast f (f (Fin.last k)) = f := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [replaceLast]

private theorem rewind_step {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 2) → Tape (joinedWork m.work n.work)) (d : Move) (ds : List Move) :
    (joinedMachine m n).step (cfg (firstState m.start) rewindState
      (joinTapes left (rewindTape (d :: ds)) (fun _ : Fin (l + 1) => blankTape))) =
      some (cfg (firstState m.start) rewindState
        (joinTapes (replaceLast left (shiftHead (left (Fin.last (k + 1)))
          ((left (Fin.last (k + 1))).head - d.offset))) (rewindTape ds)
          (fun _ : Fin (l + 1) => blankTape))) := by
  let ts := joinTapes left (rewindTape (d :: ds)) (fun _ : Fin (l + 1) => blankTape)
  have H := realize_step (f := joinedTransition m n) (start := firstState m.start)
    (q := rewindState) (ts := ts) (by simp only [joinedTransition, ts, join_middle, rewind_read]; rfl)
  change (joinedMachine m n).step (cfg (firstState m.start) rewindState ts) = _
  rw [H]
  apply congrArg some
  apply congrArg (cfg (firstState m.start) rewindState)
  simp only [ts, join_left, join_right, join_write, stay_current, rewind_pop]
  apply congrArg (fun f => joinTapes f (rewindTape ds) (fun _ : Fin (l + 1) => blankTape))
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [replaceLast, write_current, opposite_offset, shiftHead, sub_eq_add_neg]
  · simp [replaceLast, stay_current]

private def displacement (ds : List Move) : ℤ := (ds.map Move.offset).sum

private theorem rewind_run {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 2) → Tape (joinedWork m.work n.work)) (ds : List Move)
    (h : (left (Fin.last (k + 1))).head = displacement ds) :
    (joinedMachine m n).run (cfg (firstState m.start) rewindState
      (joinTapes left (rewindTape ds) (fun _ : Fin (l + 1) => blankTape))) ds.length =
      cfg (firstState m.start) rewindState
        (joinTapes (replaceLast left (shiftHead (left (Fin.last (k + 1))) 0))
          (rewindTape []) (fun _ : Fin (l + 1) => blankTape)) := by
  induction ds generalizing left with
  | nil =>
    have hh : shiftHead (left (Fin.last (k + 1))) 0 = left (Fin.last (k + 1)) := by
      exact tape_ext h.symm rfl
    simp [Machine.run, hh, replaceLast_self]
  | cons d ds ih =>
    simp only [List.length_cons, Nat.add_comm ds.length 1, run_add]
    have hs := rewind_step m n left d ds
    simp only [Machine.run, hs, Option.getD_some]
    let next := replaceLast left (shiftHead (left (Fin.last (k + 1)))
      ((left (Fin.last (k + 1))).head - d.offset))
    have hn : (next (Fin.last (k + 1))).head = displacement ds := by
      change (replaceLast left _ (Fin.last (k + 1))).head = _
      simp [replaceLast, shiftHead]
      simp only [displacement, List.map_cons, List.sum_cons] at h ⊢
      omega
    change (joinedMachine m n).run (cfg (firstState m.start) rewindState
      (joinTapes next (rewindTape ds) (fun _ : Fin (l + 1) => blankTape))) ds.length = _
    rw [ih next hn]
    apply congrArg (cfg (firstState m.start) rewindState)
    apply congrArg (fun f => joinTapes f (rewindTape []) (fun _ : Fin (l + 1) => blankTape))
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [next, replaceLast, shiftHead]

private def secondTapes {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 1) → Tape (joinedWork m.work n.work)) (b : n.Cfg) :
    Fin (k + 2 + (l + 2)) → Tape (joinedWork m.work n.work) :=
  joinTapes (Fin.lastCases (liftTape (rightWork m.work n.work) (b.tape 0)) left)
    (rewindTape []) (fun j : Fin (l + 1) => liftTape (rightWork m.work n.work) (b.tape j.succ))

private theorem joined_right_read {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 1) → Tape (joinedWork m.work n.work)) (b : n.Cfg) :
    let read := fun i => (secondTapes m n left b i).cell (secondTapes m n left b i).head
    Fin.cases (lowerSymbol n.work (read (leftSlot (Fin.last (k + 1)))))
      (lowerSymbol n.work ∘ fun i => read (rightSlot i)) =
      (fun i => (b.tape i).cell (b.tape i).head) := by
  intro read
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;>
    simp [read, secondTapes, join_left, join_right, liftTape, lower_lift]

private theorem joined_right_next {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 1) → Tape (joinedWork m.work n.work)) (b : n.Cfg)
    (q : Fin (n.states + 1)) (write : Fin (l + 2) → Symbol n.work) (move : Fin (l + 2) → Move)
    (h : n.instruction b = .next q write move) :
    (joinedMachine m n).step (cfg (firstState m.start) (secondState b.state)
      (secondTapes m n left b)) =
      some (cfg (firstState m.start) (secondState q)
        (secondTapes m n left ⟨q, fun j => (b.tape j).writeMove (write j) (move j)⟩)) := by
  have H := realize_step (f := joinedTransition m n) (start := firstState m.start)
    (q := secondState b.state) (ts := secondTapes m n left b)
    (by simp only [joinedTransition, joined_right_read,
      show n.transition b.state _ = .next q write move from h]; rfl)
  rw [H]
  apply congrArg some
  apply congrArg (cfg (firstState m.start) (secondState q))
  simp only [secondTapes, join_left, join_middle, join_write, Function.comp_apply, lift_write, stay_current]
  apply congrArg (fun f => joinTapes f (rewindTape [])
    (fun j : Fin (l + 1) => liftTape (rightWork m.work n.work)
      ((b.tape j.succ).writeMove (write j.succ) (move j.succ))))
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [lift_write, stay_current]

private theorem joined_right_halt {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 1) → Tape (joinedWork m.work n.work)) (b : n.Cfg)
    (ans : Bool) (h : n.instruction b = .halt ans) :
    (joinedMachine m n).instruction (cfg (firstState m.start) (secondState b.state)
      (secondTapes m n left b)) = .halt true := by
  apply realize_halt
  simp only [joinedTransition, joined_right_read,
    show n.transition b.state _ = .halt ans from h]

private theorem actual_step {k : ℕ} {m : Machine k} {a b : m.Cfg}
    (h : m.step a = some b) : m.run a 1 = b := by
  change (m.step a).getD a = b
  rw [h]
  rfl

private theorem run_halted {k : ℕ} {m : Machine k} {a : m.Cfg} {answer : Bool}
    (h : m.instruction a = .halt answer) (t : ℕ) : m.run a t = a := by
  induction t with
  | zero => rfl
  | succ t ih => simp [Machine.run, ih, Machine.step, h]

private theorem joined_initial {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (x : Bits) :
    (joinedMachine m n).initial x = cfg (firstState m.start) (firstState m.start)
      (joinTapes (liftTape (leftWork m.work n.work) ∘ (m.initial x).tape)
        (historyTape []) (fun _ : Fin (l + 1) => blankTape)) := by
  change cfg (firstState m.start) (firstState m.start)
    (fun j => ⟨0, if j.val = 0 then bitCells x else fun _ => 0⟩) = _
  apply congrArg (cfg (firstState m.start) (firstState m.start))
  funext i
  refine Fin.addCases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · intro j
    simp only [join_left, Function.comp_apply, Machine.initial, liftTape, Fin.val_castAdd]
    apply tape_ext
    · rfl
    · funext h
      by_cases hj : j.val = 0
      · simp [hj, lift_bitCells]
      · simp [hj, liftSymbol]
  · simp [join_middle, historyTape, blankTape, Fin.val_natAdd]
  · simp [join_right, blankTape, Fin.val_natAdd]

private theorem joined_left_run {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (x : Bits) (t : ℕ) (ht : ∀ i < t, ¬ ∃ a, m.haltsAt x i a) :
    let c := m.run (m.initial x) t
    ∃ ds : List Move, ds.length = t ∧ (c.tape (Fin.last (k + 1))).head = displacement ds ∧
      (joinedMachine m n).run ((joinedMachine m n).initial x) t =
        cfg (firstState m.start) (firstState c.state)
          (joinTapes (liftTape (leftWork m.work n.work) ∘ c.tape)
            (historyTape ds) (fun _ : Fin (l + 1) => blankTape)) := by
  induction t with
  | zero => exact ⟨[], rfl, rfl, joined_initial m n x⟩
  | succ t ih =>
    obtain ⟨ds, hlen, hd, hr⟩ := ih (fun i hi => ht i (by omega))
    let c := m.run (m.initial x) t
    cases h : m.instruction c with
    | halt ans => exact (ht t (by omega) ⟨ans, h⟩).elim
    | next q write move =>
      have hc : m.run (m.initial x) (t + 1) =
          (⟨q, fun j => (c.tape j).writeMove (write j) (move j)⟩ : m.Cfg) := by
        change (m.step c).getD c = _
        simp [Machine.step, h]
      refine ⟨move (Fin.last (k + 1)) :: ds, by simp [hlen], ?_, ?_⟩
      · rw [hc]
        change (c.tape _).head + _ = _
        rw [show (c.tape (Fin.last (k + 1))).head = displacement ds from hd]
        simp [displacement, add_comm]
      · rw [hc, run_add, hr]
        exact actual_step (joined_left_next m n c q write move ds h)

private theorem joined_enter_right {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 2) → Tape (joinedWork m.work n.work)) (y : Bits)
    (hy : (left (Fin.last (k + 1))).cell = bitCells y) :
    (joinedMachine m n).step (cfg (firstState m.start) rewindState
      (joinTapes (replaceLast left (shiftHead (left (Fin.last (k + 1))) 0))
        (rewindTape []) (fun _ : Fin (l + 1) => blankTape))) =
      some (cfg (firstState m.start) (secondState n.start)
        (secondTapes m n (left ∘ Fin.castSucc) (n.initial y))) := by
  let ts := joinTapes (replaceLast left (shiftHead (left (Fin.last (k + 1))) 0))
    (rewindTape []) (fun _ : Fin (l + 1) => blankTape)
  have H := realize_step (f := joinedTransition m n) (start := firstState m.start)
    (q := rewindState) (ts := ts) (by simp only [joinedTransition, ts, join_middle]; rfl)
  change (joinedMachine m n).step (cfg (firstState m.start) rewindState ts) = _
  rw [H]
  apply congrArg some
  apply congrArg (cfg (firstState m.start) (secondState n.start))
  funext i
  rw [stay_current]
  refine Fin.addCases ?_ (fun j => Fin.cases ?_ (fun a => ?_) j) i
  · intro j
    simp only [ts, secondTapes, join_left]
    refine Fin.lastCases ?_ (fun b => ?_) j
    · simp only [replaceLast, Fin.lastCases_last]
      apply tape_ext
      · rfl
      · funext j
        simp [shiftHead, hy, Machine.initial, liftTape, lift_bitCells]
    · simp [replaceLast]
  · simp only [ts, secondTapes, join_middle]
  · simp [ts, secondTapes, join_right, Machine.initial, liftTape, liftSymbol, blankTape]
    rfl

private theorem joined_right_run {k l : ℕ} (m : Machine (k + 2)) (n : Machine (l + 2))
    (left : Fin (k + 1) → Tape (joinedWork m.work n.work)) (b : n.Cfg) (t : ℕ) :
    (joinedMachine m n).run (cfg (firstState m.start) (secondState b.state)
      (secondTapes m n left b)) t =
      cfg (firstState m.start) (secondState (n.run b t).state) (secondTapes m n left (n.run b t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add, ih]
    let cur := n.run b t
    cases h : n.instruction cur with
    | halt ans =>
      have ht := joined_right_halt m n left cur ans h
      rw [run_halted ht]
      have hcur : n.run b (t + 1) = cur := by
        change (n.step cur).getD cur = _
        simp [Machine.step, h]
      rw [hcur]
    | next q write move =>
      rw [actual_step (joined_right_next m n left cur q write move h)]
      have hcur : n.run b (t + 1) = (⟨q, fun j => (cur.tape j).writeMove (write j) (move j)⟩ : n.Cfg) := by
        change (n.step cur).getD cur = _
        simp [Machine.step, h]
      rw [hcur]

theorem composeMachines : ComposeMachines := by
  classical
  intro k l m n
  let p := joinedMachine m n
  refine ⟨k + 2 + l, p, ?_⟩
  intro x y z s t hm hn
  have existsHalt : ∃ i, ∃ ans, m.haltsAt x i ans := ⟨s, hm.1⟩
  let a := Nat.find existsHalt
  have ha : a ≤ s := Nat.find_min' existsHalt hm.1
  obtain ⟨ans, hh⟩ : ∃ ans, m.haltsAt x a ans := Nat.find_spec existsHalt
  have hearly : ∀ i < a, ¬ ∃ ans, m.haltsAt x i ans := fun i hi => Nat.find_min existsHalt hi
  let c := m.run (m.initial x) a
  have hsame : m.run (m.initial x) s = c := by
    rw [← Nat.add_sub_of_le ha, run_add]
    exact run_halted hh _
  obtain ⟨ds, hlen, hd, hr⟩ := joined_left_run m n x a hearly
  let left := liftTape (leftWork m.work n.work) ∘ c.tape
  have hout : (left (Fin.last (k + 1))).cell = bitCells y := by
    have hy := hm.2
    rw [hsame] at hy
    funext i
    change liftSymbol (leftWork m.work n.work) ((c.tape _).cell i) = _
    rw [hy, lift_bitCells]
  let u := a + 1 + ds.length + 1 + t
  refine ⟨u, by dsimp [u]; omega, ?_⟩
  have hrun : p.run (p.initial x) u =
      cfg (firstState m.start) (secondState (n.run (n.initial y) t).state)
        (secondTapes m n (left ∘ Fin.castSucc) (n.run (n.initial y) t)) := by
    dsimp only [u]
    rw [run_add, run_add, run_add, run_add]
    rw [show p.run (p.initial x) a =
        cfg (firstState m.start) (firstState c.state)
          (joinTapes left (historyTape ds) (fun _ : Fin (l + 1) => blankTape)) from hr,
        actual_step (joined_left_halt m n c ans ds hh),
        rewind_run m n left ds hd, actual_step (joined_enter_right m n left y hout)]
    exact joined_right_run m n (left ∘ Fin.castSucc) (n.initial y) t
  constructor
  · obtain ⟨b, hb⟩ := hn.1
    exact ⟨true, by
      unfold Machine.haltsAt
      rw [hrun]
      exact joined_right_halt m n _ _ b hb⟩
  · rw [hrun]
    have hslot : Fin.last (k + 2 + l + 1) = rightSlot (a := k + 2) (Fin.last l) :=
      Fin.ext rfl
    change (secondTapes m n (left ∘ Fin.castSucc) (n.run (n.initial y) t)
      (Fin.last (k + 2 + l + 1))).cell = _
    rw [hslot]
    simp only [secondTapes, join_right, liftTape]
    have hy := hn.2
    funext i
    change liftSymbol (rightWork m.work n.work) (((n.run (n.initial y) t).tape
      (Fin.last (l + 1))).cell i) = _
    rw [hy, lift_bitCells]

private theorem eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => intro a b h; simpa only [Polynomial.eval_add] using add_le_add (hp h) (hq h)
  | monomial n c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h n)

theorem polyTimeComp : PolyTimeComp := by
  intro f g hf hg
  obtain ⟨k, m, p, hp⟩ := hf
  obtain ⟨l, n, q, hq⟩ := hg
  obtain ⟨j, M, hM⟩ := composeMachines m n
  refine ⟨j, M, p + p + q.comp p + 1 + 1, fun x => ?_⟩
  obtain ⟨s, hs, hm⟩ := hp x
  obtain ⟨t, ht, hn⟩ := hq (f x)
  obtain ⟨u, hu, ho⟩ := hM x (f x) (g (f x)) s t hm hn
  have hle : q.eval (f x).length ≤ q.eval (p.eval x.length) :=
    eval_monotone q ((outputLength m x (f x) s hm).trans hs)
  exact ⟨u, by simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_one]; omega, ho⟩

theorem manyOneTrans : ManyOneTrans := by
  intro L M N hLM hMN
  obtain ⟨f, hf, hL⟩ := hLM
  obtain ⟨g, hg, hM⟩ := hMN
  exact ⟨g ∘ f, polyTimeComp hf hg, fun x => (hL x).trans (hM (f x))⟩

open Function (update)

private theorem registers_ext {k} {r s : Registers k}
    (h₁ : r.head = s.head) (h₂ : r.stack = s.stack) (h₃ : r.reversed = s.reversed) : r = s := by
  cases r; cases s; congr

private theorem nonempty_nil {k} {x : Bits} {r : Registers k} {src : Fin k}
    (h : r.stack src = []) : nonemptyStack src (r.view x) = false := by
  simp [nonemptyStack, Registers.view, h]

private theorem nonempty_cons {k} {x : Bits} {r : Registers k} {src : Fin k} {b : Bool} {bs : Bits}
    (h : r.stack src = b :: bs) : nonemptyStack src (r.view x) = true := by
  simp [nonemptyStack, Registers.view, h]

private theorem push_pop_eq {k} {r : Registers k} {src dst : Fin k} {b : Bool}
    (hne : src ≠ dst) :
    (popPush src dst b).apply r =
      { r with stack := update (update r.stack src (r.stack src).tail) dst (b :: r.stack dst) } := by
  apply registers_ext
  · simp [Edit.apply, popPush, Move.offset]
  · funext j
    by_cases hs : j = src
    · subst j; simp [Edit.apply, popPush, StackChange.apply, Function.update_of_ne hne]
    by_cases hd : j = dst
    · subst j; simp [Edit.apply, popPush, StackChange.apply, hs]
    · simp [Edit.apply, popPush, StackChange.apply, hs, hd, Function.update_of_ne]
  · rfl

private theorem pop_eq {k} (r : Registers k) (src : Fin k) (d : Move) (b : Option Bool) :
    (Edit.mk (fun i => if i = src then .pop else .keep) d b).apply r =
      { head := r.head + d.offset, stack := update r.stack src (r.stack src).tail,
        reversed := b.elim r.reversed (fun bit => bit :: r.reversed) } := by
  apply registers_ext <;> try rfl
  funext j
  by_cases h : j = src
  · subst j; simp [Edit.apply, StackChange.apply]
  · simp [Edit.apply, h, StackChange.apply, Function.update_of_ne]

private theorem scan_transfer_run {k} (x : Bits) {src dst : Fin k} (hne : src ≠ dst)
    (send : Bool) (w : Bits) (r : Registers k) (hw : r.stack src = w) :
    (scanTransfer src dst send).Executes x r
      { head := r.head
        stack := update (update r.stack src []) dst (w.reverse ++ r.stack dst)
        reversed := if send then w.reverse ++ r.reversed else r.reversed }
      (2 * w.length + 1) := by
  induction w generalizing r with
  | nil =>
    have hset : update r.stack src [] = r.stack := Function.update_eq_self_iff.mpr hw.symm
    simp only [List.reverse_nil, List.nil_append, hset, Function.update_eq_self, ite_self]
    exact Program.Executes.done (nonempty_nil hw)
  | cons b bs ih =>
    let s : Registers k :=
      ⟨r.head, update (update r.stack src bs) dst (b :: r.stack dst),
        if send then b :: r.reversed else r.reversed⟩
    have hs : s.stack src = bs := by simp [s, Function.update_of_ne hne]
    let body : Program k := .edit fun v =>
      { popPush src dst ((v.2 src).getD false) with emit := if send then v.2 src else none }
    have step : body.Executes x r s 1 := by
      have run := Program.Executes.edit (input := x)
        (fun v => { popPush src dst ((v.2 src).getD false) with emit := if send then v.2 src else none }) r
      have hstack := congrArg Registers.stack (push_pop_eq (r := r) (b := b) hne)
      have hstep :
          ({ popPush src dst ((r.view x).2 src |>.getD false) with
             emit := if send then (r.view x).2 src else none } : Edit k).apply r = s := by
        apply registers_ext
        · simp [Edit.apply, popPush, Move.offset, s]
        · change ((popPush src dst (((r.view x).2 src).getD false)).apply r).stack = s.stack
          simpa [Registers.view, hw, s] using hstack
        · cases send <;> simp [Edit.apply, Registers.view, hw, s]
      rw [hstep] at run
      exact run
    have hrun := ih s hs
    have he : (⟨s.head, update (update s.stack src []) dst (bs.reverse ++ s.stack dst),
        if send then bs.reverse ++ s.reversed else s.reversed⟩ : Registers k) =
        ⟨r.head, update (update r.stack src []) dst ((b :: bs).reverse ++ r.stack dst),
          if send then (b :: bs).reverse ++ r.reversed else r.reversed⟩ := by
      apply registers_ext
      · rfl
      · funext j
        by_cases hd : j = dst
        · subst j; simp [s, List.reverse_cons, List.append_assoc]
        by_cases hj : j = src
        · subst j; simp [Function.update_of_ne hne]
        · simp [s, Function.update_of_ne, hd, hj]
      · cases send <;> simp [s, List.reverse_cons, List.append_assoc]
    rw [he] at hrun
    have hn : 2 * (b :: bs).length + 1 = 1 + 1 + (2 * bs.length + 1) := by simp; omega
    rw [hn]
    exact .next (nonempty_cons hw) step hrun

private theorem transfer_run {k} (x : Bits) {src dst : Fin k} (hne : src ≠ dst)
    (w : Bits) (r : Registers k) (hw : r.stack src = w) :
    (transferStack src dst).Executes x r
      { r with stack := update (update r.stack src []) dst (w.reverse ++ r.stack dst) }
      (2 * w.length + 1) := by
  exact scan_transfer_run x hne false w r hw

theorem transferStack_correct : TransferStack := by
  intro k x src dst r h
  exact transfer_run x h _ r rfl

private theorem scan_pop_run {k} (x : Bits) (src : Fin k) (d : Move) (send : Bool) (w : Bits)
    (r : Registers k) (hw : r.stack src = w) :
    let body : Program k :=
      .edit fun v => ⟨fun i => if i = src then .pop else .keep, d, if send then v.2 src else none⟩
    (Program.loop (nonemptyStack src) body).Executes x r
      { head := r.head + (w.length : ℤ) * d.offset, stack := update r.stack src [],
        reversed := if send then w.reverse ++ r.reversed else r.reversed } (2 * w.length + 1) := by
  intro body
  induction w generalizing r with
  | nil =>
    have hset : update r.stack src [] = r.stack := Function.update_eq_self_iff.mpr hw.symm
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, List.reverse_nil, List.nil_append,
      ite_self, hset]
    exact Program.Executes.done (nonempty_nil hw)
  | cons b bs ih =>
    let s : Registers k := ⟨r.head + d.offset, update r.stack src bs,
      if send then b :: r.reversed else r.reversed⟩
    have hs : s.stack src = bs := by simp [s]
    have step : body.Executes x r s 1 := by
      have run := Program.Executes.edit (input := x) (fun v : View k =>
        ⟨fun i => if i = src then .pop else .keep, d, if send then v.2 src else none⟩) r
      cases send <;> simpa [body, s, Registers.view, hw, pop_eq] using run
    have he : (⟨s.head + (bs.length : ℤ) * d.offset, update s.stack src [],
        if send then bs.reverse ++ s.reversed else s.reversed⟩ : Registers k) =
        ⟨r.head + ((b :: bs).length : ℤ) * d.offset, update r.stack src [],
          if send then (b :: bs).reverse ++ r.reversed else r.reversed⟩ := by
      apply registers_ext
      · simp [s, add_mul, Int.add_assoc, Int.add_comm]
      · simp [s, Function.update_idem]
      · cases send <;> simp [s, List.reverse_cons, List.append_assoc]
    have hrun := ih s hs
    rw [he] at hrun
    have hn : 2 * (b :: bs).length + 1 = 1 + 1 + (2 * bs.length + 1) := by simp; omega
    rw [hn]
    exact .next (nonempty_cons hw) step hrun

theorem emitStack_correct : EmitStack := by
  intro k x src r
  simpa [emitStack, Move.offset] using scan_pop_run x src .stay true (r.stack src) r rfl

theorem walkInput_correct : WalkInput := by
  intro k x src d r
  simpa [walkInput, scanEdit] using scan_pop_run x src d false (r.stack src) r rfl

theorem copyRecord_correct : CopyRecord := by
  intro k x src scratch r h hs
  let s : Registers k := ⟨r.head, update (update r.stack src []) scratch (r.stack src).reverse,
    (r.stack src).reverse ++ r.reversed⟩
  have h₁ : (scanTransfer src scratch true).Executes x r s (2 * (r.stack src).length + 1) := by
    simpa [s, hs] using scan_transfer_run x h true (r.stack src) r rfl
  have hw : s.stack scratch = (r.stack src).reverse := by simp [s]
  have h₂ := transfer_run x h.symm _ s hw
  have he : ({ s with stack := update (update s.stack scratch []) src (r.stack src ++ s.stack src) } : Registers k) =
      { r with reversed := (r.stack src).reverse ++ r.reversed } := by
    apply registers_ext
    · rfl
    · funext j
      by_cases hj : j = src
      · subst j; simp [s, Function.update_of_ne h]
      by_cases hj' : j = scratch
      · subst j; simp [hs, Function.update_of_ne h.symm]
      · simp [s, Function.update_of_ne, hj, hj']
    · rfl
  simp only [List.reverse_reverse, List.length_reverse] at h₂
  rw [he] at h₂
  have ht : 4 * (r.stack src).length + 2 = (2 * (r.stack src).length + 1) +
      (2 * (r.stack src).length + 1) := by omega
  rw [ht]
  exact .seq h₁ h₂

theorem rankedLoop : RankedLoop := by
  intro k input test body rank inv bound step r hr
  generalize hn : rank r = n
  induction n using Nat.strong_induction_on generalizing r with
  | h n ih =>
    cases htest : test (r.view input) with
    | false =>
      refine ⟨r, 1, hr, htest, by omega, .done htest⟩
    | true =>
      obtain ⟨s, t, hs, hlt, ht, hbody⟩ := step r hr htest
      obtain ⟨z, cost, hz, htestz, hcost, hrun⟩ := ih (rank s) (by omega) s hs rfl
      have hmul : (rank s + 1) * (bound + 1) ≤ n * (bound + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      refine ⟨z, 1 + t + cost, hz, htestz, ?_, .next htest hbody hrun⟩
      rw [Nat.succ_mul] at hmul
      omega

private def scanState {k : ℕ} (r : Registers k) (src dst : Fin k) (a b out : Bits) :
    Registers k := ⟨r.head, update (update r.stack src a) dst b, out⟩

@[simp] private theorem state_src {k} {r : Registers k} {src dst : Fin k} (h : src ≠ dst)
    {a b out : Bits} : (scanState r src dst a b out).stack src = a := by
  simp [scanState, Function.update_of_ne h]

@[simp] private theorem state_dst {k} {r : Registers k} {src dst : Fin k} {a b out : Bits} :
    (scanState r src dst a b out).stack dst = b := by
  simp [scanState]

private theorem discard_run {k} (x : Bits) (r : Registers k) (src dst : Fin k)
    (h : src ≠ dst) (a b out : Bits) :
    (discardTop src).Executes x (scanState r src dst a b out)
      (scanState r src dst a.tail b out) 1 := by
  have step := Program.Executes.edit (input := x)
    (fun _ : View k => ⟨fun j => if j = src then .pop else .keep, .stay, none⟩)
    (scanState r src dst a b out)
  convert step using 1 <;> try rfl
  rw [pop_eq, state_src h]
  apply registers_ext <;> try rfl
  · simp [Move.offset, scanState]
  · funext j
    by_cases hd : j = dst
    · subst j; simp [scanState, Function.update_of_ne h.symm]
    by_cases hs : j = src
    · subst j; simp [scanState, Function.update_of_ne h]
    · simp [scanState, Function.update_of_ne, hd, hs]

private theorem pop_push_run {k} (x : Bits) (r : Registers k) (src dst : Fin k)
    (h : src ≠ dst) (a b out : Bits) (bit : Bool) :
    (Program.edit fun _ => popPush src dst bit).Executes x (scanState r src dst a b out)
      (scanState r src dst a.tail (bit :: b) out) 1 := by
  have step := Program.Executes.edit (input := x) (fun _ => popPush src dst bit)
    (scanState r src dst a b out)
  convert step using 1
  rw [push_pop_eq h, state_src h, state_dst]
  apply registers_ext
  · rfl
  · funext j
    by_cases hd : j = dst
    · subst j; simp [scanState]
    by_cases hs : j = src
    · subst j; simp [scanState, Function.update_of_ne h]
    · simp [scanState, Function.update_of_ne, hd, hs]
  · rfl

private theorem emit_bit_run {k} (x : Bits) (r : Registers k) (b : Bool) :
    (emitBit b).Executes x r {r with reversed := b :: r.reversed} 1 := by
  have step := Program.Executes.edit (input := x) (fun _ : View k =>
    ⟨fun _ => .keep, .stay, some b⟩) r
  simpa [emitBit, scanEdit, Edit.apply, Move.offset, StackChange.apply] using step

private theorem idle_run {k} (x : Bits) (r : Registers k) :
    (scanEdit fun _ => .keep).Executes x r r 1 := by
  have step := Program.Executes.edit (input := x) (fun _ : View k => doNothing) r
  change (Program.edit fun _ => (doNothing : Edit k)).Executes x r r 1
  simpa only [idle_edit] using step

private theorem halve_run {k} (x : Bits) (r : Registers k) (src dst : Fin k) (h : src ≠ dst)
    (n q : ℕ) (out : Bits) :
    (halveUnary src dst).Executes x
      (scanState r src dst (List.replicate n true) (List.replicate q true) out)
      (scanState r src dst [] (List.replicate (q + n / 2) true)
        (if n = 0 then out else n.bodd :: out)) (6 * (n / 2) + 4 * (n % 2) + 1) := by
  induction n using Nat.twoStepInduction generalizing q out with
  | zero =>
    simpa [halveUnary] using
      (Program.Executes.done (input := x) (p := halveBody src dst)
        (nonempty_nil (state_src (r := r) (a := []) (b := List.replicate q true) (out := out) h)))
  | one =>
    have hp := discard_run x r src dst h [true] (List.replicate q true) out
    have ht := nonempty_nil (x := x)
      (state_src (r := r) (a := []) (b := List.replicate q true) (out := out) h)
    have he := emit_bit_run x (scanState r src dst [] (List.replicate q true) out) true
    have hdone := Program.Executes.done (input := x) (p := halveBody src dst)
      (nonempty_nil (state_src (r := r) (a := []) (b := List.replicate q true) (out := true :: out) h))
    exact Program.Executes.next
      (nonempty_cons (state_src (r := r) (a := [true]) (b := List.replicate q true) (out := out) h))
      (.seq hp (.no ht he)) hdone
  | more n ih _ =>
    let as := List.replicate n true
    let bs := List.replicate q true
    let nextOut := if n = 0 then false :: out else out
    have hp := discard_run x r src dst h (true :: true :: as) bs out
    have hpair := pop_push_run x r src dst h (true :: as) bs out true
    have hbranch : (Program.branch (nonemptyStack src) (scanEdit fun _ => .keep) (emitBit false)).Executes x
        (scanState r src dst as (true :: bs) out) (scanState r src dst as (true :: bs) nextOut) 2 := by
      cases n with
      | zero =>
        exact .no (nonempty_nil (state_src h)) (emit_bit_run x _ false)
      | succ n =>
        exact .yes (nonempty_cons (state_src h)) (idle_run x _)
    have hb := Program.Executes.seq hp
      (Program.Executes.yes (q := emitBit true) (nonempty_cons (state_src h))
        (Program.Executes.seq hpair hbranch))
    have hr := ih (q + 1) nextOut
    have hc : q + 1 + n / 2 = q + (n + 2) / 2 := by omega
    have ho : (if n = 0 then nextOut else n.bodd :: nextOut) =
        (if n + 2 = 0 then out else (n + 2).bodd :: out) := by
      by_cases hn : n = 0
      · subst n; rfl
      · simp [nextOut, hn, Nat.bodd_succ]
    rw [hc, ho] at hr
    have ht : 6 * ((n + 2) / 2) + 4 * ((n + 2) % 2) + 1 =
        1 + (1 + (1 + (1 + 2))) + (6 * (n / 2) + 4 * (n % 2) + 1) := by omega
    rw [ht]
    exact Program.Executes.next (nonempty_cons (state_src h)) hb hr

private def payload : Bits → Bits
  | [] => []
  | b :: bs => true :: b :: payload bs

private theorem frame_payload (bs : Bits) : frameBits bs = payload bs ++ [false] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [frameBits, payload, ih]

private theorem quotient_return {k} (x : Bits) (r : Registers k) (src dst : Fin k) (h : src ≠ dst)
    (n : ℕ) (out : Bits) :
    (transferStack dst src).Executes x (scanState r src dst [] (List.replicate n true) out)
      (scanState r src dst (List.replicate n true) [] out) (2 * n + 1) := by
  let s := scanState r src dst [] (List.replicate n true) out
  have run := transfer_run x h.symm _ s (state_dst (r := r) (src := src) (dst := dst))
  have he : ({ s with stack := update (update s.stack dst []) src ((List.replicate n true).reverse ++ s.stack src) } :
      Registers k) =
      scanState r src dst (List.replicate n true) [] out := by
    apply registers_ext <;> try rfl
    simp only [List.reverse_replicate, show s.stack src = [] from state_src h, List.append_nil]
    funext j
    by_cases hd : j = dst
    · subst j; simp [scanState, Function.update_of_ne h.symm]
    by_cases hs : j = src
    · subst j; simp [scanState, Function.update_of_ne h]
    · simp [s, scanState, Function.update_of_ne, hd, hs]
  rw [he] at run
  simpa using run

private theorem binary_loop_run {k} (x : Bits) (r : Registers k) (src dst : Fin k) (h : src ≠ dst)
    (n : ℕ) (out : Bits) :
    ∃ time ≤ 12 * n + 1, (Program.loop (nonemptyStack src) (emitNatBody src dst)).Executes x
      (scanState r src dst (List.replicate n true) [] out)
      (scanState r src dst [] [] ((payload n.bits).reverse ++ out)) time := by
  induction n using Nat.binaryRec' generalizing out with
  | zero =>
    exact ⟨1, by decide, .done (nonempty_nil (state_src h))⟩
  | bit b n hn ih =>
    let m := Nat.bit b n
    have hm : m ≠ 0 := by
      cases b
      · intro hzero
        have hnzero : n = 0 := by simpa [m, Nat.bit] using hzero
        cases hn hnzero
      · simp [m]
    have hhalf : m / 2 = n := by rw [← Nat.div2_val]; exact Nat.div2_bit b n
    have hparity : m.bodd = b := Nat.bodd_bit b n
    have hl : nonemptyStack src ((scanState r src dst (List.replicate m true) [] out).view x) =
        true := by
      cases hm' : m with
      | zero => exact (hm hm').elim
      | succ z => exact nonempty_cons (state_src h)
    have emit := emit_bit_run x (scanState r src dst (List.replicate m true) [] out) true
    have half := halve_run x r src dst h m 0 (true :: out)
    rw [hhalf, ite_eq_right hm, hparity, Nat.zero_add] at half
    have move := quotient_return x r src dst h n (b :: true :: out)
    obtain ⟨t, ht, hloop⟩ := ih (b :: true :: out)
    have hexec := Program.Executes.next hl (Program.Executes.seq emit (Program.Executes.seq half move))
      hloop
    refine ⟨1 + (1 + ((6 * n + 4 * (m % 2) + 1) + (2 * n + 1))) + t, ?_, ?_⟩
    · show 1 + (1 + ((6 * n + 4 * (m % 2) + 1) + (2 * n + 1))) + t ≤ 12 * m + 1
      omega
    · simpa only [m, Nat.bits_append_bit n b hn, payload, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.cons_append, List.nil_append, emitNatBody] using hexec

theorem emitUnaryAsNat_correct : EmitUnaryAsNat := by
  intro k x src dst r n h hs hd
  obtain ⟨t, ht, run⟩ := binary_loop_run x r src dst h n r.reversed
  have init : scanState r src dst (List.replicate n true) [] r.reversed = r := by
    apply registers_ext <;> try rfl
    simp [scanState, ← hs, ← hd, Function.update_eq_self]
  rw [init] at run
  have final := emit_bit_run x (scanState r src dst [] [] ((payload n.bits).reverse ++ r.reversed))
    false
  have compose := Program.Executes.seq run final
  refine ⟨t + 1, by omega, ?_⟩
  have hset : update r.stack dst [] = r.stack := Function.update_eq_self_iff.mpr hd.symm
  simpa only [emitUnaryAsNat, scanState, Function.update_comm h, hset, encodeNat, frame_payload,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.cons_append,
    List.nil_append] using compose

end JointGeometry.Transducers
