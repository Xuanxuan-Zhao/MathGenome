import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.Certificates
import Mathlib.Tactic.DeriveFintype
import Batteries.Tactic.OpenPrivate

/-!
# NP verification of fixed-template constraint satisfaction

The machine decodes the paired bit input and places the designated certificate's
domain indices on an assignment stack, in variable order. A unary scope index
moves that many entries temporarily to a second stack. The machine reads the
next entry and reverses the moves before reading the next scope index.

For a fixed template all residual relation tables are finite-state data.
Reading a value specializes a table at its first coordinate and decrements its
remaining arity. The empty residual tuple gives the final table test, including
for a relation of arity zero.
-/

namespace TopicsUA.CSP

universe u v

namespace CertificateMachine

open Turing.TM2.Stmt

private inductive Stack
  | input | length | reverse | instanceBits | count | assignment | saved | output
  deriving DecidableEq

private instance : Fintype Stack :=
  ⟨{.input, .length, .reverse, .instanceBits, .count, .assignment, .saved, .output},
    by intro k; cases k <;> simp⟩

private abbrev Alphabet (d : Nat) : Stack → Type
  | .assignment | .saved => Fin d
  | _ => Bool

private instance (d : Nat) (k : Stack) : Fintype (Alphabet d k) := by
  cases k <;> unfold Alphabet <;> infer_instance

private structure Tape (d : Nat) where
  input : Word := []
  length : Word := []
  reverse : Word := []
  instanceBits : Word := []
  count : Word := []
  assignment : List (Fin d) := []
  saved : List (Fin d) := []
  output : Word := []

private def Tape.stacks {d : Nat} (s : Tape d) : ∀ k, List (Alphabet d k)
  | .input => s.input
  | .length => s.length
  | .reverse => s.reverse
  | .instanceBits => s.instanceBits
  | .count => s.count
  | .assignment => s.assignment
  | .saved => s.saved
  | .output => s.output

@[simp] private theorem update_input {d : Nat} (s : Tape d) (w : Word) :
    Function.update s.stacks Stack.input w = ({s with input := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_length {d : Nat} (s : Tape d) (w : Word) :
    Function.update s.stacks Stack.length w = ({s with length := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_reverse {d : Nat} (s : Tape d) (w : Word) :
    Function.update s.stacks Stack.reverse w = ({s with reverse := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_instanceBits {d : Nat} (s : Tape d) (w : Word) :
    Function.update s.stacks Stack.instanceBits w = ({s with instanceBits := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_count {d : Nat} (s : Tape d) (w : Word) :
    Function.update s.stacks Stack.count w = ({s with count := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_assignment {d : Nat} (s : Tape d) (w : List (Fin d)) :
    Function.update s.stacks Stack.assignment w = ({s with assignment := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_saved {d : Nat} (s : Tape d) (w : List (Fin d)) :
    Function.update s.stacks Stack.saved w = ({s with saved := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

@[simp] private theorem update_output {d : Nat} (s : Tape d) (w : Word) :
    Function.update s.stacks Stack.output w = ({s with output := w} : Tape d).stacks := by
  funext k
  cases k <;> rfl

private abbrev Table (d n : Nat) := (Fin n → Fin d) → Bool

private inductive Phase (d r A : Nat)
  | prefix | split | restoreInput | header | vars | constraints
  | certificate | domain (i : Fin (d + 1)) | restoreAssignment
  | constraint | symbol (i : Fin (r + 1))
  | tuple (k : Fin (A + 1)) (allow : Table d k.val)
  | index (k : Fin (A + 1)) (allow : Table d k.val)
  | restore (k : Fin (A + 1)) (allow : Table d k.val)
  | done (b : Bool)
  | clean (b : Bool) (k : Fin 8)
  deriving Fintype

private abbrev Register (d : Nat) := Option Bool × Option (Fin d)
private abbrev Stmt (d r A : Nat) := Turing.TM2.Stmt (Alphabet d) (Phase d r A) (Register d)
private abbrev Cfg (d r A : Nat) := Turing.TM2.Cfg (Alphabet d) (Phase d r A) (Register d)

private def jump {d r A : Nat} (p : Phase d r A) : Stmt d r A := goto fun _ => p
private def yes {d : Nat} (v : Register d) : Bool := v.1.getD false

private def takeBit {d r A : Nat} (k : Stack) (h : Alphabet d k = Bool)
    (onTrue onFalse onEmpty : Stmt d r A) : Stmt d r A :=
  pop k (fun v b => (b.map (cast h), v.2))
    (branch (fun v => v.1.isSome) (branch yes onTrue onFalse) onEmpty)

private def takeValue {d r A : Nat} (k : Stack) (h : Alphabet d k = Fin d)
    (present empty : Stmt d r A) : Stmt d r A :=
  pop k (fun v b => (v.1, b.map (cast h)))
    (branch (fun v => v.2.isSome) present empty)

private def takeAny {d r A : Nat} (k : Stack) (present empty : Stmt d r A) : Stmt d r A :=
  pop k (fun v b => (some b.isSome, v.2)) (branch yes present empty)

private def pushBit {d r A : Nat} (k : Stack) (h : Alphabet d k = Bool) (b : Bool)
    (next : Stmt d r A) : Stmt d r A := push k (fun _ => cast h.symm b) next

private def putValue {d r A : Nat} (k : Stack) (h : Alphabet d k = Fin d)
    (f : Register d → Fin d) (next : Stmt d r A) : Stmt d r A :=
  push k (fun v => cast h.symm (f v)) next

private def cleanStack : Fin 8 → Stack
  | 0 => .input
  | 1 => .length
  | 2 => .reverse
  | 3 => .instanceBits
  | 4 => .count
  | 5 => .assignment
  | 6 => .saved
  | _ => .output

private def program {d r A : Nat} (zero : Fin d) (arity : Fin r → Fin (A + 1))
    (allowed : ∀ i, Table d (arity i).val) : Phase d r A → Stmt d r A
  | .prefix =>
    takeBit .input rfl (pushBit .length rfl true (jump .prefix))
      (jump .split) (jump (.done false))
  | .split =>
    takeAny .length
      (takeBit .input rfl (pushBit .reverse rfl true (jump .split))
        (pushBit .reverse rfl false (jump .split)) (jump (.done false)))
      (jump .restoreInput)
  | .restoreInput =>
    takeBit .reverse rfl (pushBit .instanceBits rfl true (jump .restoreInput))
      (pushBit .instanceBits rfl false (jump .restoreInput)) (jump .header)
  | .header => takeBit .instanceBits rfl (jump .vars) (jump (.done false)) (jump (.done false))
  | .vars =>
    takeBit .instanceBits rfl (pushBit .length rfl true (jump .vars))
      (jump .constraints) (jump (.done false))
  | .constraints =>
    takeBit .instanceBits rfl (pushBit .count rfl true (jump .constraints))
      (jump .certificate) (jump (.done false))
  | .certificate =>
    takeAny .length (jump (.domain 0))
      (takeAny .input (jump (.done false)) (jump .restoreAssignment))
  | .domain i =>
    if h : i.val < d then
      takeBit .input rfl (jump (.domain ⟨i.val + 1, by omega⟩))
        (putValue .saved rfl (fun _ => ⟨i.val, h⟩) (jump .certificate)) (jump (.done false))
    else jump (.done false)
  | .restoreAssignment =>
    takeValue .saved rfl (putValue .assignment rfl (fun v => v.2.getD zero) (jump .restoreAssignment))
      (jump .constraint)
  | .constraint =>
    takeAny .count (jump (.symbol 0))
      (takeAny .instanceBits (jump (.done false)) (jump (.done true)))
  | .symbol i =>
    if h : i.val < r then
      let s : Fin r := ⟨i.val, h⟩
      takeBit .instanceBits rfl (jump (.symbol ⟨i.val + 1, by omega⟩))
        (jump (.tuple (arity s) (allowed s))) (jump (.done false))
    else jump (.done false)
  | .tuple k allow =>
    if h : k.val = 0 then
      if allow (fun j => Fin.elim0 (Fin.cast h j)) then jump .constraint else jump (.done false)
    else jump (.index k allow)
  | .index k allow =>
    if h : 0 < k.val then
      let j : Fin (A + 1) := ⟨k.val - 1, by omega⟩
      takeBit .instanceBits rfl
        (takeValue .assignment rfl
          (putValue .saved rfl (fun v => v.2.getD zero) (jump (.index k allow)))
          (jump (.done false)))
        (peek .assignment (fun v x => (v.1, x))
          (branch (fun v => v.2.isSome)
            (goto fun v => .restore j (fun f => allow (fun j' => Fin.cons (α := fun _ => Fin d) (v.2.getD zero) f (Fin.cast (m := (k.val - 1) + 1) (by omega) j'))))
            (jump (.done false))))
        (jump (.done false))
    else jump (.done false)
  | .restore k allow =>
    takeValue .saved rfl
      (putValue .assignment rfl (fun v => v.2.getD zero) (jump (.restore k allow)))
      (jump (.tuple k allow))
  | .done b => jump (.clean b 0)
  | .clean b k =>
    takeAny (cleanStack k) (jump (.clean b k))
      (if h : k.val + 1 < 8 then jump (.clean b ⟨k.val + 1, h⟩)
       else pushBit .output rfl b (load (fun _ => (none, none)) halt))

private def machine {d r A : Nat} (zero : Fin d) (arity : Fin r → Fin (A + 1))
    (allowed : ∀ i, Table d (arity i).val) : Turing.FinTM2 where
  K := Stack
  k₀ := .input
  k₁ := .output
  Γ := Alphabet d
  Λ := Phase d r A
  main := .prefix
  σ := Register d
  initialState := (none, none)
  m := program zero arity allowed


private structure Data (d r A : Nat) where
  zero : Fin d
  arity : Fin r → Fin (A + 1)
  allowed : ∀ i, Table d (arity i).val

variable {d r A : Nat} (M : Data d r A)

private abbrev Data.step := Turing.TM2.step (program M.zero M.arity M.allowed)

private def atPhase (p : Phase d r A) (s : Tape d) (v : Register d) : Cfg d r A :=
  ⟨some p, v, s.stacks⟩

private def Data.Next (p : Phase d r A) (s : Tape d) (q : Phase d r A) (t : Tape d) :=
  ∀ v, ∃ w, M.step (atPhase p s v) = some (atPhase q t w)

private def Data.Run (p : Phase d r A) (s : Tape d) (q : Phase d r A) (t : Tape d) (n : Nat) :=
  ∀ v, ∃ w, Nonempty (StateTransition.EvalsToInTime M.step (atPhase p s v)
    (some (atPhase q t w)) n)

private def Data.Result (p : Phase d r A) (s : Tape d) (b : Bool) (n : Nat) :=
  ∃ t, M.Run p s (.done b) t n

variable {M}

private theorem Data.Next.run {p q : Phase d r A} {s t : Tape d}
    (h : M.Next p s q t) : M.Run p s q t 1 := by
  intro v
  obtain ⟨w, hw⟩ := h v
  exact ⟨w, ⟨⟨⟨1, hw⟩, le_rfl⟩⟩⟩

private theorem Data.Run.trans {p q u : Phase d r A} {s t z : Tape d} {m n : Nat}
    (h : M.Run p s q t m) (h' : M.Run q t u z n) : M.Run p s u z (m + n) := by
  intro v
  obtain ⟨w, ⟨hw⟩⟩ := h v
  obtain ⟨x, ⟨hx⟩⟩ := h' w
  rw [Nat.add_comm]
  exact ⟨x, ⟨StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hw hx⟩⟩

private theorem Data.Run.weaken {p q : Phase d r A} {s t : Tape d} {m n : Nat}
    (h : M.Run p s q t m) (hle : m ≤ n) : M.Run p s q t n := by
  intro v
  obtain ⟨w, ⟨hw⟩⟩ := h v
  exact ⟨w, ⟨⟨hw.toEvalsTo, hw.steps_le_m.trans hle⟩⟩⟩

private theorem Data.Run.next {p q u : Phase d r A} {s t z : Tape d} {m n : Nat}
    (h : M.Next p s q t) (hr : M.Run q t u z m) (hle : 1 + m ≤ n) :
    M.Run p s u z n := (h.run.trans hr).weaken hle

private theorem Data.Run.result {p q : Phase d r A} {s t : Tape d} {m n : Nat} {b : Bool}
    (h : M.Run p s q t m) (h' : M.Result q t b n) : M.Result p s b (m + n) :=
  h'.elim fun z hz => ⟨z, h.trans hz⟩

private theorem Data.Result.weaken {p : Phase d r A} {s : Tape d} {m n : Nat} {b : Bool}
    (h : M.Result p s b m) (hle : m ≤ n) : M.Result p s b n :=
  h.elim fun t ht => ⟨t, ht.weaken hle⟩

private theorem Data.Next.result {p : Phase d r A} {s t : Tape d} {n : Nat} {b : Bool}
    (h : M.Next p s (.done b) t) (hle : 1 ≤ n) : M.Result p s b n :=
  ⟨t, h.run.weaken hle⟩

private theorem Data.Result.next {p q : Phase d r A} {s t : Tape d} {m n : Nat} {b : Bool}
    (h : M.Next p s q t) (hr : M.Result q t b m) (hle : 1 + m ≤ n) : M.Result p s b n :=
  (h.run.result hr).weaken hle

local macro "transition" : tactic =>
  `(tactic| (intro v
             simp [*, Data.step, atPhase, program, jump, takeBit, takeAny, takeValue,
               putValue, pushBit, yes, Tape.stacks, List.head?, List.tail, List.replicate_succ, Option.isSome, Option.map,
               Option.getD, cast_eq, Turing.TM2.stepAux] <;> first | rfl | omega | skip))

open TimeModelSpec (readUnary readIndex readTuple readList readConstraint unary splitPrefix)

open private readUnary_exact readIndex_exact from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.CSP.TimeModel

private theorem readUnary_length {w : Word} {n : Nat} {t : Word}
    (h : readUnary w = some (n, t)) : w.length = n + 1 + t.length := by
  rw [(readUnary_exact).mp h]
  simp [unary]; omega

private theorem readIndex_length {n : Nat} {w : Word} {i : Fin n} {t : Word}
    (h : readIndex n w = some (i, t)) : w.length = i.val + 1 + t.length := by
  rw [(readIndex_exact).mp h]
  simp [unary]; omega

private def readValue {d : Nat} : List (Fin d) → Word → Option (Fin d × Word)
  | v :: _, false :: w => some (v, w)
  | _ :: vs, true :: w => readValue vs w
  | _, _ => none

private theorem readValue_length {as : List (Fin d)} {w t : Word} {v : Fin d}
    (h : readValue as w = some (v, t)) : t.length < w.length := by
  induction as generalizing w with
  | nil => simp [readValue] at h
  | cons a as ih =>
    cases w with
    | nil => simp [readValue] at h
    | cons b w =>
      cases b
      · simp [readValue] at h
        simp [← h.2]
      · have := ih (by simpa [readValue] using h)
        simp only [List.length_cons]
        omega

private theorem restore_run (M : Data d r A) (k : Fin (A + 1)) (allow : Table d k.val)
    (s : Tape d) :
    M.Run (.restore k allow) s (.tuple k allow)
      {s with assignment := s.saved.reverse ++ s.assignment, saved := []} (s.saved.length + 1) := by
  obtain ⟨i, n, rev, x, m, as, bs, o⟩ := s
  induction bs generalizing as with
  | nil =>
    simpa using (Data.Next.run (M := M) (p := .restore k allow) (q := .tuple k allow)
      (s := ⟨i, n, rev, x, m, as, [], o⟩) (t := ⟨i, n, rev, x, m, as, [], o⟩) (by transition))
  | cons b bs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply Data.Run.next (q := .restore k allow)
      (t := ⟨i, n, rev, x, m, b :: as, bs, o⟩)
    · transition
    · exact ih _
    · simp; omega

private theorem index_run (M : Data d r A) (k : Nat) (hk : k + 1 < A + 1)
    (allow : Table d (k + 1)) (s : Tape d) :
    match readValue s.assignment s.instanceBits with
    | none => M.Result (.index ⟨k + 1, hk⟩ allow) s false
        (2 * s.instanceBits.length + s.saved.length + 2)
    | some (a, t) =>
      M.Run (.index ⟨k + 1, hk⟩ allow) s (.tuple ⟨k, by omega⟩ (fun f => allow (Fin.cons a f)))
        {s with instanceBits := t, assignment := s.saved.reverse ++ s.assignment, saved := []}
        (2 * (s.instanceBits.length - t.length) + s.saved.length) := by
  obtain ⟨i, n, rev, x, m, as, bs, o⟩ := s
  induction x generalizing as bs with
  | nil =>
    simp only [readValue]
    exact Data.Next.result (M := M) (p := .index ⟨k + 1, hk⟩ allow)
      (t := ⟨i, n, rev, [], m, as, bs, o⟩) (by transition) (by simp)
  | cons b x ih =>
    cases as with
    | nil =>
      cases b <;>
        exact Data.Next.result (t := ⟨i, n, rev, x, m, [], bs, o⟩) (by transition) (by simp)
    | cons a as =>
      cases b
      · simp only [readValue, List.length_cons, Nat.add_sub_cancel_left]
        apply Data.Run.next
          (q := .restore ⟨k, by omega⟩ (fun f => allow (Fin.cons a f)))
          (t := ⟨i, n, rev, x, m, a :: as, bs, o⟩)
        · transition
        · exact restore_run M _ _ _
        · simp; omega
      · simp only [readValue]
        have hr := ih as (a :: bs)
        cases h : readValue as x with
        | none =>
          simp only [h] at hr
          apply Data.Result.next (q := .index ⟨k + 1, hk⟩ allow)
            (t := ⟨i, n, rev, x, m, as, a :: bs, o⟩)
          · transition
          · exact hr
          · simp; omega
        | some p =>
          obtain ⟨v, t⟩ := p
          simp only [h] at hr
          simp only [List.length_cons]
          apply Data.Run.next (q := .index ⟨k + 1, hk⟩ allow)
            (t := ⟨i, n, rev, x, m, as, a :: bs, o⟩)
          · transition
          · simpa [List.reverse_cons, List.append_assoc] using hr
          · have := readValue_length h
            simp
            omega

private def checkedTuple {d : Nat} (as : List (Fin d)) (k : Nat)
    (allow : Table d k) (w : Word) : Option Word :=
  match readTuple (readValue as) k w with
  | none => none
  | some (a, t) => if allow a then some t else none

private theorem checkedTuple_zero (as : List (Fin d)) (allow : Table d 0) (w : Word) :
    checkedTuple as 0 allow w = if allow Fin.elim0 then some w else none := rfl

private theorem checkedTuple_succ (as : List (Fin d)) (k : Nat)
    (allow : Table d (k + 1)) (w : Word) :
    checkedTuple as (k + 1) allow w =
      match readValue as w with
      | none => none
      | some (a, t) => checkedTuple as k (fun f => allow (Fin.cons a f)) t := by
  unfold checkedTuple
  rw [readTuple]
  cases h : readValue as w with
  | none => rfl
  | some p =>
    obtain ⟨a, t⟩ := p
    cases h' : readTuple (readValue as) k t with
    | none => simp [h']
    | some p => obtain ⟨f, z⟩ := p; simp [h']

private theorem checkedTuple_length {as : List (Fin d)} {k : Nat} {allow : Table d k}
    {w z : Word} (h : checkedTuple as k allow w = some z) : z.length ≤ w.length := by
  induction k generalizing w with
  | zero =>
    rw [checkedTuple_zero] at h
    split at h <;> simp_all
  | succ k ih =>
    rw [checkedTuple_succ] at h
    cases hv : readValue as w with
    | none => simp [hv] at h
    | some p =>
      obtain ⟨a, t⟩ := p
      exact Nat.le_trans (ih (by simpa [hv] using h)) (readValue_length hv).le

private theorem tuple_run (M : Data d r A) (k : Nat) (hk : k < A + 1)
    (allow : Table d k) (s : Tape d) (hs : s.saved = []) :
    match checkedTuple s.assignment k allow s.instanceBits with
    | none => M.Result (.tuple ⟨k, hk⟩ allow) s false (3 * s.instanceBits.length + 3)
    | some t => M.Run (.tuple ⟨k, hk⟩ allow) s .constraint
        {s with instanceBits := t} (3 * (s.instanceBits.length - t.length) + 1) := by
  induction k generalizing s with
  | zero =>
    rw [checkedTuple_zero]
    cases h : allow Fin.elim0
    · simp only [Bool.false_eq_true, ite_false]
      exact Data.Next.result (t := s) (by
        intro v; refine ⟨v, ?_⟩
        simp [Data.step, atPhase, program, jump, h]) (by omega)
    · simp only [ite_true, Nat.sub_self, Nat.mul_zero, Nat.zero_add]
      exact Data.Next.run (by intro v; refine ⟨v, ?_⟩
                              simp [Data.step, atPhase, program, jump, h])
  | succ k ih =>
    have dispatch : M.Next (.tuple ⟨k + 1, hk⟩ allow) s (.index ⟨k + 1, hk⟩ allow) s := by
      intro v; refine ⟨v, ?_⟩
      simp [Data.step, atPhase, program, jump]
    have hi := index_run M k hk allow s
    rw [checkedTuple_succ]
    cases h : readValue s.assignment s.instanceBits with
    | none =>
      simp only [h] at hi
      apply Data.Result.next dispatch hi
      simp [hs]
      omega
    | some p =>
      obtain ⟨a, t⟩ := p
      simp only [h, hs, List.reverse_nil, List.nil_append, List.length_nil, Nat.add_zero] at hi
      have heq : ({s with instanceBits := t, saved := []} : Tape d) =
          {s with instanceBits := t} := by cases s; simp_all
      rw [heq] at hi
      have hr := ih (by omega) (fun f => allow (Fin.cons a f)) {s with instanceBits := t} hs
      have hlt := readValue_length h
      cases h' : checkedTuple s.assignment k (fun f => allow (Fin.cons a f)) t with
      | none =>
        simp only [h'] at hr
        dsimp only
        rw [h']
        refine ((dispatch.run.trans hi).result hr).weaken ?_
        omega
      | some z =>
        simp only [h'] at hr
        dsimp only
        rw [h']
        have hsuf := checkedTuple_length h'
        refine ((dispatch.run.trans hi).trans hr).weaken ?_
        omega


/-- A unary count is transferred to a work stack. The shape records the count already read. -/
private theorem unary_run (M : Data d r A) (p q : Phase d r A) (shape : Nat → Word → Tape d)
    (yesStep : ∀ a w, M.Next p (shape a (true :: w)) p (shape (a + 1) w))
    (noStep : ∀ a w, M.Next p (shape a (false :: w)) q (shape a w))
    (emptyStep : ∀ a, M.Next p (shape a []) (.done false) (shape a []))
    (a : Nat) (w : Word) :
    match readUnary w with
    | none => M.Result p (shape a w) false (w.length + 1)
    | some (n, t) => M.Run p (shape a w) q (shape (a + n) t) (n + 1) := by
  induction w generalizing a with
  | nil => exact Data.Next.result (emptyStep a) (by simp)
  | cons b w ih =>
    cases b
    · simpa [readUnary] using (noStep a w).run
    · have hr := ih (a + 1)
      cases h : readUnary w with
      | none =>
        simp only [readUnary, h, Option.map_none] at hr ⊢
        exact Data.Result.next (yesStep a w) hr (by simp; omega)
      | some pair =>
        obtain ⟨k, t⟩ := pair
        simp only [readUnary, h, Option.map_some] at hr ⊢
        rw [show a + (k + 1) = a + 1 + k by omega]
        exact Data.Run.next (yesStep a w) hr (by omega)

private def readBounded (limit start : Nat) (w : Word) : Option (Fin limit × Word) := do
  let (n, t) ← readUnary w
  if h : start + n < limit then some (⟨start + n, h⟩, t) else none

private theorem readBounded_zero (limit : Nat) (w : Word) :
    readBounded limit 0 w = readIndex limit w := by
  unfold readBounded readIndex
  simp only [Nat.zero_add, pure]

/-- A bounded unary index is stored in the finite control. -/
private theorem bounded_run (M : Data d r A) (limit : Nat)
    (p : Fin (limit + 1) → Phase d r A) (q : Fin limit → Phase d r A)
    (shape : Word → Tape d) (finish : Fin limit → Word → Tape d)
    (yesStep : ∀ (a : Fin (limit + 1)) (h : a.val < limit) w,
      M.Next (p a) (shape (true :: w)) (p ⟨a.val + 1, by omega⟩) (shape w))
    (noStep : ∀ (a : Fin (limit + 1)) (h : a.val < limit) w,
      M.Next (p a) (shape (false :: w)) (q ⟨a.val, h⟩) (finish ⟨a.val, h⟩ w))
    (emptyStep : ∀ a, M.Next (p a) (shape []) (.done false) (shape []))
    (overflow : ∀ (a : Fin (limit + 1)), limit ≤ a.val →
      ∀ w, M.Next (p a) (shape w) (.done false) (shape w))
    (a : Fin (limit + 1)) (w : Word) :
    match readBounded limit a.val w with
    | none => M.Result (p a) (shape w) false (w.length + 1)
    | some (i, t) => M.Run (p a) (shape w) (q i) (finish i t) (w.length - t.length) := by
  induction w generalizing a with
  | nil => exact Data.Next.result (emptyStep a) (by simp)
  | cons b w ih =>
    by_cases ha : a.val < limit
    · cases b
      · simpa [readBounded, readUnary, ha, Option.bind, Nat.add_sub_cancel_left] using
          (noStep a ha w).run
      · let a' : Fin (limit + 1) := ⟨a.val + 1, by omega⟩
        have heq : readBounded limit a.val (true :: w) = readBounded limit a'.val w := by
          cases h : readUnary w with
          | none => simp [readBounded, readUnary, h, Option.bind]
          | some pair =>
            obtain ⟨k, t⟩ := pair
            simp [readBounded, readUnary, h, Option.bind, a', Nat.add_left_comm, Nat.add_comm]
        rw [heq]
        have hr := ih a'
        cases h : readBounded limit a'.val w with
        | none =>
          simp only [h] at hr
          exact Data.Result.next (yesStep a ha w) hr (by simp; omega)
        | some pair =>
          obtain ⟨k, t⟩ := pair
          simp only [h] at hr
          have hlen : t.length ≤ w.length := by
            cases hw : readUnary w with
            | none => simp [readBounded, hw, Option.bind] at h
            | some pair =>
              obtain ⟨j, z⟩ := pair
              by_cases hh : a'.val + j < limit
              · simp [readBounded, hw, Option.bind, hh] at h
                rw [← h.2]
                have := readUnary_length hw
                omega
              · simp [readBounded, hw, Option.bind, hh] at h
          exact Data.Run.next (yesStep a ha w) hr (by simp; omega)
    · have heq : readBounded limit a.val (b :: w) = none := by
        cases h : readUnary (b :: w) with
        | none => simp [readBounded, h, Option.bind]
        | some pair =>
          obtain ⟨k, t⟩ := pair
          have hh : ¬ a.val + k < limit := by omega
          simp [readBounded, h, Option.bind, hh]
      rw [heq]
      exact Data.Next.result (overflow a (by omega) _) (by simp)

private theorem symbol_run (M : Data d r A) (s : Tape d) :
    match readIndex r s.instanceBits with
    | none => M.Result (.symbol 0) s false (s.instanceBits.length + 1)
    | some (i, t) => M.Run (.symbol 0) s (.tuple (M.arity i) (M.allowed i))
        {s with instanceBits := t} (s.instanceBits.length - t.length) := by
  have hr := bounded_run M r Phase.symbol (fun i => .tuple (M.arity i) (M.allowed i))
    (fun w => {s with instanceBits := w}) (fun _ w => {s with instanceBits := w})
    (by intro a h w; transition)
    (by intro a h w; transition)
    (by intro a; by_cases h : a.val < r <;> transition)
    (by
      intro a h w
      have hh : ¬ a.val < r := by omega
      transition)
    0 s.instanceBits
  rw [show (0 : Fin (_ + 1)).val = 0 from rfl, readBounded_zero] at hr
  split <;> rename_i heq <;> simpa [heq] using hr

private theorem domain_run (M : Data d r A) (s : Tape d) :
    match readIndex d s.input with
    | none => M.Result (.domain 0) s false (s.input.length + 1)
    | some (j, t) => M.Run (.domain 0) s .certificate {s with input := t, saved := j :: s.saved}
        (s.input.length - t.length) := by
  have hr := bounded_run M d Phase.domain (fun _ => .certificate)
    (fun w => {s with input := w}) (fun j w => {s with input := w, saved := j :: s.saved})
    (by intro a h w; transition)
    (by intro a h w; transition)
    (by intro a; by_cases h : a.val < d <;> transition)
    (by
      intro a h w
      have hh : ¬ a.val < d := by omega
      transition)
    0 s.input
  rw [show (0 : Fin (_ + 1)).val = 0 from rfl, readBounded_zero] at hr
  split <;> rename_i heq <;> simpa [heq] using hr

/-- Consume exactly the listed constraints, returning false for any invalid occurrence. -/
private def checkConstraints (M : Data d r A) (as : List (Fin d)) : Nat → Word → Bool
  | 0, w => w.isEmpty
  | m + 1, w =>
    match readIndex r w with
    | none => false
    | some (i, t) =>
      match checkedTuple as (M.arity i).val (M.allowed i) t with
      | none => false
      | some z => checkConstraints M as m z

private theorem constraints_run (M : Data d r A) (s : Tape d) (m : Nat)
    (hm : s.count = List.replicate m true) (hs : s.saved = []) :
    M.Result .constraint s (checkConstraints M s.assignment m s.instanceBits)
      (3 * s.instanceBits.length + 4 * m + 1) := by
  induction m generalizing s with
  | zero =>
    cases hw : s.instanceBits with
    | nil =>
      simpa [checkConstraints, hw] using
        (Data.Next.result (s := s) (t := s) (b := true) (n := 1)
          (by transition; funext k; cases k <;> simp_all [Tape.stacks])
          (by omega) : M.Result .constraint s true 1)
    | cons b w =>
      simp only [checkConstraints, List.isEmpty_cons]
      exact Data.Next.result (t := {s with instanceBits := w}) (by transition) (by omega)
  | succ m ih =>
    let s' : Tape d := {s with count := List.replicate m true}
    have start : M.Next .constraint s (.symbol 0) s' := by
      have hmc : s.count = true :: List.replicate m true := hm
      unfold s'
      transition
    have hr := symbol_run M s'
    simp only [s', checkConstraints] at hr ⊢
    cases hi : readIndex r s.instanceBits with
    | none =>
      simp only [hi] at hr
      exact Data.Result.next start hr (by omega)
    | some pair =>
      obtain ⟨i, t⟩ := pair
      simp only [hi] at hr
      have hlen := readIndex_length hi
      let s'' : Tape d := {s' with instanceBits := t}
      have ht := tuple_run M (M.arity i).val (M.arity i).isLt (M.allowed i) s'' hs
      simp only [s'', s'] at ht
      cases hc : checkedTuple s.assignment (M.arity i).val (M.allowed i) t with
      | none =>
        simp only [hc] at ht
        dsimp only
        rw [hc]
        refine ((start.run.trans hr).result ht).weaken ?_
        omega
      | some z =>
        have hlen' := checkedTuple_length hc
        simp only [hc] at ht
        dsimp only
        rw [hc]
        have hrest := ih {s' with instanceBits := z} rfl hs
        simp only [s'] at hrest
        refine (((start.run.trans hr).trans ht).result hrest).weaken ?_
        omega


private theorem restoreAssignment_run (M : Data d r A) (s : Tape d) :
    M.Run .restoreAssignment s .constraint
      {s with assignment := s.saved.reverse ++ s.assignment, saved := []} (s.saved.length + 1) := by
  obtain ⟨i, n, rev, x, m, as, bs, o⟩ := s
  induction bs generalizing as with
  | nil => exact Data.Next.run (by transition)
  | cons b bs ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply Data.Run.next (q := .restoreAssignment) (t := ⟨i, n, rev, x, m, b :: as, bs, o⟩)
    · transition
    · exact ih _
    · simp; omega

private def readCertificate (d : Nat) : Nat → Word → Option (List (Fin d))
  | 0, [] => some []
  | 0, _ :: _ => none
  | n + 1, w => do
    let (a, t) ← readIndex d w
    let as ← readCertificate d n t
    pure (a :: as)

private theorem readCertificate_exact {d n : Nat} {w : Word} {as : List (Fin d)} :
    readCertificate d n w = some as ↔
      as.length = n ∧ w = as.flatMap (fun a => unary a.val) := by
  constructor
  · intro h
    induction n generalizing w as with
    | zero =>
      cases w <;> simp [readCertificate] at h
      subst as
      simp
    | succ n ih =>
      cases hi : readIndex d w with
      | none => simp [readCertificate, hi] at h
      | some pair =>
        obtain ⟨a, t⟩ := pair
        cases hc : readCertificate d n t with
        | none => simp [readCertificate, hi, hc] at h
        | some bs =>
          have heq : a :: bs = as := by simpa [readCertificate, hi, hc] using h
          subst as
          have ⟨hl, ht⟩ := ih hc
          simp [hl, (readIndex_exact).mp hi, ht]
  · rintro ⟨hl, rfl⟩
    subst n
    induction as with
    | nil => rfl
    | cons a as ih =>
      have hi : readIndex d (unary a.val ++ as.flatMap (fun b => unary b.val)) =
          some (a, as.flatMap fun b => unary b.val) := (readIndex_exact).mpr rfl
      simp [readCertificate, hi, ih]

private theorem certificate_run (M : Data d r A) (s : Tape d) (n : Nat)
    (hn : s.length = List.replicate n true) :
    match readCertificate d n s.input with
    | none => M.Result .certificate s false (s.input.length + 2 * n + s.saved.length + 2)
    | some as => M.Run .certificate s .constraint
      {s with input := [], length := [], assignment := s.saved.reverse ++ as ++ s.assignment, saved := []} (s.input.length + 2 * n + s.saved.length + 2) := by
  induction n generalizing s with
  | zero =>
    cases hi : s.input with
    | nil =>
      have hrun := restoreAssignment_run M s
      simp only [readCertificate, List.length_nil, Nat.mul_zero, Nat.zero_add, List.append_nil]
      have heq : ({s with input := [], length := []} : Tape d) = s := by
        cases s; simp_all
      have hstart : M.Next .certificate s .restoreAssignment s := by transition
      rw [← heq] at hrun
      have heq' : ({s with input := [], length := [], assignment := s.saved.reverse ++ s.assignment, saved := []} : Tape d) =
          {s with assignment := s.saved.reverse ++ s.assignment, saved := []} := by
        cases s; simp_all
      rw [heq']
      exact Data.Run.next hstart (restoreAssignment_run M s) (by omega)
    | cons b w =>
      simp only [readCertificate]
      exact Data.Next.result (t := {s with input := w}) (by transition) (by omega)
  | succ n ih =>
    let s' : Tape d := {s with length := List.replicate n true}
    have hstart : M.Next .certificate s (.domain 0) s' := by
      have hnc : s.length = true :: List.replicate n true := hn
      unfold s'
      transition
    have hread := domain_run M s'
    simp only [s'] at hread
    cases hi : readIndex d s.input with
    | none =>
      simp [readCertificate, hi] at hread ⊢
      exact Data.Result.next hstart hread (by omega)
    | some pair =>
      obtain ⟨a, t⟩ := pair
      simp only [hi] at hread
      have hlen := readIndex_length hi
      let s'' : Tape d := {s' with input := t, saved := a :: s.saved}
      have hr := ih s'' rfl
      simp only [s'', s', List.length_cons] at hr
      cases hc : readCertificate d n t with
      | none =>
        simp [readCertificate, hi, hc] at hr ⊢
        exact ((hstart.run.trans hread).result hr).weaken (by omega)
      | some as =>
        simp [readCertificate, hi, hc, List.reverse_cons, List.append_assoc] at hr ⊢
        exact ((hstart.run.trans hread).trans hr).weaken (by omega)

private def checkBody (M : Data d r A) (x c : Word) : Bool :=
  match x with
  | true :: w =>
    match readUnary w with
    | none => false
    | some (n, t) =>
      match readUnary t with
      | none => false
      | some (m, z) =>
        match readCertificate d n c with
        | none => false
        | some as => checkConstraints M as m z
  | _ => false

private theorem body_run (M : Data d r A) (x c : Word) :
    M.Result .header {input := c, instanceBits := x} (checkBody M x c)
      (6 * x.length + c.length + 6) := by
  cases x with
  | nil => simp only [checkBody]; exact Data.Next.result (t := {input := c}) (by transition) (by simp)
  | cons b w =>
    cases b
    · simp only [checkBody]
      exact Data.Next.result (t := {input := c, instanceBits := w}) (by transition) (by omega)
    · let sh (n : Nat) (w : Word) : Tape d :=
        {input := c, length := List.replicate n true, instanceBits := w}
      have start : M.Next .header {input := c, instanceBits := true :: w} .vars (sh 0 w) := by
        unfold sh
        transition
      have hvars := unary_run M .vars .constraints sh
        (by intro a w; unfold sh; transition)
        (by intro a w; unfold sh; transition)
        (by intro a; unfold sh; transition) 0 w
      change M.Result .header _ (checkBody M (true :: w) c) _
      cases hv : readUnary w with
      | none =>
        simp only [hv, checkBody] at hvars ⊢
        exact Data.Result.next start hvars (by simp; omega)
      | some pair =>
        obtain ⟨n, t⟩ := pair
        simp only [hv, Nat.zero_add] at hvars
        have hlen := readUnary_length hv
        let sc (m : Nat) (w : Word) : Tape d := {sh n w with count := List.replicate m true}
        have hcounts := unary_run M .constraints .certificate sc
          (by intro a w; unfold sc sh; transition)
          (by intro a w; unfold sc sh; transition)
          (by intro a; unfold sc sh; transition) 0 t
        cases ht : readUnary t with
        | none =>
          simp only [ht, hv, checkBody] at hcounts ⊢
          exact ((start.run.trans hvars).result hcounts).weaken (by simp; omega)
        | some pair =>
          obtain ⟨m, z⟩ := pair
          have hlen' := readUnary_length ht
          simp only [ht, Nat.zero_add] at hcounts
          have hcert := certificate_run M (sc m z) n rfl
          simp only [sc, sh, List.length_nil, Nat.add_zero] at hcert
          simp only [checkBody, hv, ht]
          cases hc : readCertificate d n c with
          | none =>
            simp only [hc] at hcert
            exact (((start.run.trans hvars).trans hcounts).result hcert).weaken (by simp; omega)
          | some as =>
            simp only [hc, List.reverse_nil, List.nil_append, List.append_nil] at hcert
            have hr := constraints_run M {instanceBits := z, count := List.replicate m true, assignment := as} m rfl rfl
            exact ((((start.run.trans hvars).trans hcounts).trans hcert).result hr).weaken
              (by simp; omega)


private theorem restoreInput_run (M : Data d r A) (s : Tape d) :
    M.Run .restoreInput s .header
      {s with instanceBits := s.reverse.reverse ++ s.instanceBits, reverse := []} (s.reverse.length + 1) := by
  obtain ⟨i, n, rev, x, m, as, bs, o⟩ := s
  induction rev generalizing x with
  | nil => exact Data.Next.run (by transition)
  | cons b rev ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
    apply Data.Run.next (q := .restoreInput) (t := ⟨i, n, rev, b :: x, m, as, bs, o⟩)
    · cases b <;> transition
    · exact ih _
    · simp; omega

private theorem splitPrefix_length {n : Nat} {w x c : Word} (h : splitPrefix n w = some (x,c)) :
    x.length = n ∧ w = x ++ c := by
  induction n generalizing w x with
  | zero =>
    simp [splitPrefix] at h
    simp [← h.1, h.2]
  | succ n ih =>
    cases w with
    | nil => simp [splitPrefix] at h
    | cons b w =>
      cases hp : splitPrefix n w with
      | none => simp [splitPrefix, hp] at h
      | some pair =>
        obtain ⟨p, t⟩ := pair
        simp [splitPrefix, hp] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hl, hw⟩ := ih hp
        simp [hl, hw]

private theorem split_run (M : Data d r A) (s : Tape d) (n : Nat)
    (hn : s.length = List.replicate n true) :
    match splitPrefix n s.input with
    | none => M.Result .split s false (s.input.length + 1)
    | some (x, c) => M.Run .split s .header
      {s with input := c, length := [], reverse := [], instanceBits := s.reverse.reverse ++ x ++ s.instanceBits} (2*n + s.reverse.length + 2) := by
  induction n generalizing s with
  | zero =>
    simp only [splitPrefix, Nat.mul_zero, Nat.zero_add, List.append_nil]
    have heq : ({s with length := []} : Tape d) = s := by cases s; simp_all
    have hstart : M.Next .split s .restoreInput s := by transition
    have hr := restoreInput_run M s
    have ht : ({s with input := s.input, length := [], reverse := [], instanceBits := s.reverse.reverse ++ s.instanceBits} : Tape d) =
        {s with reverse := [], instanceBits := s.reverse.reverse ++ s.instanceBits} := by
      cases s; simp_all
    rw [ht]
    exact Data.Run.next hstart hr (by omega)
  | succ n ih =>
    have hnc : s.length = true :: List.replicate n true := hn
    cases hi : s.input with
    | nil =>
      simp only [splitPrefix]
      exact Data.Next.result (t := {s with length := List.replicate n true}) (by transition) (by simp)
    | cons b w =>
      let t : Tape d := {s with input := w, length := List.replicate n true, reverse := b :: s.reverse}
      have hstart : M.Next .split s .split t := by cases b <;> unfold t <;> transition
      have hr := ih t rfl
      simp only [t, List.length_cons] at hr
      cases hp : splitPrefix n w with
      | none =>
        simp [splitPrefix, hp] at hr ⊢
        exact Data.Result.next hstart hr (by omega)
      | some pair =>
        obtain ⟨x, c⟩ := pair
        simp [splitPrefix, hp, List.reverse_cons, List.append_assoc] at hr ⊢
        exact Data.Run.next hstart hr (by omega)

private def verifyWord (M : Data d r A) (w : Word) : Bool :=
  match unpairWords w with
  | none => false
  | some (x, c) => checkBody M x c

private theorem verify_run (M : Data d r A) (w : Word) :
    M.Result .prefix {input := w} (verifyWord M w) (10 * w.length + 10) := by
  let sh (n : Nat) (w : Word) : Tape d := {input := w, length := List.replicate n true}
  have hp := unary_run M .prefix .split sh
    (by intro a w; unfold sh; transition)
    (by intro a w; unfold sh; transition)
    (by intro a; unfold sh; transition) 0 w
  cases hu : readUnary w with
  | none =>
    simp only [hu] at hp
    have hout : unpairWords w = none := by simp [unpairWords, TimeModelSpec.unpairWords, hu, Option.bind]
    simp only [verifyWord, hout]
    exact hp.weaken (by omega)
  | some pair =>
    obtain ⟨n, t⟩ := pair
    have hlen := readUnary_length hu
    simp only [hu, Nat.zero_add] at hp
    have hs := split_run M (sh n t) n rfl
    simp only [sh, List.length_nil, Nat.add_zero] at hs
    have hout : unpairWords w = splitPrefix n t := by
      simp [unpairWords, TimeModelSpec.unpairWords, hu, Option.bind]
    rw [verifyWord, hout]
    cases hsp : splitPrefix n t with
    | none =>
      simp only [hsp] at hs
      exact (hp.result hs).weaken (by omega)
    | some pair =>
      obtain ⟨x, c⟩ := pair
      have ⟨hx, ht⟩ := splitPrefix_length hsp
      have hlen' : t.length = x.length + c.length := by simp [ht]
      simp only [hsp, List.reverse_nil, List.nil_append, List.append_nil] at hs
      exact ((hp.trans hs).result (body_run M x c)).weaken (by omega)


private def pushes : Stmt d r A → Nat
  | .push _ _ next => pushes next + 1
  | .peek _ _ next | .pop _ _ next | .load _ next => pushes next
  | .branch _ a b => pushes a + pushes b
  | .goto _ | .halt => 0

private theorem stepAux_space (p : Stmt d r A) (v : Register d)
    (s : ∀ k, List (Alphabet d k)) (k : Stack) :
    ((Turing.TM2.stepAux p v s).stk k).length ≤ (s k).length + pushes p := by
  induction p generalizing v s with
  | push j f p ih =>
    simp only [pushes, Turing.TM2.stepAux.eq_1]
    have h := ih v (Function.update s j (f v :: s j))
    by_cases hj : k = j
    · subst k
      simp at h
      omega
    · rw [Function.update_of_ne hj] at h
      omega
  | peek j f p ih => exact ih _ _
  | pop j f p ih =>
    simp only [pushes, Turing.TM2.stepAux.eq_3]
    have h := ih (f v (s j).head?) (Function.update s j (s j).tail)
    by_cases hj : k = j
    · subst k
      simp [List.length_tail] at h
      omega
    · simpa [Function.update_of_ne hj] using h
  | load f p ih => exact ih _ _
  | branch f p q ihp ihq =>
    simp only [pushes, Turing.TM2.stepAux.eq_5]
    cases h : f v
    · have := ihq v s
      simp only [Bool.cond_false]
      omega
    · have := ihp v s
      simp only [Bool.cond_true]
      omega
  | goto _ => simp [pushes]
  | halt => simp [pushes]

private def Data.space (M : Data d r A) : Nat :=
  Finset.univ.sup (fun l => pushes (program M.zero M.arity M.allowed l))

private theorem step_space (M : Data d r A) {x y : Cfg d r A} (h : M.step x = some y)
    (k : Stack) : (y.stk k).length ≤ (x.stk k).length + M.space := by
  obtain ⟨l, v, s⟩ := x
  cases l with
  | none => simp [Data.step] at h
  | some p =>
    have heq : Turing.TM2.stepAux (program M.zero M.arity M.allowed p) v s = y := by
      simpa [Data.step] using h
    subst y
    exact (stepAux_space _ _ _ _).trans (Nat.add_le_add_left (Finset.le_sup
      (f := fun l => pushes (program M.zero M.arity M.allowed l)) (Finset.mem_univ p)) _)

private theorem run_space (M : Data d r A) (n : Nat) {x y : Cfg d r A}
    (h : (flip Option.bind M.step)^[n] (some x) = some y) (k : Stack) :
    (y.stk k).length ≤ (x.stk k).length + M.space * n := by
  induction n generalizing x with
  | zero =>
    simp at h
    subst y
    simp
  | succ n ih =>
    rw [Function.iterate_succ_apply] at h
    change (flip Option.bind M.step)^[n] (M.step x) = some y at h
    cases hs : M.step x with
    | none =>
      have hnone (n : Nat) : (flip Option.bind M.step)^[n] none = none := by
        induction n with
        | zero => rfl
        | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [hs, hnone] at h
      contradiction
    | some z =>
      rw [hs] at h
      have hz := step_space M hs k
      have h' := ih h
      rw [Nat.mul_succ]
      omega

private def cleanExit (b : Bool) (j : Fin 8) (v : Register d)
    (s : ∀ k, List (Alphabet d k)) : Cfg d r A :=
  if h : j.val + 1 < 8 then ⟨some (.clean b ⟨j.val + 1, h⟩), (some false, v.2), s⟩
  else ⟨none, (none, none), Function.update s Stack.output (b :: s .output)⟩

private theorem clean_one_aux (M : Data d r A) (b : Bool) (j : Fin 8)
    (s : ∀ k, List (Alphabet d k)) (w : List (Alphabet d (cleanStack j))) (v : Register d) :
    Nonempty (StateTransition.EvalsToInTime M.step
      ⟨some (.clean b j), v, Function.update s (cleanStack j) w⟩
      (some (cleanExit b j v (Function.update s (cleanStack j) []))) (w.length + 1)) := by
  induction w generalizing v with
  | nil =>
    refine ⟨⟨⟨1, ?_⟩, le_rfl⟩⟩
    simp only [Function.iterate_one, flip]
    by_cases h : j.val + 1 < 8 <;>
      simp [Data.step, program, takeAny, yes, jump, cleanExit, pushBit, h, List.head?, List.tail,
        Function.update_idem]
  | cons a w ih =>
    have h : M.step ⟨some (.clean b j), v, Function.update s (cleanStack j) (a :: w)⟩ =
        some ⟨some (.clean b j), (some true, v.2), Function.update s (cleanStack j) w⟩ := by
      simp [Data.step, program, takeAny, yes, jump, List.head?, List.tail, Function.update_idem]
    obtain ⟨h'⟩ := ih (some true, v.2)
    have hh : StateTransition.EvalsToInTime M.step
        ⟨some (.clean b j), v, Function.update s (cleanStack j) (a :: w)⟩
        (some ⟨some (.clean b j), (some true, v.2), Function.update s (cleanStack j) w⟩) 1 :=
      ⟨⟨1, h⟩, le_rfl⟩
    refine ⟨?_⟩
    simpa [Nat.add_assoc, cleanExit] using
      (StateTransition.EvalsToInTime.trans M.step 1 _ _ _ _ hh h')

private theorem clean_one (M : Data d r A) (b : Bool) (j : Fin 8)
    (s : ∀ k, List (Alphabet d k)) (v : Register d) :
    Nonempty (StateTransition.EvalsToInTime M.step ⟨some (.clean b j), v, s⟩
      (some (cleanExit b j v (Function.update s (cleanStack j) []))) ((s (cleanStack j)).length + 1)) := by
  simpa [Function.update_eq_self] using clean_one_aux M b j s (s (cleanStack j)) v

private theorem cleanStack_surjective : Function.Surjective cleanStack := by
  intro k
  cases k
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩

private def halted (b : Bool) : Cfg d r A :=
  ⟨none, (none, none), (⟨[], [], [], [], [], [], [], [b]⟩ : Tape d).stacks⟩

private theorem clean_all (M : Data d r A) (b : Bool) (j : Fin 8)
    (s : ∀ k, List (Alphabet d k)) (v : Register d) (N : Nat)
    (hle : ∀ k, (s k).length ≤ N) (hempty : ∀ k : Fin 8, k < j → s (cleanStack k) = []) :
    Nonempty (StateTransition.EvalsToInTime M.step ⟨some (.clean b j), v, s⟩
      (some (halted b)) ((8 - j.val) * (N + 1))) := by
  obtain ⟨h⟩ := clean_one M b j s v
  let t := Function.update s (cleanStack j) []
  have ht (k : Fin 8) (hk : k.val < j.val + 1) : t (cleanStack k) = [] := by
    by_cases hs : cleanStack k = cleanStack j
    · change Function.update s (cleanStack j) [] (cleanStack k) = []
      rw [hs, Function.update_self]
    · have hkj : k ≠ j := fun h => hs (congrArg cleanStack h)
      have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      rw [show t (cleanStack k) = s (cleanStack k) from Function.update_of_ne hs _ _]
      exact hempty _ (show k.val < j.val from by omega)
  by_cases hj : j.val + 1 < 8
  · let j' : Fin 8 := ⟨j.val + 1, hj⟩
    have htle (k : Stack) : (t k).length ≤ N := by
      by_cases hk : k = cleanStack j
      · subst k
        simp [t, Function.update_self]
      · simpa [t, Function.update_of_ne hk] using hle k
    obtain ⟨hr⟩ := clean_all M b j' t (some false, v.2) N htle ht
    have hstart : StateTransition.EvalsToInTime M.step ⟨some (.clean b j), v, s⟩
        (some ⟨some (.clean b j'), (some false, v.2), t⟩) ((s (cleanStack j)).length + 1) := by
      simpa [cleanExit, hj, j', t] using h
    have hh := StateTransition.EvalsToInTime.trans _ _ _ _ _ _ hstart hr
    refine ⟨⟨hh.toEvalsTo, hh.steps_le_m.trans ?_⟩⟩
    have hval : 8 - j.val = (8 - j'.val) + 1 := by
      dsimp [j']
      have := j.isLt
      omega
    rw [hval, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.add_le_add_right (hle _) 1) _
  · have hlast : j.val + 1 = 8 := by have := j.isLt; omega
    have hempty' (k : Stack) : t k = [] := by
      obtain ⟨a, rfl⟩ := cleanStack_surjective k
      exact ht a (by rw [hlast]; exact a.isLt)
    have hf : cleanExit b j v t = (halted b : Cfg d r A) := by
      rw [cleanExit, dite_eq_right hj, halted, hempty' Stack.output]
      congr 1
      funext k
      cases k <;> simp [Tape.stacks, Function.update_of_ne, Function.update_self, hempty']

    rw [hf] at h
    exact ⟨⟨h.toEvalsTo, h.steps_le_m.trans (by
      have hk : 8 - j.val = 1 := by omega
      rw [hk, Nat.one_mul]
      exact Nat.add_le_add_right (hle _) 1)⟩⟩
termination_by 8 - j.val
decreasing_by omega

private theorem verify_polyTime (M : Data d r A) : PolyTime id decisionBit (verifyWord M) := by
  let tm := machine M.zero M.arity M.allowed
  let p : Polynomial Nat := 10 * Polynomial.X + 10
  let bound : Polynomial Nat := p + 1 +
    8 * (Polynomial.X + Polynomial.C M.space * p + 1)
  have computes (w : Word) : Nonempty (StateTransition.EvalsToInTime M.step
      (Turing.initList tm w) (some (Turing.haltList tm [verifyWord M w]))
      (bound.eval w.length)) := by
    let s : Tape d := {input := w}
    let n := 10 * w.length + 10
    obtain ⟨t, hr⟩ := verify_run M w
    obtain ⟨v, ⟨hv⟩⟩ := hr (none, none)
    have hspace (k : Stack) : (t.stacks k).length ≤ w.length + M.space * n := by
      have h := run_space M hv.steps (x := atPhase .prefix s (none, none))
        (y := atPhase (.done (verifyWord M w)) t v) hv.evals_in_steps k
      have h₀ : (s.stacks k).length ≤ w.length := by cases k <;> simp [s, Tape.stacks]
      exact h.trans (Nat.add_le_add h₀ (Nat.mul_le_mul_left _ hv.steps_le_m))
    let b := verifyWord M w
    obtain ⟨hc⟩ := clean_all M b 0 t.stacks v (w.length + M.space * n) hspace
      (fun k hk => (not_lt_of_ge (Nat.zero_le k.val) hk).elim)
    have hstart : StateTransition.EvalsToInTime M.step (atPhase (.done b) t v)
        (some ⟨some (.clean b 0), v, t.stacks⟩) 1 := by
      exact ⟨⟨1, rfl⟩, le_rfl⟩
    have hall := StateTransition.EvalsToInTime.trans M.step _ _ _ _ _ hv
      (StateTransition.EvalsToInTime.trans M.step _ _ _ _ _ hstart hc)
    have hinit : Turing.initList tm w = atPhase .prefix s (none, none) := by
      change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
      congr 1
      funext k
      cases k <;> rfl
    have hhalt : Turing.haltList tm [b] = (halted b : Cfg d r A) := by
      change Turing.TM2.Cfg.mk _ _ _ = Turing.TM2.Cfg.mk _ _ _
      congr 1
      funext k
      cases k <;> rfl
    rw [hinit, hhalt]
    refine ⟨⟨hall.toEvalsTo, hall.steps_le_m.trans ?_⟩⟩
    simp [bound, p, n, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat]
    omega
  let m : Turing.TM2ComputableInPolyTime id decisionBit (verifyWord M) := {
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := bound
    outputsFun := fun w => by
      change StateTransition.EvalsToInTime M.step (Turing.initList tm (w.map id))
        (some (Turing.haltList tm ([verifyWord M w].map id))) _
      simp only [List.map_id_fun]
      change StateTransition.EvalsToInTime M.step (Turing.initList tm w)
        (some (Turing.haltList tm [verifyWord M w])) (bound.eval w.length)
      exact Classical.choice (computes w)
  }
  have finite : ∀ k : Stack, Fintype (Alphabet d k) := fun k => inferInstance
  exact ⟨m, ⟨finite⟩⟩


private theorem readIndex_succ (n : Nat) (w : Word) :
    readIndex (n + 1) (true :: w) =
      (readIndex n w).map (fun (i, t) => (i.succ, t)) := by
  cases hu : readUnary w with
  | none => simp [readIndex, readUnary, hu, Option.bind]
  | some pair =>
    obtain ⟨i, t⟩ := pair
    by_cases h : i < n
    · have h' : i + 1 < n + 1 := by omega
      simp [readIndex, readUnary, hu, Option.bind, h, h', Fin.succ]
    · have h' : ¬i + 1 < n + 1 := by omega
      simp [readIndex, readUnary, hu, Option.bind, h, h']

private theorem readValue_ofFn {n : Nat} (a : Fin n → Fin d) (w : Word) :
    readValue (List.ofFn a) w = (readIndex n w).map (fun (i, t) => (a i, t)) := by
  induction n generalizing w with
  | zero =>
    cases h : readUnary w with
    | none => simp [readValue, readIndex, h, Option.bind]
    | some p => obtain ⟨i, t⟩ := p; simp [readValue, readIndex, h, Option.bind]
  | succ n ih =>
    rw [← Fin.cons_self_tail a, List.ofFn_cons]
    cases w with
    | nil => rfl
    | cons b w =>
      cases b
      · simp [readValue, readIndex, readUnary, Option.bind, pure]
      · simp only [readValue, readIndex_succ, ih, Option.map_map]
        rfl

private theorem readTuple_values {n : Nat} (a : Fin n → Fin d) (k : Nat) (w : Word) :
    readTuple (readValue (List.ofFn a)) k w =
      (readTuple (readIndex n) k w).map (fun (f, t) => (a ∘ f, t)) := by
  induction k generalizing w with
  | zero =>
    have heq : (Fin.elim0 : Fin 0 → Fin d) = a ∘ (Fin.elim0 : Fin 0 → Fin n) :=
      Subsingleton.elim _ _
    simp [readTuple, heq]
  | succ k ih =>
    simp only [readTuple, readValue_ofFn]
    cases h : readIndex n w with
    | none => rfl
    | some pair =>
      obtain ⟨i, t⟩ := pair
      simp only [Option.map_some]
      change Option.bind (readTuple (readValue (List.ofFn a)) k t)
          (fun p => some (Fin.cons (a i) p.1, p.2)) =
        Option.map (fun p : (Fin (k + 1) → Fin n) × Word => (a ∘ p.1, p.2))
          (Option.bind (readTuple (readIndex n) k t) (fun p => some (Fin.cons i p.1, p.2)))
      rw [ih]
      cases h' : readTuple (readIndex n) k t with
      | none => rfl
      | some p =>
        obtain ⟨f, z⟩ := p
        simp [Fin.comp_cons, Option.bind]

private noncomputable def templateData {L : Signature.{u}} (e : SymbolEnumeration L)
    (D : Template.{u,v} L) (d : D.Carrier ≃ Fin (Fintype.card D.Carrier)) :
    Data (Fintype.card D.Carrier) (Fintype.card L.Symbol) (maxArity L) := by
  classical
  have hcard : 0 < Fintype.card D.Carrier := Fintype.card_pos
  refine ⟨⟨0, hcard⟩, fun i => ⟨L.arity (e.symm i), ?_⟩, ?_⟩
  · have h := Finset.le_sup (f := L.arity) (Finset.mem_univ (e.symm i))
    exact Nat.lt_succ_of_le h
  · exact fun i a => decide ((fun j => d.symm (a j)) ∈ D.Rel (e.symm i))

private theorem checkConstraints_exact {L : Signature.{u}} (e : SymbolEnumeration L)
    (D : Template.{u,v} L) (d : D.Carrier ≃ Fin (Fintype.card D.Carrier))
    {n : Nat} (a : Fin n → D.Carrier) (m : Nat) (w : Word) :
    checkConstraints (templateData e D d) (List.ofFn (d ∘ a)) m w = true ↔
      ∃ cs, readList (readConstraint e n) m w = some (cs, []) ∧
        ∀ c ∈ cs, (fun j => a (c.2 j)) ∈ D.Rel c.1 := by
  induction m generalizing w with
  | zero => cases w <;> simp [checkConstraints, readList]
  | succ m ih =>
    cases hs : readIndex (Fintype.card L.Symbol) w with
    | none => simp [checkConstraints, readList, readConstraint, hs, Option.bind]
    | some pair =>
      obtain ⟨i, t⟩ := pair
      cases ht : readTuple (readIndex n) (L.arity (e.symm i)) t with
      | none =>
        simp [checkConstraints, hs, checkedTuple, readTuple_values, templateData, ht,
          readConstraint, readList, Option.bind]
      | some pair =>
        obtain ⟨f, z⟩ := pair
        have heq : (templateData e D d).allowed i ((d ∘ a) ∘ f) = true ↔
            (fun j => a (f j)) ∈ D.Rel (e.symm i) := by
          classical
          simp [templateData, Function.comp_def]
        classical
        have htuple : checkedTuple (List.ofFn (d ∘ a)) ((templateData e D d).arity i).val
              ((templateData e D d).allowed i) t =
            if (fun j => a (f j)) ∈ D.Rel (e.symm i) then some z else none := by
          unfold checkedTuple
          have ht' : readTuple (readIndex n) ((templateData e D d).arity i).val t =
              some (f, z) := ht
          rw [readTuple_values, ht']
          exact if_congr heq rfl rfl
        have h := ih z
        cases hrest : readList (readConstraint e n) m z with
        | none =>
          simp [hrest] at h
          by_cases hmem : (fun j => a (f j)) ∈ D.Rel (e.symm i) <;>
            simp [checkConstraints, hs, htuple, hmem, h, readList, readConstraint, ht, hrest, Option.bind]
        | some pair =>
          obtain ⟨cs, rest⟩ := pair
          simp [hrest] at h
          by_cases hmem : (fun j => a (f j)) ∈ D.Rel (e.symm i)
          · simp [checkConstraints, hs, htuple, hmem, h, readList, readConstraint, ht, hrest,
              Option.bind]
          · simp [checkConstraints, hs, htuple, hmem, readList, readConstraint, ht, hrest,
              Option.bind]

private theorem checkBody_exact {L : Signature.{u}} (e : SymbolEnumeration L)
    (D : Template.{u,v} L) (d : D.Carrier ≃ Fin (Fintype.card D.Carrier)) (x c : Word) :
    checkBody (templateData e D d) x c = true ↔
      ∃ (I : Instance L) (a : I.Assignment D),
        decodeInstance e x = some I ∧ c = CertificateSpec.encode d a ∧ I.Satisfies D a := by
  cases x with
  | nil => simp [checkBody, TimeModelSpec.decodeInstance]
  | cons b w =>
    cases b
    · simp [checkBody, TimeModelSpec.decodeInstance]
    · cases hn : readUnary w with
      | none => simp [checkBody, TimeModelSpec.decodeInstance, hn]
      | some pair =>
        obtain ⟨n, t⟩ := pair
        cases hm : readUnary t with
        | none => simp [checkBody, TimeModelSpec.decodeInstance, hn, hm]
        | some pair =>
          obtain ⟨m, z⟩ := pair
          have henc (a : Fin n → D.Carrier) :
              CertificateSpec.encode d a = (List.ofFn (d ∘ a)).flatMap (fun b => unary b.val) := by
            unfold CertificateSpec.encode
            rw [← List.map_ofFn, List.flatMap_map]
          have hdecode (I : Instance L) :
              decodeInstance e (true :: w) = some I ↔
                ∃ cs : List (Constraint L n), readList (readConstraint e n) m z = some (cs, []) ∧
                  ({numVars := n, constraints := cs} : Instance L) = I := by
            simp only [TimeModelSpec.decodeInstance, hn, hm]
            cases hcs : readList (readConstraint e n) m z with
            | none => simp
            | some pair =>
              obtain ⟨cs, tail⟩ := pair
              cases tail <;> simp
          constructor
          · intro h
            cases hc : readCertificate (Fintype.card D.Carrier) n c with
            | none => simp [checkBody, hn, hm, hc] at h
            | some values =>
              have ⟨hv, hc'⟩ := (readCertificate_exact).mp hc
              let a : Fin n → D.Carrier := fun j => d.symm (values.get (Fin.cast hv.symm j))
              have hvalues : List.ofFn (d ∘ a) = values := by
                subst n
                simp [a, Function.comp_def]
              simp only [checkBody, hn, hm, hc, ← hvalues] at h
              obtain ⟨cs, hcs, hsat⟩ := (checkConstraints_exact e D d a m z).mp h
              exact ⟨⟨n, cs⟩, a, (hdecode _).mpr ⟨cs, hcs, rfl⟩,
                by rwa [henc, hvalues], hsat⟩
          · rintro ⟨I, a, hI, hc, hsat⟩
            obtain ⟨cs, hcs, rfl⟩ := (hdecode I).mp hI
            have hcert : readCertificate (Fintype.card D.Carrier) n c = some (List.ofFn (d ∘ a)) :=
              (readCertificate_exact).mpr ⟨List.length_ofFn, hc.trans (henc a)⟩
            simp only [checkBody, hn, hm, hcert]
            exact (checkConstraints_exact e D d a m z).mpr ⟨cs, hcs, hsat⟩

private theorem verify_exact {L : Signature.{u}} (e : SymbolEnumeration L)
    (D : Template.{u,v} L) (d : D.Carrier ≃ Fin (Fintype.card D.Carrier)) (w : Word) :
    verifyWord (templateData e D d) w = true ↔
      ∃ (I : Instance L) (a : I.Assignment D),
        w = pairWords (encodeInstance e I) (CertificateSpec.encode d a) ∧ I.Satisfies D a := by
  constructor
  · unfold verifyWord
    cases hu : unpairWords w with
    | none => simp
    | some pair =>
      obtain ⟨x, c⟩ := pair
      intro h
      obtain ⟨I, a, hx,hc,hsat⟩ := (checkBody_exact e D d x c).mp h
      refine ⟨I, a, ?_, hsat⟩
      have hp := ((unpairWords_exact w x c).mp hu).symm
      rw [← (decodeInstance_exact e x I).mp hx, hc] at hp
      exact hp
  · rintro ⟨I, a, rfl, hsat⟩
    unfold verifyWord
    rw [unpairWords_pair]
    exact (checkBody_exact e D d _ _).mpr ⟨I, a, decodeInstance_encode e I, rfl, hsat⟩

end CertificateMachine

/-- A finite-alphabet verifier accepts exactly the encoded satisfying assignments. -/
theorem exists_certificateVerifier : CertificateSpec.Verifier.{u,v} := by
  intro L e D d
  exact ⟨CertificateMachine.verifyWord (CertificateMachine.templateData e D d),
    CertificateMachine.verify_polyTime _, CertificateMachine.verify_exact e D d⟩

private theorem certificate_length {L : Signature.{u}} {D : Template.{u,v} L}
    (d : D.Carrier ≃ Fin (Fintype.card D.Carrier)) {n : Nat} (a : Fin n → D.Carrier) :
    (CertificateSpec.encode d a).length ≤ Fintype.card D.Carrier * n := by
  have h (as : List D.Carrier) :
      (as.flatMap fun b => TimeModelSpec.unary (d b).val).length ≤
        Fintype.card D.Carrier * as.length := by
    induction as with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      rw [show (TimeModelSpec.unary (d b).val).length = (d b).val + 1 by
        simp [TimeModelSpec.unary]]
      have := (d b).isLt
      omega
  simpa [CertificateSpec.encode] using h (List.ofFn a)

/-- Every finite fixed-template CSP belongs to the verifier class NP. -/
theorem cspLanguage_inNP : CertificateSpec.MembershipNP.{u,v} := by
  intro L e D
  let d := Fintype.equivFin D.Carrier
  obtain ⟨verify, htime, hverify⟩ := exists_certificateVerifier e D d
  refine ⟨Polynomial.C (Fintype.card D.Carrier) * Polynomial.X, verify, htime, ?_⟩
  intro w
  constructor
  · rintro ⟨I, hw, a, hsat⟩
    have henc := (decodeInstance_exact e w I).mp hw
    refine ⟨CertificateSpec.encode d a, ?_, (hverify _).mpr ⟨I, a, ?_, hsat⟩⟩
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      apply (certificate_length d a).trans
      apply Nat.mul_le_mul_left
      have hsize := (encodeInstance_size e I).1
      change _ + _ + _ ≤ (encodeInstance e I).length at hsize
      rw [henc] at hsize
      omega
    · exact congrArg (fun x => pairWords x (CertificateSpec.encode d a)) henc.symm
  · rintro ⟨c, _, h⟩
    obtain ⟨I, a, heq,hsat⟩ := (hverify _).mp h
    have hp := congrArg unpairWords heq
    rw [unpairWords_pair, unpairWords_pair] at hp
    have hw : w = encodeInstance e I := congrArg Prod.fst (Option.some.inj hp)
    exact ⟨I, (decodeInstance_exact e w I).mpr hw.symm, a, hsat⟩

end TopicsUA.CSP
