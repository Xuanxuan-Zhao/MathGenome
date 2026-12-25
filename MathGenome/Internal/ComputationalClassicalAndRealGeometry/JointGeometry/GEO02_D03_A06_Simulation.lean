import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BinaryModel
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A05_Levels
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A06_Stacks
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A06_Simulation
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

namespace JointGeometry.CounterMachine.Simulation

open Specs.JointGeometry.BinaryModel (Bits Machine Move Symbol)
open Stack (Digit PushState PopState)
abbrev Base (m : Machine 1) := m.work + 4
abbrev TMState (m : Machine 1) := Fin (m.states + 1)

def digit (m : Machine 1) (a : Symbol m.work) : Digit (Base m) :=
  Stack.alphabetDigit (by simp [Base]) a

def readDigit (m : Machine 1) (d : Option (Fin (Base m))) : Symbol m.work :=
  match d with
  | none => 0
  | some a => if h : a.val - 1 < m.work + 3 then ⟨a.val - 1, h⟩ else 0

@[simp] theorem readDigit_digit (m : Machine 1) (a : Symbol m.work) :
    readDigit m (some (digit m a).toFin) = a := by
  simp [readDigit, digit, Stack.alphabetDigit, Stack.Digit.toFin, a.isLt]

set_option backward.isDefEq.respectTransparency false in
inductive Side
  | left | right
  deriving Fintype

def Side.other : Side → Side
  | .left => .right
  | .right => .left

def Side.counter : Side → Fin 3
  | .left => 0
  | .right => 1

def scratch : Fin 3 := 2

theorem Side.counter_ne_scratch (d : Side) : d.counter ≠ scratch := by
  cases d <;> decide

def Instruction.mapState {Q R : Type} (f : Q → R) : CounterMachine.Instruction Q →
    CounterMachine.Instruction R
  | .increment i q => .increment i (f q)
  | .decrement i q => .decrement i (f q)
  | .branch i q₀ q₁ => .branch i (f q₀) (f q₁)

set_option backward.isDefEq.respectTransparency false in
inductive Control (m : Machine 1) (n : ℕ)
  | load (i : Fin (n + 1)) (phase : PushState (Base m))
  | read (q : TMState m) (a : Symbol m.work)
  | push (q : TMState m) (d : Side) (a : Symbol m.work) (phase : PushState (Base m))
  | pop (q : TMState m) (d : Side) (phase : PopState (Base m))
  | test (i : Fin 3)
  | lower (i : Fin 3)
  | accept
  deriving Fintype

def initialSymbol (m : Machine 1) (x : Bits) : Symbol m.work :=
  (x.head?.map Specs.JointGeometry.BinaryModel.bitSymbol).getD 0

def jump {m : Machine 1} {n : ℕ} (q : Control m n) :
    Option (CounterMachine.Instruction (Control m n)) :=
  some (.branch scratch q q)

def loadDigit (m : Machine 1) (x : Bits) (i : Fin (x.length + 1)) : Digit (Base m) :=
  digit m (Specs.JointGeometry.BinaryModel.bitSymbol (x.tail[i.val - 1]?.getD false))

def lowerIndex {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨i.val - 1, by omega⟩

def afterDrain {m : Machine 1} {n : ℕ} (i : Fin 3) : Control m n :=
  if h : i.val + 1 < 3 then .test ⟨i.val + 1, h⟩ else .accept

def table (m : Machine 1) (x : Bits) :
    Control m x.length → Option (CounterMachine.Instruction (Control m x.length))
  | .load i phase =>
    if i.val = 0 then jump (.read m.start (initialSymbol m x))
    else
      ((Stack.pushProgram (loadDigit m x i) Side.right.counter scratch).instruction phase
        |>.map (Instruction.mapState (.load i))).orElse (fun _ => jump (.load (lowerIndex i) .drain))
  | .read q a =>
    match m.transition q (fun _ => a) with
    | .halt false => none
    | .halt true => jump (.test 0)
    | .next q' write move =>
      match move 0 with
      | .stay => jump (.read q' (write 0))
      | .right => jump (.push q' .left (write 0) .drain)
      | .left => jump (.push q' .right (write 0) .drain)
  | .push q d a phase =>
    ((Stack.pushProgram (digit m a) d.counter scratch).instruction phase
      |>.map (Instruction.mapState (.push q d a))).orElse (fun _ => jump (.pop q d .entry))
  | .pop q d (.exit r) => jump (.read q (readDigit m r))
  | .pop q d phase =>
    (Stack.popProgram (by simp [Base] : 0 < Base m) d.other.counter scratch).instruction phase
      |>.map (Instruction.mapState (.pop q d))
  | .test i => some (.branch i (afterDrain i) (.lower i))
  | .lower i => some (.decrement i (.test i))
  | .accept => none

def initialIndex (x : Bits) : Fin (x.length + 1) :=
  ⟨x.tail.length, Nat.lt_succ_of_le (by simp [List.length_tail])⟩

def compile (m : Machine 1) (x : Bits) : Program (Control m x.length) where
  initial := .load (initialIndex x) .drain
  accepting := .accept
  initial_ne_accepting := by intro h; cases h
  instruction := table m x
  accepting_halts := rfl

noncomputable def levelPolynomial (m : Machine 1) (p : Polynomial ℕ) : Polynomial ℕ :=
  p + Polynomial.X + Polynomial.C (Base m + 2)

theorem stackCapacity_le (m : Machine 1) (p : Polynomial ℕ) (n : ℕ) :
    Base m ^ (2 ^ p.eval n + n + 1) ≤
      Specs.JointGeometry.Amplifier.exponent ((levelPolynomial m p).eval n) := by
  have two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have hbase : Base m ≤ 2 ^ Base m := (Nat.le_succ _).trans (two_pow _)
  have hsmall : n + 1 ≤ 2 ^ (p.eval n + n) :=
    (two_pow n).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlarge : 2 ^ p.eval n ≤ 2 ^ (p.eval n + n) :=
    Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hmul : Base m * (2 ^ p.eval n + n + 1) ≤ 2 ^ (p.eval n + n + (Base m + 2)) := by
    have hsum : 2 ^ p.eval n + n + 1 ≤ 2 ^ (p.eval n + n) * 2 := by omega
    calc
      _ ≤ 2 ^ Base m * (2 ^ (p.eval n + n) * 2) := Nat.mul_le_mul hbase hsum
      _ = 2 ^ (p.eval n + n + (Base m + 1)) := by
        rw [pow_add 2 (p.eval n + n) (Base m + 1), pow_succ 2 (Base m)]
        ac_rfl
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ (2 ^ Base m) ^ (2 ^ p.eval n + n + 1) := Nat.pow_le_pow_left hbase _
    _ = 2 ^ (Base m * (2 ^ p.eval n + n + 1)) := (pow_mul ..).symm
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      simpa [levelPolynomial, Specs.JointGeometry.Amplifier.exponent] using hmul


private theorem mapTrace {Q R : Type} [Finite Q] [Finite R]
    {P : Program Q} {P' : Program R} (f : Q → R) {E : ℕ}
    (hm : ∀ q a, P.instruction q = some a →
      P'.instruction (f q) = some (Instruction.mapState f a))
    {I : Configuration Q → Prop} (hI : ∀ c, I c → CounterMachine.Spec.bounded c E)
    {c d : Configuration Q} (h : Stack.Trace P (some E) I c d) :
    Spec.Forward P' E ⟨f c.state, c.counts⟩ ⟨f d.state, d.counts⟩ := by
  induction h with
  | refl hi => exact .refl (hI _ hi)
  | @step c d e hi hs _ ih =>
    refine .step (hI _ hi) ⟨hs.1, ?_⟩ ih
    have ht := hs.2
    cases hc : P.instruction c.state with
    | none => simp [hc] at ht
    | some a =>
      simp only [hc] at ht
      change (match P'.instruction (f c.state) with
        | none => False
        | some (.increment i q) => _
        | some (.decrement i q) => _
        | some (.branch i q₀ q₁) => _)
      rw [hm _ _ hc]
      cases a with
      | increment i q => obtain ⟨hg, rfl⟩ := ht; exact ⟨hg, rfl⟩
      | decrement i q => obtain ⟨hg, rfl⟩ := ht; exact ⟨hg, rfl⟩
      | branch i q₀ q₁ =>
        rcases ht with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
        · exact Or.inl ⟨hg, rfl⟩
        · exact Or.inr ⟨hg, rfl⟩

private theorem branchTrace {Q : Type} [Finite Q] {P : Program Q} {E : ℕ}
    {q q₀ q₁ : Q} {v : Fin 3 → ℕ} {i : Fin 3}
    (h : P.instruction q = some (.branch i q₀ q₁)) (hv : ∀ j, v j ≤ E) :
    Spec.Forward P E ⟨q, v⟩ ⟨if v i = 0 then q₀ else q₁, v⟩ := by
  refine .step hv ⟨hv, ?_⟩ (.refl hv)
  change (match P.instruction q with
    | none => False
    | some (.increment i q) => _
    | some (.decrement i q) => _
    | some (.branch i q₀ q₁) => _)
  rw [h]
  by_cases hz : v i = 0
  · exact Or.inl ⟨hz, by simp [hz]⟩
  · exact Or.inr ⟨Nat.pos_of_ne_zero hz, by simp [hz]⟩

private theorem jumpTrace {m : Machine 1} {x : Bits} {E : ℕ} {q q' : Control m x.length}
    {v : Fin 3 → ℕ} (h : table m x q = jump q') (hv : ∀ j, v j ≤ E) :
    Spec.Forward (compile m x) E ⟨q, v⟩ ⟨q', v⟩ := by
  simpa only [ite_self] using (branchTrace (P := compile m x) h hv)

def counts (m : Machine 1) (left right : List (Symbol m.work)) (i : Fin 3) : ℕ :=
  if i = 0 then Stack.value (left.map (digit m))
  else if i = 1 then Stack.value (right.map (digit m))
  else 0

private theorem value_bound {m : Machine 1} {xs : List (Symbol m.work)} {s : ℕ}
    (h : xs.length ≤ s + 1) :
    Stack.value (xs.map (digit m)) ≤ Base m ^ (s + 1) :=
  (Stack.value_lt_pow _).le.trans (Nat.pow_le_pow_right (by simp [Base]) (by simpa using h))

private theorem counts_bound {m : Machine 1} {l r : List (Symbol m.work)} {s E : ℕ}
    (hl : l.length ≤ s + 1) (hr : r.length ≤ s + 1) (he : Base m ^ (s + 1) ≤ E) :
    ∀ i, counts m l r i ≤ E := by
  intro i
  unfold counts
  split
  · exact (value_bound hl).trans he
  · split
    · exact (value_bound hr).trans he
    · exact Nat.zero_le _

private theorem pushFragment {m : Machine 1} {x : Bits} {E s : ℕ} (d : Side)
    (a : Symbol m.work) (xs : List (Symbol m.work)) (v : Fin 3 → ℕ)
    (f : PushState (Base m) → Control m x.length)
    (hf : ∀ q i, (Stack.pushProgram (digit m a) d.counter scratch).instruction q = some i →
      table m x (f q) = some (Instruction.mapState f i))
    (hlen : xs.length ≤ s)
    (ho : Stack.OtherBounded d.counter scratch v (Base m ^ (s + 1)))
    (he : Base m ^ (s + 1) ≤ E) :
    Spec.Forward (compile m x) E
      (Stack.config d.counter scratch v (f .drain) (Stack.value (xs.map (digit m))) 0)
      (Stack.config d.counter scratch v (f .done) (Stack.value ((a :: xs).map (digit m))) 0) := by
  have h := Stack.pushProgram_correct (d := digit m a) (o := v) d.counter_ne_scratch
    (xs.map (digit m)) s (some E) (by simpa) ho (by intro k hk; cases hk; exact he)
  exact mapTrace f hf (fun c hc i => (hc.1 i).trans he) h

private theorem popFragment {m : Machine 1} {x : Bits} {E s : ℕ} (d : Side)
    (xs : List (Symbol m.work)) (v : Fin 3 → ℕ)
    (f : PopState (Base m) → Control m x.length)
    (hf : ∀ q i, (Stack.popProgram (by simp [Base] : 0 < Base m) d.counter scratch).instruction q =
      some i → table m x (f q) = some (Instruction.mapState f i))
    (hlen : xs.length ≤ s)
    (ho : Stack.OtherBounded d.counter scratch v (Base m ^ (s + 1)))
    (he : Base m ^ (s + 1) ≤ E) :
    Spec.Forward (compile m x) E
      (Stack.config d.counter scratch v (f .entry) (Stack.value (xs.map (digit m))) 0)
      (Stack.config d.counter scratch v
        (f (.exit (xs.head?.map (fun a => (digit m a).toFin))))
        (Stack.value (xs.tail.map (digit m))) 0) := by
  have h := Stack.popProgram_correct (hb := (by simp [Base] : 0 < Base m)) (o := v)
    d.counter_ne_scratch (xs.map (digit m)) s (some E) (by simpa) ho
    (by intro k hk; cases hk; exact he)
  obtain ⟨hout, hval, ht⟩ := h
  rw [hout, hval] at ht
  simpa only [Stack.config, Stack.popProgram, List.head?_map, ← List.map_tail, Option.map_map, Function.comp_def] using
    (mapTrace (P' := compile m x) f hf (fun c hc i => (hc.1 i).trans he) ht)


open Specs.JointGeometry.BinaryModel (Tape)

structure TapeView (work : ℕ) where
  pos : ℤ
  current : Symbol work
  left : List (Symbol work)
  right : List (Symbol work)

def TapeView.initial (m : Machine 1) (x : Bits) : TapeView m.work :=
  ⟨0, initialSymbol m x, [], x.tail.map Specs.JointGeometry.BinaryModel.bitSymbol⟩

def TapeView.advance {w : ℕ} (v : TapeView w) (a : Symbol w) : Move → TapeView w
  | .stay => {v with current := a}
  | .left => ⟨v.pos - 1, v.left.head?.getD 0, v.left.tail, a :: v.right⟩
  | .right => ⟨v.pos + 1, v.right.head?.getD 0, a :: v.left, v.right.tail⟩

structure TapeView.Agrees {w : ℕ} (v : TapeView w) (t : Tape w) : Prop where
  head : t.head = v.pos
  current : t.cell v.pos = v.current
  left (i : ℕ) : t.cell (v.pos - (i : ℤ) - 1) = v.left[i]?.getD 0
  right (i : ℕ) : t.cell (v.pos + (i : ℤ) + 1) = v.right[i]?.getD 0

private theorem initial_agrees (m : Machine 1) (x : Bits) :
    (TapeView.initial m x).Agrees ((m.initial x).tape 0) := by
  constructor
  · rfl
  · change Specs.JointGeometry.BinaryModel.bitCells x 0 = initialSymbol m x
    cases x <;> rfl
  · intro i
    change Specs.JointGeometry.BinaryModel.bitCells x (0 - (i : ℤ) - 1) = 0
    rw [Specs.JointGeometry.BinaryModel.bitCells, ite_eq_left (by omega)]
  · intro i
    change Specs.JointGeometry.BinaryModel.bitCells x (0 + (i : ℤ) + 1) =
      (x.tail.map Specs.JointGeometry.BinaryModel.bitSymbol)[i]?.getD 0
    simp only [Specs.JointGeometry.BinaryModel.bitCells, List.getElem?_map, List.getElem?_tail,
      zero_add, Int.not_lt.mpr (show (0 : ℤ) ≤ i + 1 by omega), ite_false,
      show ((i : ℤ) + 1).toNat = i + 1 by omega]
    cases x[i + 1]? <;> rfl

private theorem advance_agrees {w : ℕ} {v : TapeView w} {t : Tape w} (h : v.Agrees t)
    (a : Symbol w) (d : Move) : (v.advance a d).Agrees (t.writeMove a d) := by
  have hcell (j : ℤ) (hj : j ≠ v.pos) : (t.writeMove a d).cell j = t.cell j := by
    simp [Tape.writeMove, h.head, hj]
  have hwrite : (t.writeMove a d).cell v.pos = a := by simp [Tape.writeMove, h.head]
  cases d with
  | stay =>
    refine ⟨by simp [Tape.writeMove, Move.offset, TapeView.advance, h.head], hwrite, ?_, ?_⟩
    · intro i
      change (t.writeMove a .stay).cell (v.pos - i - 1) = v.left[i]?.getD 0
      rw [hcell _ (by omega), h.left]
    · intro i
      change (t.writeMove a .stay).cell (v.pos + i + 1) = v.right[i]?.getD 0
      rw [hcell _ (by omega), h.right]
  | left =>
    refine ⟨by simp [Tape.writeMove, Move.offset, TapeView.advance, h.head, sub_eq_add_neg], ?_, ?_, ?_⟩
    · simpa [TapeView.advance, List.head?_eq_getElem?] using
        (hcell (v.pos - 1) (by omega)).trans (by simpa using h.left 0)
    · intro i
      change (t.writeMove a .left).cell (v.pos - 1 - i - 1) = v.left.tail[i]?.getD 0
      rw [hcell _ (by omega), show v.pos - 1 - i - 1 = v.pos - ((i + 1 : ℕ) : ℤ) - 1 by omega,
        h.left, List.getElem?_tail]
    · intro i
      cases i with
      | zero => simpa [TapeView.advance] using hwrite
      | succ i =>
        change (t.writeMove a .left).cell (v.pos - 1 + (↑(i + 1) : ℤ) + 1) = v.right[i]?.getD 0
        rw [hcell _ (by omega), show v.pos - 1 + (↑(i + 1) : ℤ) + 1 = v.pos + i + 1 by omega,
          h.right]
  | right =>
    refine ⟨by simp [Tape.writeMove, Move.offset, TapeView.advance, h.head], ?_, ?_, ?_⟩
    · simpa [TapeView.advance, List.head?_eq_getElem?] using
        (hcell (v.pos + 1) (by omega)).trans (by simpa using h.right 0)
    · intro i
      cases i with
      | zero => simpa [TapeView.advance] using hwrite
      | succ i =>
        change (t.writeMove a .right).cell (v.pos + 1 - (↑(i + 1) : ℤ) - 1) = v.left[i]?.getD 0
        rw [hcell _ (by omega), show v.pos + 1 - (↑(i + 1) : ℤ) - 1 = v.pos - i - 1 by omega,
          h.left]
    · intro i
      change (t.writeMove a .right).cell (v.pos + 1 + i + 1) = v.right.tail[i]?.getD 0
      rw [hcell _ (by omega), show v.pos + 1 + i + 1 = v.pos + ((i + 1 : ℕ) : ℤ) + 1 by omega,
        h.right, List.getElem?_tail]

def TapeView.Covered {w : ℕ} (v : TapeView w) (positions : Finset ℤ) : Prop :=
  ∀ j : ℤ, v.pos - (v.left.length : ℤ) ≤ j → j ≤ v.pos + (v.right.length : ℤ) →
    j ∈ positions

private theorem advance_covered {w : ℕ} {v : TapeView w} {S : Finset ℤ}
    (h : v.Covered S) (a : Symbol w) (d : Move) (hn : (v.advance a d).pos ∈ S) :
    (v.advance a d).Covered S := by
  intro j hj hk
  by_cases he : j = (v.advance a d).pos
  · exact he ▸ hn
  apply h j
  all_goals
    cases d <;> simp only [TapeView.advance, List.length_cons, List.length_tail] at hj hk he ⊢
    all_goals omega

private theorem covered_lengths {w : ℕ} {v : TapeView w} {S : Finset ℤ}
    (h : v.Covered S) : v.left.length ≤ S.card ∧ v.right.length ≤ S.card := by
  constructor
  · rw [← Finset.card_range v.left.length]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => v.pos - i - 1)
    · intro i hi
      have hi' : i < v.left.length := Finset.mem_range.mp hi
      exact h _ (by dsimp; omega) (by dsimp; omega)
    · intro i _ j _ hh
      dsimp at hh
      omega
  · rw [← Finset.card_range v.right.length]
    apply Finset.card_le_card_of_injOn (fun i : ℕ => v.pos + i + 1)
    · intro i hi
      have hi' : i < v.right.length := Finset.mem_range.mp hi
      exact h _ (by dsimp; omega) (by dsimp; omega)
    · intro i _ j _ hh
      dsimp at hh
      omega


private def sideCounts (m : Machine 1) (d : Side) (xs ys : List (Symbol m.work)) :
    Fin 3 → ℕ :=
  match d with
  | .left => counts m xs ys
  | .right => counts m ys xs

private theorem side_config (m : Machine 1) {Q : Type} (q : Q) (d : Side)
    (xs ys zs : List (Symbol m.work)) :
    Stack.config d.counter scratch (sideCounts m d xs ys) q
      (Stack.value (zs.map (digit m))) 0 = ⟨q, sideCounts m d zs ys⟩ := by
  unfold Stack.config
  congr 1
  funext i
  cases d <;> fin_cases i <;> rfl

private theorem side_bound {m : Machine 1} {d : Side} {xs ys : List (Symbol m.work)}
    {s E : ℕ} (hx : xs.length ≤ s + 1) (hy : ys.length ≤ s + 1)
    (he : Base m ^ (s + 1) ≤ E) : ∀ i, sideCounts m d xs ys i ≤ E := by
  cases d
  · exact counts_bound hx hy he
  · exact counts_bound hy hx he

private theorem side_other {m : Machine 1} {d : Side} {xs ys : List (Symbol m.work)}
    {s : ℕ} (hy : ys.length ≤ s + 1) :
    Stack.OtherBounded d.counter scratch (sideCounts m d xs ys) (Base m ^ (s + 1)) := by
  intro i hi hj
  cases d <;> fin_cases i <;> try contradiction
  all_goals exact value_bound hy

private theorem side_swap {m : Machine 1} (d : Side) (xs ys : List (Symbol m.work)) :
    sideCounts m d.other ys xs = sideCounts m d xs ys := by cases d <;> rfl

private theorem readDigit_head (m : Machine 1) (xs : List (Symbol m.work)) :
    readDigit m (xs.head?.map (fun a => (digit m a).toFin)) = xs.head?.getD 0 := by
  cases xs <;> simp [readDigit_digit]
  rfl

private theorem moveTrace {m : Machine 1} {x : Bits} {s E : ℕ}
    (q : TMState m) (d : Side) (a : Symbol m.work) (xs ys : List (Symbol m.work))
    (hx : xs.length ≤ s) (hy : ys.length ≤ s) (he : Base m ^ (s + 1) ≤ E) :
    Spec.Forward (compile m x) E
      ⟨.push q d a .drain, sideCounts m d xs ys⟩
      ⟨.read q (ys.head?.getD 0), sideCounts m d (a :: xs) ys.tail⟩ := by
  have hpush := pushFragment (x := x) d a xs (sideCounts m d xs ys) (.push q d a)
    (fun j i hj => by simp [table, hj]) hx (side_other (by omega)) he
  rw [side_config, side_config] at hpush
  have hpop := popFragment (x := x) d.other ys (sideCounts m d.other ys (a :: xs))
    (.pop q d) (fun j i hj => by
      cases j <;> simp_all [table, Stack.popProgram]) hy
    (side_other (by simp; omega)) he
  rw [side_config, side_config, side_swap, side_swap] at hpop
  have henter : Spec.Forward (compile m x) E
      ⟨.push q d a .done, sideCounts m d (a :: xs) ys⟩
      ⟨.pop q d .entry, sideCounts m d (a :: xs) ys⟩ :=
    jumpTrace rfl (side_bound (by simp; omega) (by omega) he)
  have hexit : Spec.Forward (compile m x) E
      ⟨.pop q d (.exit (ys.head?.map (fun a => (digit m a).toFin))),
        sideCounts m d (a :: xs) ys.tail⟩
      ⟨.read q (ys.head?.getD 0), sideCounts m d (a :: xs) ys.tail⟩ := by
    apply jumpTrace _ (side_bound (by simp; omega) (by simp [List.length_tail]; omega) he)
    simp [table, readDigit_head]
  exact hpush.append (henter.append (hpop.append hexit))

private theorem loadTrace {m : Machine 1} {x : Bits} {s E : ℕ}
    (hx : x.tail.length ≤ s) (he : Base m ^ (s + 1) ≤ E) :
    Spec.Forward (compile m x) E (CounterMachine.Spec.initialConfig (compile m x))
      ⟨.read m.start (initialSymbol m x), counts m [] (TapeView.initial m x).right⟩ := by
  let input := x.tail.map (Specs.JointGeometry.BinaryModel.bitSymbol (work := m.work))
  have hlen : input.length = x.tail.length := List.length_map ..
  have load (k : ℕ) (hk : k ≤ input.length) :
      Spec.Forward (compile m x) E
        ⟨.load ⟨k, by rw [hlen] at hk; simp [List.length_tail] at hk; omega⟩ .drain,
          counts m [] (input.drop k)⟩
        ⟨.read m.start (initialSymbol m x), counts m [] input⟩ := by
    induction k with
    | zero =>
      exact jumpTrace (by simp [table]) (counts_bound (by simp) (by simp; omega) he)
    | succ k ih =>
      let i : Fin (x.length + 1) :=
        ⟨k + 1, by rw [hlen] at hk; simp [List.length_tail] at hk; omega⟩
      have hindex : i.val ≠ 0 := by simp [i]
      have ha : loadDigit m x i = digit m input[k] := by
        have hkt : k < x.tail.length := by omega
        simp [loadDigit, i, input, List.getElem?_eq_getElem hkt]
      have hdrop : input.drop k = input[k] :: input.drop (k + 1) := by
        exact List.drop_eq_getElem_cons (by omega)
      have hpush := pushFragment (x := x) (s := s) (E := E) .right input[k]
        (input.drop (k + 1)) (sideCounts m .right (input.drop (k + 1)) [])
        (.load i) (fun j instr hj => by simp [table, hindex, ha, hj])
        (by simp [List.length_drop]; omega) (side_other (by simp)) he
      rw [side_config, side_config, ← hdrop] at hpush
      have hnext : Spec.Forward (compile m x) E
          ⟨.load i .done, counts m [] (input.drop k)⟩
          ⟨.load (lowerIndex i) .drain, counts m [] (input.drop k)⟩ :=
        jumpTrace (by simp [table, hindex, Stack.pushProgram])
          (counts_bound (by simp) (by simp [List.length_drop]; omega) he)
      exact hpush.append (hnext.append (ih (by omega)))
  have h := load input.length (by rfl)
  rw [List.drop_length] at h
  have hzero : counts m [] [] = (fun _ => 0) := by funext i; simp [counts, Stack.value]
  rw [hzero] at h
  simpa only [input, List.length_map, initialIndex, TapeView.initial, CounterMachine.Spec.initialConfig, compile] using h


private def encodeView {m : Machine 1} {x : Bits} (q : TMState m) (v : TapeView m.work) :
    Configuration (Control m x.length) :=
  ⟨.read q v.current, counts m v.left v.right⟩

private theorem viewStep {m : Machine 1} {x : Bits} {s E : ℕ}
    (q q' : TMState m) (v : TapeView m.work)
    (write : Fin 1 → Symbol m.work) (move : Fin 1 → Move)
    (h : m.transition q (fun _ => v.current) = .next q' write move)
    (hl : v.left.length ≤ s) (hr : v.right.length ≤ s) (he : Base m ^ (s + 1) ≤ E) :
    Spec.Forward (compile m x) E (encodeView q v)
      (encodeView q' (v.advance (write 0) (move 0))) := by
  have hb := counts_bound (Nat.le_succ_of_le hl) (Nat.le_succ_of_le hr) he
  cases hd : move 0 with
  | stay => exact jumpTrace (by simp [table, h, hd, TapeView.advance]) hb
  | left =>
    have h₁ : Spec.Forward (compile m x) E (encodeView q v)
        ⟨.push q' .right (write 0) .drain, counts m v.left v.right⟩ :=
      jumpTrace (by simp [table, h, hd]) hb
    exact h₁.append (moveTrace q' .right (write 0) v.right v.left hr hl he)
  | right =>
    have h₁ : Spec.Forward (compile m x) E (encodeView q v)
        ⟨.push q' .left (write 0) .drain, counts m v.left v.right⟩ :=
      jumpTrace (by simp [table, h, hd]) hb
    exact h₁.append (moveTrace q' .left (write 0) v.left v.right hl hr he)

private def positions (m : Machine 1) (x : Bits) (t : ℕ) : Finset ℤ :=
  m.visited x t ∪ (Finset.range x.length).image Int.ofNat

private theorem positions_card (m : Machine 1) (x : Bits) (t : ℕ) :
    (positions m x t).card ≤ (m.visited x t).card + x.length := by
  calc
    _ ≤ (m.visited x t).card + ((Finset.range x.length).image Int.ofNat).card :=
      Finset.card_union_le ..
    _ ≤ _ := Nat.add_le_add_left (Finset.card_image_le.trans_eq (Finset.card_range _)) _

private theorem head_mem {m : Machine 1} {x : Bits} {u t : ℕ} (h : u ≤ t) :
    ((m.run (m.initial x) u).tape 0).head ∈ positions m x t := by
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr (by omega), rfl⟩)

private theorem initial_covered (m : Machine 1) (x : Bits) (t : ℕ) :
    (TapeView.initial m x).Covered (positions m x t) := by
  intro j hj hk
  change 0 ≤ j at hj
  change j ≤ 0 + ((x.tail.map (Specs.JointGeometry.BinaryModel.bitSymbol (work := m.work))).length : ℤ) at hk
  simp only [zero_add, List.length_map, List.length_tail] at hk
  by_cases hz : j = 0
  · subst j
    exact head_mem (m := m) (x := x) (u := 0) (Nat.zero_le t)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg hj⟩)

private theorem transition_view {m : Machine 1} {c : m.Cfg} {v : TapeView m.work}
    (h : v.Agrees (c.tape 0)) :
    m.instruction c = m.transition c.state (fun _ => v.current) := by
  unfold Machine.instruction
  congr 1
  funext i
  have hi : i = 0 := Subsingleton.elim ..
  rw [hi, h.head, h.current]

private theorem simulatePrefix (m : Machine 1) (x : Bits) (t s E : ℕ)
    (hs : (positions m x t).card ≤ s) (hx : x.tail.length ≤ s)
    (he : Base m ^ (s + 1) ≤ E) (u : ℕ) (hu : u ≤ t) :
    let c := m.run (m.initial x) u
    ∃ v : TapeView m.work, v.Agrees (c.tape 0) ∧ v.Covered (positions m x t) ∧
      Spec.Forward (compile m x) E (CounterMachine.Spec.initialConfig (compile m x))
        (encodeView c.state v) := by
  induction u with
  | zero =>
    exact ⟨TapeView.initial m x, initial_agrees m x, initial_covered m x t, loadTrace hx he⟩
  | succ u ih =>
    let c := m.run (m.initial x) u
    obtain ⟨v, hv, hcov, ht⟩ := ih (by omega)
    have htape : v.Agrees (c.tape 0) := hv
    have hins := transition_view htape
    cases hi : m.transition c.state (fun _ => v.current) with
    | halt answer =>
      have eq : m.run (m.initial x) (u + 1) = c := by
        simp [Machine.run, Machine.step, c, hins, hi]
      simp only [eq]
      exact ⟨v, hv, hcov, ht⟩
    | next q write move =>
      have eq : m.run (m.initial x) (u + 1) =
          ⟨q, fun i => (c.tape i).writeMove (write i) (move i)⟩ := by
        simp [Machine.run, Machine.step, c, hins, hi]
      let v' := v.advance (write 0) (move 0)
      have ha := advance_agrees htape (write 0) (move 0)
      have hp : v'.pos ∈ positions m x t := by
        rw [← ha.head, ← show
          ((m.run (m.initial x) (u + 1)).tape 0).head =
            ((c.tape 0).writeMove (write 0) (move 0)).head by rw [eq]]
        exact head_mem hu
      obtain ⟨hl, hr⟩ := covered_lengths hcov
      rw [eq]
      exact ⟨v', ha, advance_covered hcov _ _ hp,
        ht.append (viewStep _ _ _ _ _ hi (hl.trans hs) (hr.trans hs) he)⟩

private theorem drainOne {m : Machine 1} {x : Bits} {E : ℕ}
    (i : Fin 3) (v : Fin 3 → ℕ) (hv : ∀ j, v j ≤ E) :
    Spec.Forward (compile m x) E ⟨.test i, v⟩ ⟨afterDrain i, Function.update v i 0⟩ := by
  generalize h : v i = n
  induction n generalizing v with
  | zero =>
    have ht := branchTrace (P := compile m x) (q := .test i) (q₀ := afterDrain i)
      (q₁ := .lower i) (i := i) rfl hv
    simp only [h, ite_true] at ht
    rwa [Function.update_eq_self_iff.mpr h.symm]
  | succ n ih =>
    let v' := Function.update v i (v i - 1)
    have hv' : ∀ j, v' j ≤ E := by
      intro j
      by_cases hj : j = i
      · subst j
        exact (by simpa [v'] using (Nat.sub_le (v i) 1).trans (hv i))
      · simpa [v', Function.update_of_ne hj] using hv j
    have ht := branchTrace (P := compile m x) (q := .test i) (q₀ := afterDrain i)
      (q₁ := .lower i) (i := i) rfl hv
    simp only [h, Nat.succ_ne_zero, ite_false] at ht
    have hd : Spec.Forward (compile m x) E ⟨.lower i, v⟩ ⟨.test i, v'⟩ :=
      .step hv ⟨hv, Nat.zero_lt_of_lt (by omega : 0 < v i), rfl⟩ (.refl hv')
    have hr := ih v' hv' (by simp [v', h])
    rw [show Function.update v' i 0 = Function.update v i 0 from Function.update_idem ..] at hr
    exact ht.append (hd.append hr)

private theorem drainAll {m : Machine 1} {x : Bits} {E : ℕ}
    (v : Fin 3 → ℕ) (hv : ∀ j, v j ≤ E) :
    Spec.Forward (compile m x) E ⟨.test 0, v⟩ (CounterMachine.Spec.acceptingConfig (compile m x)) := by
  have boundedUpdate (f : Fin 3 → ℕ) (h : ∀ j, f j ≤ E) (i : Fin 3) :
      ∀ j, Function.update f i 0 j ≤ E := by
    intro j
    by_cases hh : j = i
    · subst j; simp
    · simpa [Function.update_of_ne hh] using h j
  have h₀ := drainOne (m := m) (x := x) 0 v hv
  have h₁ := drainOne (m := m) (x := x) 1 _ (boundedUpdate v hv 0)
  have h₂ := drainOne (m := m) (x := x) 2 _ (boundedUpdate _ (boundedUpdate v hv 0) 1)
  have hzero : Function.update (Function.update (Function.update v 0 0) 1 0) 2 0 =
      (fun _ => 0) := by
    funext i
    fin_cases i <;> rfl
  rw [hzero] at h₂
  exact h₀.append (h₁.append h₂)

private theorem halt_unique {Q : Type} [Finite Q] {P : Program Q} {E : ℕ}
    {a b c : Configuration Q} (h : Spec.Forward P E a b)
    (h' : Spec.Forward P E a c) (hb : P.instruction b.state = none)
    (hc : P.instruction c.state = none) : b = c := by
  induction h generalizing c with
  | refl =>
    cases h' with
    | refl => rfl
    | step _ hs _ =>
      have ht := hs.2
      simp [hb] at ht
  | step _ hs _ ih =>
    cases h' with
    | refl =>
      have ht := hs.2
      simp [hc] at ht
    | step _ hs' hh =>
      have eq := Program.step_deterministic P (some E) _ _ _ hs hs'
      cases eq
      exact ih hh hb hc

private def controlIndex (m : Machine 1) (n : ℕ) :
    Control m n → (Fin (n + 1) × PushState (Base m)) ⊕ Control m 0
  | .load i phase => .inl (i, phase)
  | .read q a => .inr (.read q a)
  | .push q d a phase => .inr (.push q d a phase)
  | .pop q d phase => .inr (.pop q d phase)
  | .test i => .inr (.test i)
  | .lower i => .inr (.lower i)
  | .accept => .inr .accept

/-- The loading prefix is the only family of states indexed by the input length. -/
theorem control_card (m : Machine 1) (n : ℕ) :
    Fintype.card (Control m n) ≤
      (Fintype.card (PushState (Base m)) + Fintype.card (Control m 0)) * (n + 1) := by
  have inj : Function.Injective (controlIndex m n) := by
    intro a b h
    cases a <;> cases b <;> simp_all [controlIndex]
  calc
    _ ≤ Fintype.card ((Fin (n + 1) × PushState (Base m)) ⊕ Control m 0) :=
      Fintype.card_le_of_injective _ inj
    _ = (n + 1) * Fintype.card (PushState (Base m)) + Fintype.card (Control m 0) := by simp
    _ ≤ _ := by rw [Nat.add_mul (Fintype.card (PushState (Base m))) (Fintype.card (Control m 0)), Nat.mul_comm (n + 1)]; exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega)) _

/-- The concrete compiler accepts exactly the inputs accepted by the source
machine. Its bounded run also reaches a terminal configuration on rejection. -/
theorem compile_correct (m : Machine 1) (L : Bits → Prop) (p : Polynomial ℕ)
    (hdec : Specs.JointGeometry.BinaryModel.DecidesInSpace m L (fun n => 2 ^ p.eval n))
    (x : Bits) :
    let P := compile m x
    let E := Specs.JointGeometry.Amplifier.exponent ((levelPolynomial m p).eval x.length)
    (∃ (t : ℕ) (answer : Bool) (z : Configuration (Control m x.length)),
      m.haltsAt x t answer ∧
      Spec.Forward P E (CounterMachine.Spec.initialConfig P) z ∧
      P.instruction z.state = none ∧
      (answer = true → z = CounterMachine.Spec.acceptingConfig P) ∧
      (answer = false → z.state ≠ P.accepting)) ∧
    (Spec.Forward P E (CounterMachine.Spec.initialConfig P)
      (CounterMachine.Spec.acceptingConfig P) ↔ L x) := by
  dsimp only
  obtain ⟨t, answer, hhalt, hanswer, hspace⟩ := hdec x
  let s := 2 ^ p.eval x.length + x.length
  let E := Specs.JointGeometry.Amplifier.exponent ((levelPolynomial m p).eval x.length)
  have he : Base m ^ (s + 1) ≤ E := stackCapacity_le m p x.length
  have hs : (positions m x t).card ≤ s := (positions_card m x t).trans (Nat.add_le_add_right hspace _)
  have hx : x.tail.length ≤ s := by
    rw [List.length_tail]
    exact (Nat.sub_le _ _).trans (Nat.le_add_left _ _)
  obtain ⟨v, hv, hcov, htrace⟩ := simulatePrefix m x t s E hs hx he t le_rfl
  have htransition := (transition_view hv).symm.trans hhalt
  obtain ⟨hl, hr⟩ := covered_lengths hcov
  have hcounts := counts_bound (Nat.le_succ_of_le (hl.trans hs)) (Nat.le_succ_of_le (hr.trans hs)) he
  cases answer with
  | false =>
    have hstop : (compile m x).instruction (encodeView (m.run (m.initial x) t).state v).state = none := by
      change table m x (.read _ _) = none
      simp [table, htransition]
    have hdiff : (encodeView (x := x) (m.run (m.initial x) t).state v).state ≠ (compile m x).accepting := by
      intro h; cases h
    refine ⟨⟨t, false, _, hhalt, htrace, hstop, by simp, fun _ => hdiff⟩, ?_⟩
    constructor
    · intro ha
      have eq := halt_unique htrace ha hstop (compile m x).accepting_halts
      exact (hdiff (congrArg CounterMachine.Configuration.state eq)).elim
    · intro h
      have hf := hanswer.mpr h
      cases hf
  | true =>
    have hj : Spec.Forward (compile m x) E
        (encodeView (m.run (m.initial x) t).state v) ⟨.test 0, counts m v.left v.right⟩ :=
      jumpTrace (by simp [table, htransition]) hcounts
    have ha := htrace.append (hj.append (drainAll _ hcounts))
    refine ⟨⟨t, true, _, hhalt, ha, (compile m x).accepting_halts, fun _ => rfl, by simp⟩, ?_⟩
    exact ⟨fun _ => hanswer.mp rfl, fun _ => ha⟩

theorem simulation : Spec.Simulation := by
  intro m L p hdec
  exact ⟨levelPolynomial m p, _, Control m, fun _ => inferInstance, compile m,
    control_card m, compile_correct m L p hdec⟩

end JointGeometry.CounterMachine.Simulation
