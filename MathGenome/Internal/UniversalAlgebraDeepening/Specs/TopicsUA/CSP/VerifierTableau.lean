import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.CSP.TimeModel
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic

namespace TopicsUA.CSP.Tableau

open TimeModelSpec (Word readUnary pairWords decisionBit)
open Turing TM2

inductive Formula (ι : Type) where
  | var (i : ι)
  | constant (b : Bool)
  | not (e : Formula ι)
  | and (left right : Formula ι)

namespace Formula

variable {ι κ : Type}

def eval (a : ι → Bool) : Formula ι → Bool
  | .var i => a i
  | .constant b => b
  | .not e => !eval a e
  | .and left right => eval a left && eval a right

def map (f : ι → κ) : Formula ι → Formula κ
  | .var i => .var (f i)
  | .constant b => .constant b
  | .not e => .not (map f e)
  | .and left right => .and (map f left) (map f right)

@[simp] theorem eval_map (f : ι → κ) (a : κ → Bool) (e : Formula ι) :
    (e.map f).eval a = e.eval (a ∘ f) := by
  induction e <;> simp_all [map, eval]

def or (x y : Formula ι) : Formula ι := .not (.and (.not x) (.not y))

def any : List (Formula ι) → Formula ι
  | [] => .constant false
  | p :: ps => p.or (any ps)

def all : List (Formula ι) → Formula ι
  | [] => .constant true
  | p :: ps => .and p (all ps)

def select (control yes no : Formula ι) : Formula ι :=
  (Formula.and control yes).or (Formula.and (.not control) no)

@[simp] theorem eval_or (a : ι → Bool) (x y : Formula ι) :
    (x.or y).eval a = (x.eval a || y.eval a) := by
  simp [or, eval, Bool.not_and]

@[simp] theorem eval_select (a : ι → Bool) (p x y : Formula ι) :
    (select p x y).eval a = (bif p.eval a then x.eval a else y.eval a) := by
  cases h : p.eval a <;> simp [select, eval, h]

@[simp] theorem eval_any (a : ι → Bool) (xs : List (Formula ι)) :
    (any xs).eval a = true ↔ ∃ x ∈ xs, x.eval a = true := by
  induction xs with
  | nil => simp [any, eval]
  | cons x xs ih =>
    simp only [any, eval_or, Bool.or_eq_true, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨y, hy, hy'⟩)
      · exact ⟨x, Or.inl rfl, h⟩
      · exact ⟨y, Or.inr hy, hy'⟩
    · rintro ⟨y, rfl | hy, hy'⟩
      · exact Or.inl hy'
      · exact Or.inr ⟨y, hy, hy'⟩

@[simp] theorem eval_all (a : ι → Bool) (xs : List (Formula ι)) :
    (all xs).eval a = true ↔ ∀ x ∈ xs, x.eval a = true := by
  induction xs with
  | nil => simp [all, eval]
  | cons x xs ih => simp [all, eval, ih]

def nodeCount : Formula ι → Nat
  | .var _ => 1
  | .constant _ => 1
  | .not e => e.nodeCount + 1
  | .and left right => left.nodeCount + right.nodeCount + 1

@[simp] theorem nodeCount_map (f : ι → κ) (e : Formula ι) :
    (e.map f).nodeCount = e.nodeCount := by
  induction e <;> simp_all [map, nodeCount]

def Bounded (limit : Nat) : Formula Nat → Prop
  | .var i => i < limit
  | .constant _ => True
  | .not p => p.Bounded limit
  | .and p q => p.Bounded limit ∧ q.Bounded limit

def restrict {limit : Nat} (e : Formula Nat) (h : e.Bounded limit) : Formula (Fin limit) :=
  match e with
  | .var i => .var ⟨i, h⟩
  | .constant b => .constant b
  | .not e => .not (e.restrict h)
  | .and e f => .and (e.restrict h.1) (f.restrict h.2)

end Formula

abbrev Reference (inputs width : Nat) := Fin inputs ⊕ Fin width

/-- Row zero initializes the registers. Each of the next `steps` rows uses
the same transition rule with references relative to the preceding row.
The final singleton row reads the result. -/
structure Schedule (inputs : Nat) where
  width : Nat
  steps : Nat
  initial : Fin width → Formula (Fin inputs)
  transition : Fin width → Formula (Fin width)
  output : Formula (Reference inputs width)

namespace Schedule

variable {inputs : Nat} (s : Schedule inputs)

def depth : Nat := s.steps + 2

/-- The order for emission is the natural order of row numbers, then slot indices. -/
def row (r : Nat) : List (Formula (Reference inputs s.width)) :=
  if r = 0 then List.ofFn (fun i => (s.initial i).map Sum.inl)
  else if r ≤ s.steps then List.ofFn (fun i => (s.transition i).map Sum.inr)
  else if r = s.steps + 1 then [s.output]
  else []

def nodes : Nat :=
  (List.ofFn fun i => (s.initial i).nodeCount).sum +
  s.steps * (List.ofFn fun i => (s.transition i).nodeCount).sum +
  s.output.nodeCount

def values (a : Fin inputs → Bool) : Nat → Fin s.width → Bool
  | 0 => fun i => (s.initial i).eval a
  | t + 1 => fun i => (s.transition i).eval (values a t)

def evaluate (a : Fin inputs → Bool) : Bool :=
  s.output.eval (Sum.elim a (s.values a s.steps))

/-- A common polynomial majorizes every emitted row width, depth, total node
count, and both kinds of reference position. -/
def BoundedBy (n : Nat) (p : Polynomial Nat) : Prop :=
  s.width ≤ p.eval n ∧ 1 ≤ p.eval n ∧ s.depth ≤ p.eval n ∧
    s.nodes ≤ p.eval n ∧ inputs ≤ p.eval n

end Schedule

def markers (b : Nat) (a : Nat → Bool) : Word :=
  List.ofFn (fun i : Fin (b + 1) => a i.val)

def payload (b : Nat) (a : Nat → Bool) : Word :=
  List.ofFn (fun i : Fin b => a (b + 1 + i.val))

def paddedCertificate (b : Nat) (a : Nat → Bool) : Option Word := do
  let (used, _) ← readUnary (markers b a)
  if used ≤ b then some ((payload b a).take used) else none

def expectedOutput (verify : Word → Bool) (b : Nat) (w : Word) (a : Nat → Bool) : Bool :=
  match paddedCertificate b a with
  | none => false
  | some c => verify (pairWords w c)

def inputCount (q : Polynomial Nat) (w : Word) : Nat := 2 * q.eval w.length + 1

/-- Extend a finite assignment outside its domain. The padding parser only
uses positions strictly within the domain. -/
def extend {n : Nat} (a : Fin n → Bool) (i : Nat) : Bool :=
  if h : i < n then a ⟨i, h⟩ else false

def pushBound {K : Type} {Γ : K → Type} {Λ σ : Type} : Stmt Γ Λ σ → Nat
  | .push _ _ next => pushBound next + 1
  | .peek _ _ next | .pop _ _ next | .load _ next => pushBound next
  | .branch _ left right => max (pushBound left) (pushBound right)
  | .goto _ | .halt => 0

def pushPerStep (tm : FinTM2) : Nat :=
  letI := tm.ΛFin
  Finset.univ.sup fun l => pushBound (tm.m l)

noncomputable def timeBound (time q : Polynomial Nat) : Polynomial Nat :=
  time.comp (Polynomial.C 2 * Polynomial.X + 1 + q)

noncomputable def stackWindow (tm : FinTM2) (time q : Polynomial Nat) : Polynomial Nat :=
  Polynomial.C 2 * Polynomial.X + 1 + q + Polynomial.C (pushPerStep tm) * timeBound time q


attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

abbrev Slot (tm : FinTM2) (window : Nat) :=
  (Option tm.Λ ⊕ tm.σ) ⊕ (Fin window × (Σ k, Option (tm.Γ k)))

def registerCount (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (window : Nat) : Nat :=
  Fintype.card (Option tm.Λ ⊕ tm.σ) + window * Fintype.card (Σ k, Option (tm.Γ k))

/-- The enumerations of controls and lanes are fixed independently of the
window. A cell is indexed by its position followed by its lane number. -/
noncomputable def slotIndex (tm : FinTM2) [∀ k, Fintype (tm.Γ k)] (window : Nat) :
    Slot tm window ≃ Fin (registerCount tm window) :=
  (Equiv.sumCongr (Fintype.equivFin _)
    (((Equiv.refl (Fin window)).prodCongr (Fintype.equivFin _)).trans finProdFinEquiv)).trans
    finSumFinEquiv

namespace StackSimulation

/-- Halted configurations remain fixed during subsequent circuit rows. -/
def paddedStep (tm : FinTM2) (c : tm.Cfg) : tm.Cfg := (tm.step c).getD c

end StackSimulation

namespace SymbolicStep

noncomputable section

variable {ι : Type}

/-- One wire for each possible value. Exactly the wire for the current value
is true when evaluated on a represented configuration. -/
abbrev Signal (ι α : Type) := α → Formula ι

def constant {α : Type} [DecidableEq α] (x : α) : Signal ι α :=
  fun a => .constant (decide (a = x))

def map {α β : Type} [Fintype α] [DecidableEq β] (f : α → β) (input : Signal ι α) :
    Signal ι β := fun b => Formula.any (Finset.univ.toList.map fun a =>
      .and (input a) (.constant (decide (b = f a))))

def map₂ {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq γ]
    (f : α → β → γ) (x : Signal ι α) (y : Signal ι β) : Signal ι γ :=
  map (fun p : α × β => f p.1 p.2) (fun p => .and (x p.1) (y p.2))

def choose {α : Type} (p : Formula ι) (x y : Signal ι α) : Signal ι α :=
  fun a => Formula.select p (x a) (y a)

def multiplex {α β : Type} [Fintype α] (key : Signal ι α) (table : α → Signal ι β) :
    Signal ι β := fun b => Formula.any (Finset.univ.toList.map fun a =>
      .and (key a) (table a b))

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {width : Nat}

abbrev SignalCells (ι : Type) (Γ : K → Type) (width : Nat) :=
  ∀ k, Fin width → Signal ι (Option (Γ k))

structure SymbolicFrame (ι : Type) (Γ : K → Type) (Λ σ : Type) (width : Nat) where
  label : Signal ι (Option Λ)
  control : Signal ι σ
  cells : SignalCells ι Γ width

variable [DecidableEq K] [Fintype σ] [DecidableEq σ] [DecidableEq Λ]
variable [∀ k, Fintype (Γ k)] [∀ k, DecidableEq (Γ k)]

def readHead (cells : SignalCells ι Γ width) (k : K) : Signal ι (Option (Γ k)) :=
  if h : 0 < width then cells k ⟨0, h⟩ else constant none

def pushTrack (cells : SignalCells ι Γ width) (k : K) (x : Signal ι (Option (Γ k))) :
    SignalCells ι Γ width :=
  Function.update cells k (fun i =>
    if i.val = 0 then x else cells k ⟨i.val - 1, by omega⟩)

def popTrack (cells : SignalCells ι Γ width) (k : K) : SignalCells ι Γ width :=
  Function.update cells k (fun i =>
    if h : i.val + 1 < width then cells k ⟨i.val + 1, h⟩ else constant none)

def chooseFrame (p : Formula ι) (x y : SymbolicFrame ι Γ Λ σ width) :
    SymbolicFrame ι Γ Λ σ width :=
  ⟨choose p x.label y.label, choose p x.control y.control,
    fun k i => choose p (x.cells k i) (y.cells k i)⟩

/-- This expands a fixed statement tree into elementary Boolean formulas.
The stack positions are explicit inputs, and every push/pop only redirects
each position to a neighboring wire (or inserts one symbol at the endpoint). -/
def encodeAux : Turing.TM2.Stmt Γ Λ σ → Signal ι σ → SignalCells ι Γ width →
    SymbolicFrame ι Γ Λ σ width
  | .push k f next, v, cells => encodeAux next v (pushTrack cells k (map (some ∘ f) v))
  | .peek k f next, v, cells => encodeAux next (map₂ f v (readHead cells k)) cells
  | .pop k f next, v, cells =>
    encodeAux next (map₂ f v (readHead cells k)) (popTrack cells k)
  | .load f next, v, cells => encodeAux next (map f v) cells
  | .branch f left right, v, cells =>
    chooseFrame (map f v true) (encodeAux left v cells) (encodeAux right v cells)
  | .goto f, v, cells => ⟨map (some ∘ f) v, v, cells⟩
  | .halt, v, cells => ⟨constant none, v, cells⟩

variable [Fintype Λ]

/-- A complete circuit row. The halt label selects an unchanged copy. -/
def encodeStep (program : Λ → Turing.TM2.Stmt Γ Λ σ) (x : SymbolicFrame ι Γ Λ σ width) :
    SymbolicFrame ι Γ Λ σ width :=
  let candidates := fun l : Option Λ => match l with
    | none => x
    | some p => encodeAux (program p) x.control x.cells
  ⟨multiplex x.label (fun l => (candidates l).label),
   multiplex x.label (fun l => (candidates l).control),
   fun k i => multiplex x.label (fun l => (candidates l).cells k i)⟩

end

end SymbolicStep

namespace RegisterSignals

open SymbolicStep

variable {K : Type} {Γ : K → Type} {Λ σ : Type} {width : Nat}

abbrev Address (Γ : K → Type) (Λ σ : Type) (width : Nat) :=
  (Option Λ ⊕ σ) ⊕ (Fin width × (Σ k, Option (Γ k)))

def formulasOf {ι : Type} (x : SymbolicFrame ι Γ Λ σ width) : Address Γ Λ σ width → Formula ι
  | .inl (.inl l) => x.label l
  | .inl (.inr v) => x.control v
  | .inr (i, ⟨k, a⟩) => x.cells k i a

def symbolicOf {ι : Type} (x : Address Γ Λ σ width → Formula ι) :
    SymbolicFrame ι Γ Λ σ width :=
  ⟨fun l => x (.inl (.inl l)), fun v => x (.inl (.inr v)), fun k i a => x (.inr (i, ⟨k, a⟩))⟩

end RegisterSignals

namespace CertificateSignals

def flagPrefix (n : Nat) : Formula Nat :=
  Formula.all ((List.range n).map Formula.var)

private theorem all_vars_bounded (capacity : Nat) (xs : List (Formula Nat))
    (h : ∀ x ∈ xs, x.Bounded capacity) : (Formula.all xs).Bounded capacity := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact ⟨h x (by simp), ih (fun y hy => h y (by simp [hy]))⟩

theorem prefix_bounded {n capacity : Nat} (h : n ≤ capacity) :
    (flagPrefix n).Bounded capacity := by
  apply all_vars_bounded
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  exact (List.mem_range.mp hi).trans_le h

end CertificateSignals

namespace VerifierBuilder

open SymbolicStep RegisterSignals CertificateSignals

noncomputable section

-- These equalities compare fixed finite tables in the machine description.
@[instance_reducible] def labelDecidableEq (tm : FinTM2) : DecidableEq tm.Λ := Classical.decEq _
@[instance_reducible] def stateDecidableEq (tm : FinTM2) : DecidableEq tm.σ := Classical.decEq _
@[instance_reducible] def alphabetDecidableEq (tm : FinTM2) : ∀ k, DecidableEq (tm.Γ k) :=
  fun _ => Classical.decEq _

attribute [local instance] labelDecidableEq stateDecidableEq alphabetDecidableEq

variable {verify : Word → Bool} (m : TM2ComputableInPolyTime id decisionBit verify)

def inputSignal {α : Type} [DecidableEq α] (symbol : Bool → α) (wire : Nat) :
    Signal Nat α :=
  choose (.var wire) (constant (symbol true)) (constant (symbol false))

def startCell (bound : Nat) (w : Word) (k : m.tm.K) (i : Nat) :
    Signal Nat (Option (m.tm.Γ k)) :=
  if h : k = m.tm.k₀ then
    let code := fun b => some (h.symm ▸ m.inputAlphabet.invFun b)
    let fixed := pairWords w []
    if i < fixed.length then
      constant (code (fixed[i]?.getD false))
    else
      let j := i - fixed.length
      if j < bound then
        choose (flagPrefix (j + 1)) (inputSignal code (bound + 1 + j)) (constant none)
      else constant none
  else constant none

private theorem select_bounded {cap : Nat} {p x y : Formula Nat}
    (hp : p.Bounded cap) (hx : x.Bounded cap) (hy : y.Bounded cap) :
    (Formula.select p x y).Bounded cap := ⟨⟨hp, hx⟩, hp, hy⟩

private theorem startCell_bounded (bound : Nat) (w : Word) (k : m.tm.K) (i : Nat)
    (t : Option (m.tm.Γ k)) :
    ((startCell m bound w k i) t).Bounded (2 * bound + 1) := by
  unfold startCell
  split
  · dsimp only
    split
    · trivial
    · split
      · apply select_bounded (prefix_bounded (by omega))
        · apply select_bounded
          · change bound + 1 + (i - (pairWords w []).length) < 2 * bound + 1
            omega
          · trivial
          · trivial
        · trivial
      · trivial
  · trivial

def startFormulas (bound : Nat) (w : Word) (width : Nat) :
    Address m.tm.Γ m.tm.Λ m.tm.σ width → Formula Nat :=
  formulasOf
    ⟨constant (some m.tm.main), constant m.tm.initialState,
      fun k i => startCell m bound w k i.val⟩

theorem startFormulas_bounded (bound : Nat) (w : Word) (width : Nat)
    (r : Address m.tm.Γ m.tm.Λ m.tm.σ width) :
    (startFormulas m bound w width r).Bounded (2 * bound + 1) := by
  rcases r with ((l | v) | ⟨i, ⟨k, b⟩⟩)
  · trivial
  · trivial
  · exact startCell_bounded m bound w k i.val b

variable [∀ k, Fintype (m.tm.Γ k)]

/-- Initial formula for a slot in the fixed arithmetic ordering. -/
def initialRow (bound : Nat) (w : Word) (window : Nat) (i : Fin (registerCount m.tm window)) :
    Formula (Fin (2 * bound + 1)) :=
  (startFormulas m bound w window ((slotIndex m.tm window).symm i)).restrict
    (startFormulas_bounded m bound w window _)

/-- Rewrite each one-hot register reference to a slot of the preceding row. -/
def transitionRow (window : Nat) (i : Fin (registerCount m.tm window)) :
    Formula (Fin (registerCount m.tm window)) :=
  formulasOf (encodeStep m.tm.m (symbolicOf (fun r => .var (slotIndex m.tm window r))))
    ((slotIndex m.tm window).symm i)

omit [∀ k, Fintype (m.tm.Γ k)] in
/-- The stack window includes a position for the verifier's output bit. -/
theorem stackWindow_positive (q : Polynomial Nat) (n : Nat) :
    0 < (stackWindow m.tm m.time q).eval n := by
  simp only [stackWindow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one]
  omega

/-- Guard against an unterminated length, and read the single encoded output bit. -/
def outputRow (bound window : Nat) (h : 0 < window) :
    Formula (Reference (2 * bound + 1) (registerCount m.tm window)) :=
  .and
    (.not (((flagPrefix (bound + 1)).restrict
      (prefix_bounded (by omega : bound + 1 ≤ 2 * bound + 1))).map Sum.inl))
    (.var (.inr (slotIndex m.tm window
      (.inr (⟨0, h⟩, ⟨m.tm.k₁, some (m.outputAlphabet.invFun true)⟩)))))

def build (q : Polynomial Nat) (w : Word) : Schedule (inputCount q w) :=
  let b := q.eval w.length
  let window := (stackWindow m.tm m.time q).eval w.length
  ⟨registerCount m.tm window, (timeBound m.time q).eval w.length,
    initialRow m b w window, transitionRow m window,
    outputRow m b window (stackWindow_positive m q w.length)⟩

end

end VerifierBuilder

/-- The one-hot meaning of a slot in the actual configuration. -/
def configurationBit (tm : FinTM2) {window : Nat} (c : tm.Cfg) : Slot tm window → Prop
  | .inl (.inl l) => l = c.l
  | .inl (.inr v) => v = c.var
  | .inr (i, ⟨k, a⟩) => a = (c.stk k)[i.val]?

structure Compiler (q : Polynomial Nat) (verify : Word → Bool)
    (m : TM2ComputableInPolyTime id decisionBit verify) [∀ k, Fintype (m.tm.Γ k)] where
  build : ∀ w : Word, Schedule (inputCount q w)
  /-- Fix the emitted syntax, including the references and the final guard. -/
  build_eq : ∀ w, build w = VerifierBuilder.build m q w
  width_eq : ∀ w, (build w).width =
    registerCount m.tm ((stackWindow m.tm m.time q).eval w.length)
  steps_eq : ∀ w, (build w).steps = (timeBound m.time q).eval w.length
  /-- On a valid padding, every configuration row simulates the exact paired
  input, and an already halted configuration remains unchanged. -/
  rows_correct : ∀ (w : Word) (a : Fin (inputCount q w) → Bool) (c : Word)
    (t : Nat) (r : Slot m.tm ((stackWindow m.tm m.time q).eval w.length)),
    paddedCertificate (q.eval w.length) (extend a) = some c →
    t ≤ (build w).steps →
    ((build w).values a t
      (Fin.cast (width_eq w).symm (slotIndex m.tm ((stackWindow m.tm m.time q).eval w.length) r)) =
        true ↔
      configurationBit m.tm
        ((StackSimulation.paddedStep m.tm)^[t]
          (initList m.tm ((pairWords w c).map m.inputAlphabet.invFun))) r)
  correct : ∀ w a, (build w).evaluate a = expectedOutput verify (q.eval w.length) w (extend a)
  polynomial : ∃ p : Polynomial Nat, ∀ w, (build w).BoundedBy w.length p

def VerifierCompilation : Prop :=
  ∀ (q : Polynomial Nat) (verify : Word → Bool)
    (m : TM2ComputableInPolyTime id decisionBit verify)
    (alphabets : ∀ k, Fintype (m.tm.Γ k)),
    letI := alphabets
    Nonempty (Compiler q verify m)

end TopicsUA.CSP.Tableau
