import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

namespace JointGeometry.GEO02.IncrementalLinear

variable {K : Type*} [Field K]

abbrev Code (E : JointGeometry.EffectiveField K) :=
  {a : ℕ // E.toScalarCoding.Valid a}

def value {E : JointGeometry.EffectiveField K} (a : Code E) : K :=
  E.toScalarCoding.value a.1

def zero (E : JointGeometry.EffectiveField K) : Code E :=
  ⟨E.zeroCode, 0, E.zero_correct⟩

abbrev Meter (α : Type*) := α × ℕ

def Meter.bind (a : Meter α) (f : α → Meter β) : Meter β :=
  let b := f a.1
  (b.1, a.2 + b.2)

/-- Evaluate and store every entry once, adding the scalar call counts. -/
def tabulate (f : Fin n → Meter α) : Meter (Vector α n) :=
  let entries := Vector.ofFn f
  (entries.map Prod.fst, (entries.toList.map Prod.snd).sum)

def add {E : JointGeometry.EffectiveField K} (a b : Code E) : Meter (Code E) :=
  let r := E.add.run (a.1, b.1) ⟨a.2, b.2⟩
  (⟨r.1, _, r.2⟩, 1)

def neg {E : JointGeometry.EffectiveField K} (a : Code E) : Meter (Code E) :=
  let r := E.neg.run a.1 a.2
  (⟨r.1, _, r.2⟩, 1)

def mul {E : JointGeometry.EffectiveField K} (a b : Code E) : Meter (Code E) :=
  let r := E.mul.run (a.1, b.1) ⟨a.2, b.2⟩
  (⟨r.1, _, r.2⟩, 1)

def inv {E : JointGeometry.EffectiveField K} (a : Code E) (h : value a ≠ 0) :
    Meter (Code E) :=
  let r := E.inv.run a.1 ⟨a.2, h⟩
  (⟨r.1, _, r.2⟩, 1)

def testZero {E : JointGeometry.EffectiveField K} (a : Code E) :
    Meter {b : Bool // b = true ↔ value a = 0} :=
  let r := E.equal.run (a.1, E.zeroCode) ⟨a.2, (zero E).2⟩
  (⟨r.1, by simpa [value, JointGeometry.ScalarCoding.value, E.zero_correct] using r.2⟩, 1)

def vectorValue {E : JointGeometry.EffectiveField K} (v : Vector (Code E) n) :
    Fin n → K := fun i => value v[i]

structure Row (E : JointGeometry.EffectiveField K) (D r : ℕ) where
  pivot : Fin D
  column : Vector (Code E) D
  transform : Vector (Code E) r

structure State (E : JointGeometry.EffectiveField K) (D r : ℕ) where
  columns : Fin r → Vector (Code E) D
  rows : List (Row E D r)

def empty (E : JointGeometry.EffectiveField K) (D : ℕ) : State E D 0 :=
  ⟨Fin.elim0, []⟩

def combination (columns : Fin r → Fin D → K) (c : Fin r → K) : Fin D → K :=
  ∑ i, c i • columns i

def rowSet {E : JointGeometry.EffectiveField K} (rows : List (Row E D r)) :
    Set (Fin D → K) :=
  {v | ∃ row ∈ rows, vectorValue row.column = v}

/-- In insertion order, each pivot is one and later columns vanish at earlier pivots.
Ordering coordinates by the pivot list puts the stored columns in echelon form.
The transformations express the echelon columns in the original accepted columns. -/
def Valid {E : JointGeometry.EffectiveField K} (s : State E D r) : Prop :=
  let columns := vectorValue ∘ s.columns
  s.rows.length = r ∧
  LinearIndependent K columns ∧
  (∀ row ∈ s.rows, vectorValue row.column row.pivot = 1 ∧
    vectorValue row.column = combination columns (vectorValue row.transform)) ∧
  s.rows.Pairwise (fun a b => vectorValue b.column a.pivot = 0) ∧
  ∀ i, columns i ∈ Submodule.span K (rowSet s.rows)

abbrev Accumulator (E : JointGeometry.EffectiveField K) (D r : ℕ) :=
  Vector (Code E) D × Vector (Code E) r

/-- Subtract the pivot multiple from the residual and add its original-column coefficients. -/
def eliminate {E : JointGeometry.EffectiveField K} (a : Accumulator E D r)
    (row : Row E D r) : Meter (Accumulator E D r) :=
  let t := a.1[row.pivot]
  (neg t).bind fun nt =>
    (tabulate fun i => (mul nt row.column[i]).bind fun x => add a.1[i] x).bind fun v =>
      (tabulate fun j => (mul t row.transform[j]).bind fun x => add a.2[j] x).bind fun c =>
        ((v, c), 0)

/-- Structurally recurse over the stored rows. The only scalar computations are
verified calls to the effective field operations. -/
def reduce {E : JointGeometry.EffectiveField K} :
    List (Row E D r) → Accumulator E D r → Meter (Accumulator E D r)
  | [], a => (a, 0)
  | row :: rows, a => (eliminate a row).bind (reduce rows)

def findPivot {E : JointGeometry.EffectiveField K} (v : Vector (Code E) D) :
    List (Fin D) → Meter (Option {i : Fin D // vectorValue v i ≠ 0})
  | [] => (none, 0)
  | i :: is => (testZero v[i]).bind fun b =>
      if h : b.1 = true then findPivot v is
      else (some ⟨i, fun hz => h (b.2.mpr hz)⟩, 0)

def pad {E : JointGeometry.EffectiveField K} (row : Row E D r) : Row E D (r + 1) :=
  ⟨row.pivot, row.column, Vector.ofFn (Fin.lastCases (zero E) fun i => row.transform[i])⟩

def extend {E : JointGeometry.EffectiveField K} (s : State E D r)
    (w : Vector (Code E) D) (a : Accumulator E D r)
    (p : {i : Fin D // vectorValue a.1 i ≠ 0}) : Meter (State E D (r + 1)) :=
  (inv a.1[p.1] p.2).bind fun u =>
    (tabulate fun i => mul u a.1[i]).bind fun v =>
      (tabulate fun i => (neg a.2[i]).bind fun x => mul u x).bind fun c =>
        let row : Row E D (r + 1) :=
          ⟨p.1, v, Vector.ofFn (Fin.lastCases u fun j => c[j])⟩
        (⟨Fin.lastCases w s.columns, s.rows.map pad ++ [row]⟩, 0)

inductive Result (E : JointGeometry.EffectiveField K) (D r : ℕ)
  | dependent (coefficients : Vector (Code E) r)
  | inserted (state : State E D (r + 1))

/-- Each charged operation is an invocation of the indicated effective scalar procedure.
The count also includes equality tests. -/
def update {E : JointGeometry.EffectiveField K} (s : State E D r) (w : Vector (Code E) D) :
    Meter (Result E D r) :=
  (reduce s.rows (w, Vector.ofFn fun _ => zero E)).bind fun a =>
    (findPivot a.1 (List.finRange D)).bind fun p =>
      match p with
      | none => (.dependent a.2, 0)
      | some i => (extend s w a i).bind fun next => (.inserted next, 0)

def updateType :=
  ∀ {K : Type*} [Field K] {D r : ℕ} {E : JointGeometry.EffectiveField K},
    State E D r → Vector (Code E) D → Meter (Result E D r)

def Correct {E : JointGeometry.EffectiveField K} (s : State E D r) (w : Vector (Code E) D) :
    Result E D r → Prop
  | .dependent c => vectorValue w = combination (vectorValue ∘ s.columns) (vectorValue c)
  | .inserted next => Valid next ∧ next.columns = Fin.lastCases w s.columns

def emptySpec : Prop :=
  ∀ {K : Type*} [Field K] (E : JointGeometry.EffectiveField K) (D : ℕ), Valid (empty E D)

def updateSpec : Prop :=
  ∀ {K : Type*} [Field K] {E : JointGeometry.EffectiveField K} {D r : ℕ}
    (s : State E D r) (w : Vector (Code E) D), Valid s → Correct s w (update s w).1

def rankSpec : Prop :=
  ∀ {K : Type*} [Field K] {E : JointGeometry.EffectiveField K} {D r : ℕ}
    (s : State E D r), Valid s → r ≤ D

def costSpec : Prop :=
  ∃ C : ℕ, ∀ {K : Type*} [Field K] {E : JointGeometry.EffectiveField K} {D r : ℕ}
    (s : State E D r) (w : Vector (Code E) D), Valid s → 0 < D →
    (update s w).2 ≤ C * D ^ 2

def zeroDimensionSpec : Prop :=
  ∀ {K : Type*} [Field K] {E : JointGeometry.EffectiveField K} {r : ℕ}
    (s : State E 0 r) (w : Vector (Code E) 0), Valid s →
    (∃ c, update s w = (.dependent c, 0)) ∧ r = 0

end JointGeometry.GEO02.IncrementalLinear
