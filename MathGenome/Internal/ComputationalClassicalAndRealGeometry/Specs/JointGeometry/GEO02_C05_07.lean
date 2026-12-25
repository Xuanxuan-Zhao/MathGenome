import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_07_Borders
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_PolynomialDefs
import Mathlib.Logic.Equiv.Fin.Basic

namespace JointGeometry.Bareiss

open Matrix
universe u v

variable {R : Type*} [CommRing R]

/-- A successful bounded run stays successful at every sufficiently large fuel. -/
def EventuallyReturns {α : Type*} (f : ℕ → Option α) (x : α) : Prop :=
  ∃ bound, ∀ fuel ≥ bound, f fuel = some x

/-- Assemble a finite tuple, reporting failure if any component fails. -/
def collect {α : Type*} : {n : ℕ} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | _ + 1, f => do
    let head ← f 0
    let tail ← collect (fun i => f i.succ)
    pure (Fin.cons head tail)

/-- Apply a test in list order until the first positive response. -/
def firstPassing {α : Type*} (test : α → Option Bool) : List α → Option (Option α)
  | [] => some none
  | i :: is =>
    match test i with
    | none => none
    | some true => some (some i)
    | some false => firstPassing test is

def pivotRow (E : EffectiveRing R) (fuel : ℕ) {n : ℕ}
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) : Option (Option (Fin (n + 1))) :=
  firstPassing (fun i => (runCodeAt E.equal.program fuel (C i 0, E.zeroCode)).map Bool.not)
    (List.finRange (n + 1))

def swapActive {α : Type*} {n : ℕ} (r : Fin (n + 1))
    (C : Matrix (Fin (n + 1)) (Fin (n + 1)) α) :=
  C.submatrix (Equiv.swap 0 r) id

/-- Each next code is computed by two multiplications, subtraction, and exact division. -/
def updateEntry (E : EffectiveRing R) (D : EffectiveExactDivision E) (fuel : ℕ)
    {n : ℕ} (previous : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ)
    (i j : Fin n) : Option ℕ := do
  let diagonal : ℕ ← runCodeAt E.mul.program fuel (C 0 0, C i.succ j.succ)
  let offDiagonal : ℕ ← runCodeAt E.mul.program fuel (C i.succ 0, C 0 j.succ)
  let negative : ℕ ← runCodeAt E.neg.program fuel offDiagonal
  let numerator : ℕ ← runCodeAt E.add.program fuel (diagonal, negative)
  runCodeAt D.quotient.program fuel (numerator, previous)

def updateBlock (E : EffectiveRing R) (D : EffectiveExactDivision E) (fuel : ℕ)
    {n : ℕ} (previous : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ) :
    Option (Matrix (Fin n) (Fin n) ℕ) :=
  collect (fun i => collect (updateEntry E D fuel previous C i))

/-- The fuel bounds scalar subprogram evaluations. The number of elimination stages is
bounded by the dimension. A swap contributes a negation on return from the recursion. -/
def runBareiss (E : EffectiveRing R) (D : EffectiveExactDivision E) (fuel : ℕ) :
    {n : ℕ} → ℕ → Matrix (Fin n) (Fin n) ℕ → Option ℕ
  | 0, previous, _ => some previous
  | _ + 1, previous, C => do
    match ← pivotRow E fuel C with
    | none => pure E.zeroCode
    | some r =>
      let B := swapActive r C
      let next ← updateBlock E D fuel previous B
      let result ← runBareiss E D fuel (B 0 0) next
      if r = 0 then pure result else runCodeAt E.neg.program fuel result

/-- The leading indices are unchanged, and the active indices are swapped only on rows. -/
def swapMatrix {l : Type*} {n : ℕ} (r : Fin (n + 1))
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R) :=
  A.submatrix (Equiv.sumCongr (Equiv.refl l) (Equiv.swap 0 r)) id

/-- Move the pivot position from the front of the active indices to the end of the
leading indices. This is just a simultaneous reindexing of the rows and columns. -/
def advanceEquiv (l : Type*) (n : ℕ) :
    (l ⊕ Fin 1) ⊕ Fin n ≃ l ⊕ Fin (n + 1) :=
  (Equiv.sumAssoc l (Fin 1) (Fin n)).trans
    (Equiv.sumCongr (Equiv.refl l) ((finSumFinEquiv : Fin 1 ⊕ Fin n ≃ Fin (1 + n)).trans
      (finCongr (Nat.add_comm 1 n))))

def advanceMatrix {l : Type*} {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R) :=
  A.submatrix (advanceEquiv l n) (advanceEquiv l n)

/-- An active block represents the bordered minors of the current row-permuted matrix,
and the previous code represents its nonzero leading determinant. -/
def StageInvariant (E : EffectiveRing R) {l : Type*} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin n) (l ⊕ Fin n) R)
    (previous : ℕ) (C : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  E.decode previous = some (A.submatrix Sum.inl Sum.inl).det ∧
  (A.submatrix Sum.inl Sum.inl).det ≠ 0 ∧
  ∀ i j, E.decode (C i j) = some (borderedMinor A i j)

namespace Specs

def exactStep : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (E : EffectiveRing R) (D : EffectiveExactDivision E)
    {l : Type v} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R)
    (previous : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ),
    StageInvariant E A previous C →
    E.toScalarCoding.value (C 0 0) ≠ 0 →
    ∃ next, EventuallyReturns (fun f => updateBlock E D f previous C) next ∧
      StageInvariant E (advanceMatrix A) (C 0 0) next ∧
      ∀ i j : Fin n, E.toScalarCoding.value previous * E.toScalarCoding.value (next i j) =
        E.toScalarCoding.value (C 0 0) * E.toScalarCoding.value (C i.succ j.succ) -
        E.toScalarCoding.value (C i.succ 0) * E.toScalarCoding.value (C 0 j.succ)

def zeroColumn : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (E : EffectiveRing R)
    {l : Type v} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R)
    (previous : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ),
    StageInvariant E A previous C →
    (∀ i, E.toScalarCoding.value (C i 0) = 0) → A.det = 0

def determinantComputation : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (E : EffectiveRing R) (D : EffectiveExactDivision E)
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ),
    (∀ i j, E.toScalarCoding.Valid (C i j)) →
    ∃ output, EventuallyReturns (fun f => runBareiss E D f E.oneCode C) output ∧
      E.decode output = some (C.map E.toScalarCoding.value).det

def correctEvaluation : Prop :=
  ∀ {R : Type u} [CommRing R] [IsDomain R] (E : EffectiveRing R) (D : EffectiveExactDivision E)
    {n : ℕ} (C : Matrix (Fin n) (Fin n) ℕ),
    (∀ i j, E.toScalarCoding.Valid (C i j)) →
    ∀ fuel output, runBareiss E D fuel E.oneCode C = some output →
      E.decode output = some (C.map E.toScalarCoding.value).det

def pivotedInvariant : Prop :=
  ∀ {R : Type u} [CommRing R] (E : EffectiveRing R)
    {l : Type v} [Fintype l] [DecidableEq l] {n : ℕ}
    (A : Matrix (l ⊕ Fin (n + 1)) (l ⊕ Fin (n + 1)) R)
    (previous : ℕ) (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℕ),
    StageInvariant E A previous C →
    ∀ r, StageInvariant E (swapMatrix r A) previous (swapActive r C) ∧
      (swapMatrix r A).det = if r = 0 then A.det else -A.det

end Specs
end JointGeometry.Bareiss
