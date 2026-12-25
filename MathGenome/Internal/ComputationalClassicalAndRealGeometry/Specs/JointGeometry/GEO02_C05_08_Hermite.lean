import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_MatrixForms
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD

/-! Executable row Hermite reduction over the integers. -/

namespace Specs.JointGeometry.Hermite

abbrev Square (m : ℕ) := Matrix (Fin m) (Fin m) ℤ
abbrev Transform (m : ℕ) := Square m × Square m

def identity (m : ℕ) : Transform m := (1, 1)

/-- Perform the first transformation, then the second, composing inverses in reverse. -/
def followedBy {m : ℕ} (T S : Transform m) : Transform m :=
  (S.1 * T.1, T.2 * S.2)

/-- Replace rows zero and `k.succ` by the indicated linear combinations. -/
def mixRows {m n : ℕ} (k : Fin m) (a b c d : ℤ)
    (A : Matrix (Fin (m + 1)) (Fin n) ℤ) : Matrix (Fin (m + 1)) (Fin n) ℤ :=
  fun i j => Fin.cases (a * A 0 j + b * A k.succ j)
    (fun l => if l = k then c * A 0 j + d * A k.succ j else A l.succ j) i

def mix {m : ℕ} (k : Fin m) (a b c d : ℤ) : Transform (m + 1) :=
  (mixRows k a b c d 1, mixRows k d (-b) (-c) a 1)

def positiveFirst {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (j : Fin n) : Transform (m + 1) :=
  let S := Matrix.diagonal (Fin.cases (if A 0 j < 0 then -1 else 1) (fun _ => 1))
  (S, S)

def clearStep {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (j : Fin n) (k : Fin m) : Transform (m + 1) :=
  let x := A 0 j
  let y := A k.succ j
  let g : ℤ := Int.gcd x y
  if g = 0 then identity _ else
    mix k (Int.gcdA x y) (Int.gcdB x y) (-(y / g)) (x / g)

def clearColumn {m n : ℕ} (j : Fin n) :
    List (Fin m) → Matrix (Fin (m + 1)) (Fin n) ℤ → Transform (m + 1)
  | [], _ => identity _
  | k :: ks, A =>
      let T := clearStep A j k
      followedBy T (clearColumn j ks (T.1 * A))

/-- Search in increasing order of column index. -/
def firstColumn {n : ℕ} (p : Fin n → Bool) : Option (Fin n) :=
  (List.ofFn (fun i : Fin n => i)).find? p

def reduceStep {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ)
    (k : Fin m) : Transform (m + 1) :=
  match firstColumn (fun j => decide (A k.succ j ≠ 0)) with
  | none => identity _
  | some j => mix k 1 (-(A 0 j / A k.succ j)) 0 1

def reduceFirst {m n : ℕ} :
    List (Fin m) → Matrix (Fin (m + 1)) (Fin n) ℤ → Transform (m + 1)
  | [], _ => identity _
  | k :: ks, A =>
      let T := reduceStep A k
      followedBy T (reduceFirst ks (T.1 * A))

def tailRows {m n : ℕ} (A : Matrix (Fin (m + 1)) (Fin n) ℤ) :
    Matrix (Fin m) (Fin n) ℤ := fun i => A i.succ

/-- Extend a transformation of the lower rows by fixing row zero. -/
def liftSquare {m : ℕ} (T : Square m) : Square (m + 1) :=
  fun i => Fin.cases (Fin.cases 1 (fun _ => 0))
    (fun k => Fin.cases 0 (T k)) i

def liftTransform {m : ℕ} (T : Transform m) : Transform (m + 1) :=
  (liftSquare T.1, liftSquare T.2)

/-- The recursion on the row count includes matrices with either dimension zero. -/
def hermiteTransform {n : ℕ} : (m : ℕ) → Matrix (Fin m) (Fin n) ℤ → Transform m
  | 0, _ => identity 0
  | m + 1, A =>
      match firstColumn (fun j => decide (∃ i, A i j ≠ 0)) with
      | none => identity _
      | some j =>
          let S := positiveFirst A j
          let T := followedBy S (clearColumn j (List.ofFn id) (S.1 * A))
          let B := T.1 * A
          let R := liftTransform (hermiteTransform m (tailRows B))
          let W := followedBy T R
          followedBy W (reduceFirst (List.ofFn id) (W.1 * A))

structure Result (m n : ℕ) where
  H : Matrix (Fin m) (Fin n) ℤ
  U : Square m
  V : Square m

abbrev Algorithm := {m n : ℕ} → Matrix (Fin m) (Fin n) ℤ → Result m n

def rowHermite : Algorithm := fun {m _} A =>
  let T := hermiteTransform m A
  ⟨T.1 * A, T.1, T.2⟩

def rowHermiteCorrect : Prop :=
  ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    let R := rowHermite A
    MatrixForms.rowHermiteForm R.H ∧ R.H = R.U * A ∧
      R.U * R.V = 1 ∧ R.V * R.U = 1

end Specs.JointGeometry.Hermite
