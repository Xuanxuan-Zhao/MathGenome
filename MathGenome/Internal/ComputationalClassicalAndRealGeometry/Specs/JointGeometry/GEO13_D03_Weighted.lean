import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Matrix.Symmetric

open scoped BigOperators

namespace JointGeometry.WeightedPSD

def quadratic {ι K : Type*} [Fintype ι] [CommRing K]
    (A : Matrix ι ι K) (x : ι → K) : K :=
  ∑ i, ∑ j, x i * A i j * x j

def Nonnegative {ι K : Type*} [Fintype ι] [CommRing K] [LE K]
    (A : Matrix ι ι K) : Prop :=
  ∀ x, 0 ≤ quadratic A x

def trailing {K : Type*} {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    Matrix (Fin n) (Fin n) K :=
  A.submatrix Fin.succ Fin.succ

def schur {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Matrix (Fin n) (Fin n) K :=
  fun i j ↦ A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0

def shift {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (x : Fin n → K) : K :=
  ∑ j, (A 0 j.succ / A 0 0) * x j

/-- Weights and coefficients of the linear forms, with zero weights allowed. -/
abbrev Certificate (K : Type*) (n : ℕ) :=
  (Fin n → K) × Matrix (Fin n) (Fin n) K

def Certificate.Valid {ι K : Type*} [Fintype ι] [CommRing K] [LE K] {n : ℕ}
    (c : (Fin n → K) × Matrix (Fin n) ι K) (A : Matrix ι ι K) : Prop :=
  (∀ k, 0 ≤ c.1 k) ∧
    ∀ x, quadratic A x = ∑ k, c.1 k * (∑ j, c.2 k j * x j) ^ 2

def prepend {K : Type*} [Zero K] {n : ℕ} (w : K) (v : Fin (n + 1) → K)
    (c : Certificate K n) : Certificate K (n + 1) :=
  (Fin.cons w c.1, Fin.cons v (fun k ↦ Fin.cons 0 (c.2 k)))

/-- One call per dimension, with exactly one smaller block in either recursive branch. -/
def elimination {K : Type*} [Field K] [LinearOrder K] :
    (n : ℕ) → Matrix (Fin n) (Fin n) K → Option (Certificate K n)
  | 0, _ => some (Fin.elim0, Fin.elim0)
  | n + 1, A =>
    if A 0 0 < 0 then none
    else if A 0 0 = 0 then
      if ∀ j : Fin n, A 0 j.succ = 0 then
        (elimination n (trailing A)).map (prepend 0 0)
      else none
    else
      (elimination n (schur A)).map
        (prepend (A 0 0) (Fin.cons 1 (fun j ↦ A 0 j.succ / A 0 0)))

def Certificate.ratCast (K : Type*) [Field K] {n : ℕ} (c : Certificate ℚ n) :
    Certificate K n :=
  (fun i ↦ (c.1 i : K), c.2.map (fun r : ℚ ↦ (r : K)))

/-- The completed first coordinate and the unchanged trailing coordinates
parametrize all vectors. -/
def pivotCoordinates {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) :
    K × (Fin n → K) ≃ (Fin (n + 1) → K) where
  toFun p := Fin.cons (p.1 - shift A p.2) p.2
  invFun y := (y 0 + shift A (Fin.tail y), Fin.tail y)
  left_inv p := by rcases p with ⟨t, x⟩; simp
  right_inv y := by simp

def rationalTest {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Bool :=
  (elimination n A).isSome

end JointGeometry.WeightedPSD

namespace Specs.JointGeometry.WeightedPSD

open _root_.JointGeometry.WeightedPSD

universe u v

def EliminateType :=
  ∀ {K : Type u} [Field K] [LinearOrder K],
    (n : ℕ) → Matrix (Fin n) (Fin n) K → Option (Certificate K n)

def eliminateValue : EliminateType := @elimination

def CheckRatType :=
  {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → Bool

def checkRatValue : CheckRatType := @rationalTest

def NegativePivot : Prop :=
  ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K},
  A 0 0 < 0 → ¬ Nonnegative A

def ZeroPivot : Prop :=
  ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K},
  A.IsSymm → A 0 0 = 0 →
    (Nonnegative A ↔ (∀ j, A 0 j = 0) ∧ Nonnegative (trailing A))

def Completion : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K},
  A.IsSymm → A 0 0 ≠ 0 →
    ∀ (t : K) (x : Fin n → K),
      quadratic A (pivotCoordinates A (t, x)) =
        A 0 0 * t ^ 2 + quadratic (schur A) x

def PositivePivot : Prop :=
  ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) K},
  A.IsSymm → 0 < A 0 0 → (Nonnegative A ↔ Nonnegative (schur A))

def CertificateCorrect : Prop :=
  ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K},
  A.IsSymm → ∀ c, elimination n A = some c → Certificate.Valid c A

def ExactTest : Prop :=
  ∀ {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) K},
  A.IsSymm → ((elimination n A).isSome = true ↔ Nonnegative A)

def FiniteDecomposition : Prop :=
  ∀ {ι : Type v} [Fintype ι] {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix ι ι K},
  A.IsSymm → (Nonnegative A ↔
    ∃ c : (Fin (Fintype.card ι) → K) × Matrix (Fin (Fintype.card ι)) ι K,
      Certificate.Valid c A)

def ExactRational : Prop :=
  ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ},
  A.IsSymm → (rationalTest A = true ↔ Nonnegative (A.map (fun r : ℚ ↦ (r : K))))

def RationalCertificate : Prop :=
  ∀ (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℚ} {c : Certificate ℚ n},
  A.IsSymm → elimination n A = some c →
    Certificate.Valid (c.ratCast K) (A.map (fun r : ℚ ↦ (r : K)))

end Specs.JointGeometry.WeightedPSD
