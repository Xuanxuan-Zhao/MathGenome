import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The block identities in the proof of Whitehead's lemma (B03). -/

noncomputable section

universe u

namespace KTheoryFoundations.Specs.ElementaryBlockFactorization

open Matrix StableLinear ElementaryGroups

variable {R : Type u} [Ring R] {n m : ℕ}

/-- Put the first block before the second block in the standard finite indexing. -/
def blockMatrix (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (C : Matrix (Fin m) (Fin n) R) (D : Matrix (Fin m) (Fin m) R) :
    Matrix (Fin (n + m)) (Fin (n + m)) R :=
  Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.fromBlocks A B C D)

/-- The upper unitriangular matrix with off-diagonal block `X`. -/
def upperBlock (X : Matrix (Fin n) (Fin n) R) : FiniteGL R (n + n) :=
  Units.map (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom
    { val := Matrix.fromBlocks 1 X 0 1
      inv := Matrix.fromBlocks 1 (-X) 0 1
      val_inv := by simp [Matrix.fromBlocks_multiply]
      inv_val := by simp [Matrix.fromBlocks_multiply] }

/-- The lower unitriangular matrix with off-diagonal block `X`. -/
def lowerBlock (X : Matrix (Fin n) (Fin n) R) : FiniteGL R (n + n) :=
  Units.map (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom
    { val := Matrix.fromBlocks 1 0 X 1
      inv := Matrix.fromBlocks 1 0 (-X) 1
      val_inv := by simp [Matrix.fromBlocks_multiply]
      inv_val := by simp [Matrix.fromBlocks_multiply] }

/-- A diagonal block sum of two invertible matrices, in standard finite indexing. -/
def blockDiagonal (g : FiniteGL R n) (h : FiniteGL R m) : FiniteGL R (n + m) :=
  Units.map (Matrix.reindexRingEquiv R finSumFinEquiv).toMonoidHom
    { val := Matrix.fromBlocks g.val 0 0 h.val
      inv := Matrix.fromBlocks g.inv 0 0 h.inv
      val_inv := by simp [Matrix.fromBlocks_multiply]
      inv_val := by simp [Matrix.fromBlocks_multiply] }

/-- The signed block interchange with entries `g` and `-g⁻¹`. -/
def whiteheadBlock (g : FiniteGL R n) : FiniteGL R (n + n) :=
  upperBlock g.val * lowerBlock (-g.inv) * upperBlock g.val

/-- A fixed enumeration of the positions of the off-diagonal block. -/
def blockPositions (n : ℕ) : List (Fin n × Fin n) := Finset.univ.toList

abbrev BlockMatrixType := ∀ {R : Type u} [Ring R] {n m : ℕ},
  Matrix (Fin n) (Fin n) R → Matrix (Fin n) (Fin m) R →
  Matrix (Fin m) (Fin n) R → Matrix (Fin m) (Fin m) R →
  Matrix (Fin (n + m)) (Fin (n + m)) R

abbrev UnitriangularBlockType := ∀ {R : Type u} [Ring R] {n : ℕ},
  Matrix (Fin n) (Fin n) R → FiniteGL R (n + n)

abbrev BlockDiagonalType := ∀ {R : Type u} [Ring R] {n m : ℕ},
  FiniteGL R n → FiniteGL R m → FiniteGL R (n + m)

abbrev WhiteheadBlockType := ∀ {R : Type u} [Ring R] {n : ℕ},
  FiniteGL R n → FiniteGL R (n + n)

def UpperBlockAdd : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R),
  upperBlock (X + Y) = upperBlock X * upperBlock Y

def LowerBlockAdd : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R),
  lowerBlock (X + Y) = lowerBlock X * lowerBlock Y

def UpperBlockFactorization : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R),
    upperBlock X = ((blockPositions n).map fun (i, j) =>
      finiteTransvection (Fin.castAdd n i) (Fin.natAdd n j)
        (fun e => Sum.inl_ne_inr (finSumFinEquiv.injective e)) (X i j)).prod

def LowerBlockFactorization : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R),
    lowerBlock X = ((blockPositions n).map fun (i, j) =>
      finiteTransvection (Fin.natAdd n i) (Fin.castAdd n j)
        (fun e => Sum.inr_ne_inl (finSumFinEquiv.injective e)) (X i j)).prod

def UpperBlockMem : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R),
  upperBlock X ∈ FiniteElementarySubgroup R (n + n)

def LowerBlockMem : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (X : Matrix (Fin n) (Fin n) R),
  lowerBlock X ∈ FiniteElementarySubgroup R (n + n)

def WhiteheadBlockVal : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (g : FiniteGL R n),
  (whiteheadBlock g).val = blockMatrix 0 g.val (-g.inv) 0

def WhiteheadBlockMem : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (g : FiniteGL R n),
  whiteheadBlock g ∈ FiniteElementarySubgroup R (n + n)

def WhiteheadBlockMulInvOne : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (g : FiniteGL R n),
  whiteheadBlock g * (whiteheadBlock (1 : FiniteGL R n))⁻¹ = blockDiagonal g g⁻¹

def BlockDiagonalInvMem : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (g : FiniteGL R n),
  blockDiagonal g g⁻¹ ∈ FiniteElementarySubgroup R (n + n)

end KTheoryFoundations.Specs.ElementaryBlockFactorization
