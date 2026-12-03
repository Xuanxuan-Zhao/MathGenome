import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryGroups
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryBlockFactorization
import Mathlib.Algebra.Group.Submonoid.BigOperators

/-! Elementary block factorizations over an associative unital ring. -/

noncomputable section

universe u

namespace KTheoryFoundations.ElementaryBlockFactorization


open Specs.ElementaryBlockFactorization (blockPositions)

variable {R : Type u} [Ring R] {n : ℕ}

abbrev blockMatrix := @Specs.ElementaryBlockFactorization.blockMatrix
abbrev upperBlock := @Specs.ElementaryBlockFactorization.upperBlock
abbrev lowerBlock := @Specs.ElementaryBlockFactorization.lowerBlock
abbrev blockDiagonal := @Specs.ElementaryBlockFactorization.blockDiagonal
abbrev whiteheadBlock := @Specs.ElementaryBlockFactorization.whiteheadBlock

@[simp]
theorem upperBlock_zero : upperBlock (0 : Matrix (Fin n) (Fin n) R) = 1 := by
  apply Units.ext
  change Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.fromBlocks 1 0 0 1) = 1
  rw [Matrix.fromBlocks_one, map_one]

@[simp]
theorem lowerBlock_zero : lowerBlock (0 : Matrix (Fin n) (Fin n) R) = 1 := by
  apply Units.ext
  change Matrix.reindexRingEquiv R finSumFinEquiv (Matrix.fromBlocks 1 0 0 1) = 1
  rw [Matrix.fromBlocks_one, map_one]

theorem upperBlock_add (X Y : Matrix (Fin n) (Fin n) R) :
    upperBlock (X + Y) = upperBlock X * upperBlock Y := by
  apply Units.ext
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := n))
  change e (Matrix.fromBlocks 1 (X + Y) 0 1) =
    e (Matrix.fromBlocks 1 X 0 1) * e (Matrix.fromBlocks 1 Y 0 1)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp [add_comm X Y]

theorem lowerBlock_add (X Y : Matrix (Fin n) (Fin n) R) :
    lowerBlock (X + Y) = lowerBlock X * lowerBlock Y := by
  apply Units.ext
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := n))
  change e (Matrix.fromBlocks 1 0 (X + Y) 1) =
    e (Matrix.fromBlocks 1 0 X 1) * e (Matrix.fromBlocks 1 0 Y 1)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp

private theorem upperBlock_single (i j : Fin n) (a : R) :
    upperBlock (Matrix.single i j a) =
      finiteTransvection (Fin.castAdd n i) (Fin.natAdd n j)
        (fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)) a := by
  apply Units.ext
  rw [finiteTransvection_val]
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := n))
  change e (Matrix.fromBlocks 1 (Matrix.single i j a) 0 1) = 1 + _
  have hs : e (Matrix.single (Sum.inl i) (Sum.inr j) a) =
      Matrix.single (Fin.castAdd n i) (Fin.natAdd n j) a := by
    change (Matrix.single (Sum.inl i) (Sum.inr j) a).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [Matrix.submatrix_single_equiv]
    rfl
  rw [← e.map_one, ← hs, ← e.map_add]
  apply congrArg e
  ext (k | k) (l | l) <;> simp [Matrix.one_apply, Matrix.single_apply]

private theorem lowerBlock_single (i j : Fin n) (a : R) :
    lowerBlock (Matrix.single i j a) =
      finiteTransvection (Fin.natAdd n i) (Fin.castAdd n j)
        (fun h => Sum.inr_ne_inl (finSumFinEquiv.injective h)) a := by
  apply Units.ext
  rw [finiteTransvection_val]
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := n))
  change e (Matrix.fromBlocks 1 0 (Matrix.single i j a) 1) = 1 + _
  have hs : e (Matrix.single (Sum.inr i) (Sum.inl j) a) =
      Matrix.single (Fin.natAdd n i) (Fin.castAdd n j) a := by
    change (Matrix.single (Sum.inr i) (Sum.inl j) a).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm = _
    rw [Matrix.submatrix_single_equiv]
    rfl
  rw [← e.map_one, ← hs, ← e.map_add]
  apply congrArg e
  ext (k | k) (l | l) <;> simp [Matrix.one_apply, Matrix.single_apply]

private theorem sum_block_entries (X : Matrix (Fin n) (Fin n) R) :
    ((blockPositions n).map fun (i, j) => Matrix.single i j (X i j)).sum = X := by
  rw [blockPositions, Finset.sum_map_toList, Fintype.sum_prod_type]
  exact (Matrix.matrix_eq_sum_single X).symm

private theorem block_list_product
    (block : Matrix (Fin n) (Fin n) R → FiniteGL R (n + n))
    (block_zero : block 0 = 1)
    (block_add : ∀ X Y, block (X + Y) = block X * block Y)
    (X : Matrix (Fin n) (Fin n) R) (positions : List (Fin n × Fin n)) :
    block ((positions.map fun (i, j) => Matrix.single i j (X i j)).sum) =
      (positions.map fun (i, j) => block (Matrix.single i j (X i j))).prod := by
  induction positions with
  | nil => exact block_zero
  | cons ij positions ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, block_add, ih]

theorem upperBlock_factorization (X : Matrix (Fin n) (Fin n) R) :
    upperBlock X = ((blockPositions n).map fun (i, j) =>
      finiteTransvection (Fin.castAdd n i) (Fin.natAdd n j)
        (fun e => Sum.inl_ne_inr (finSumFinEquiv.injective e)) (X i j)).prod := by
  simpa only [sum_block_entries, upperBlock_single] using
    block_list_product upperBlock upperBlock_zero upperBlock_add X (blockPositions n)

theorem lowerBlock_factorization (X : Matrix (Fin n) (Fin n) R) :
    lowerBlock X = ((blockPositions n).map fun (i, j) =>
      finiteTransvection (Fin.natAdd n i) (Fin.castAdd n j)
        (fun e => Sum.inr_ne_inl (finSumFinEquiv.injective e)) (X i j)).prod := by
  simpa only [sum_block_entries, lowerBlock_single] using
    block_list_product lowerBlock lowerBlock_zero lowerBlock_add X (blockPositions n)

theorem upperBlock_mem (X : Matrix (Fin n) (Fin n) R) :
    upperBlock X ∈ FiniteElementarySubgroup R (n + n) := by
  rw [upperBlock_factorization]
  apply list_prod_mem
  rintro _ h
  obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp h
  exact finiteTransvection_mem _ _ _ _

theorem lowerBlock_mem (X : Matrix (Fin n) (Fin n) R) :
    lowerBlock X ∈ FiniteElementarySubgroup R (n + n) := by
  rw [lowerBlock_factorization]
  apply list_prod_mem
  rintro _ h
  obtain ⟨⟨i, j⟩, _, rfl⟩ := List.mem_map.mp h
  exact finiteTransvection_mem _ _ _ _

theorem whiteheadBlock_val (g : FiniteGL R n) :
    (whiteheadBlock g).val = blockMatrix 0 g.val (-g.inv) 0 := by
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := n))
  change e (Matrix.fromBlocks 1 g.val 0 1) * e (Matrix.fromBlocks 1 0 (-g.inv) 1) *
    e (Matrix.fromBlocks 1 g.val 0 1) = e (Matrix.fromBlocks 0 g.val (-g.inv) 0)
  rw [← e.map_mul, ← e.map_mul]
  simp [Matrix.fromBlocks_multiply]

theorem whiteheadBlock_mem (g : FiniteGL R n) :
    whiteheadBlock g ∈ FiniteElementarySubgroup R (n + n) :=
  (FiniteElementarySubgroup R (n + n)).mul_mem
    ((FiniteElementarySubgroup R (n + n)).mul_mem (upperBlock_mem g.val) (lowerBlock_mem (-g.inv)))
    (upperBlock_mem g.val)

theorem whiteheadBlock_mul_inv_one (g : FiniteGL R n) :
    whiteheadBlock g * (whiteheadBlock (1 : FiniteGL R n))⁻¹ = blockDiagonal g g⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  change (whiteheadBlock g).val = (blockDiagonal g g⁻¹).val * (whiteheadBlock (1 : FiniteGL R n)).val
  rw [whiteheadBlock_val, whiteheadBlock_val]
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := n))
  change e (Matrix.fromBlocks 0 g.val (-g.inv) 0) =
    e (Matrix.fromBlocks g.val 0 0 g.inv) * e (Matrix.fromBlocks 0 1 (-1) 0)
  rw [← e.map_mul]
  simp [Matrix.fromBlocks_multiply]

theorem blockDiagonal_inv_mem (g : FiniteGL R n) :
    blockDiagonal g g⁻¹ ∈ FiniteElementarySubgroup R (n + n) := by
  rw [← whiteheadBlock_mul_inv_one]
  exact (FiniteElementarySubgroup R (n + n)).mul_mem (whiteheadBlock_mem g)
    ((FiniteElementarySubgroup R (n + n)).inv_mem (whiteheadBlock_mem 1))

end KTheoryFoundations.ElementaryBlockFactorization
