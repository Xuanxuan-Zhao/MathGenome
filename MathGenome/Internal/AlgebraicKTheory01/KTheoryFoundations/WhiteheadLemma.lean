import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.AbsoluteKOne
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryBlockFactorization
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryRelations
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Matrix.PEquiv

/-! Whitehead's lemma and block additivity for absolute `K₁`. -/

universe u

namespace KTheoryFoundations

open scoped commutatorElement QuotientGroup

variable {R : Type u} [Ring R]

namespace ElementaryBlockFactorization

variable {n m : ℕ}

theorem blockDiagonal_mul (g g' : FiniteGL R n) (h h' : FiniteGL R m) :
    blockDiagonal g h * blockDiagonal g' h' = blockDiagonal (g * g') (h * h') := by
  apply Units.ext
  let e := Matrix.reindexRingEquiv R (finSumFinEquiv (m := n) (n := m))
  change e (Matrix.fromBlocks g.val 0 0 h.val) * e (Matrix.fromBlocks g'.val 0 0 h'.val) =
    e (Matrix.fromBlocks (g.val * g'.val) 0 0 (h.val * h'.val))
  rw [← e.map_mul, Matrix.fromBlocks_multiply]
  simp

theorem blockDiagonal_one (g : FiniteGL R n) :
    blockDiagonal g (1 : FiniteGL R m) = blockGL (Nat.le_add_right n m) g := by
  apply Units.ext
  ext i j
  obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective i
  obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := n) (n := m)).surjective j
  change Matrix.fromBlocks g.val 0 0 (1 : Matrix (Fin m) (Fin m) R)
    (finSumFinEquiv.symm (finSumFinEquiv i)) (finSumFinEquiv.symm (finSumFinEquiv j)) =
    (blockGL (Nat.le_add_right n m) g).val (finSumFinEquiv i) (finSumFinEquiv j)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, blockGL_apply]
  rcases i with i | i <;> rcases j with j | j
  · simp [i.isLt, j.isLt]
  · simp [i.isLt, Nat.not_lt.mpr (Nat.le_add_right n j.val)]
  · simp [j.isLt, Nat.not_lt.mpr (Nat.le_add_right n i.val)]
  · simp [Nat.not_lt.mpr (Nat.le_add_right n i.val),
      Nat.not_lt.mpr (Nat.le_add_right n j.val), Matrix.one_apply]

private theorem blockGL_commutator_mem (g h : FiniteGL R n) :
    blockGL (Nat.le_add_right n n) ⁅g, h⁆ ∈ FiniteElementarySubgroup R (n + n) := by
  -- The product of the three doubled elementary matrices has second block 1.
  have eq : blockDiagonal g g⁻¹ * blockDiagonal h h⁻¹ *
      blockDiagonal (h * g)⁻¹ (h * g) = blockGL (Nat.le_add_right n n) ⁅g, h⁆ := by
    rw [blockDiagonal_mul, blockDiagonal_mul, ← blockDiagonal_one]
    simp [commutatorElement_def, mul_inv_rev, mul_assoc]
  rw [← eq]
  exact mul_mem (mul_mem (blockDiagonal_inv_mem g) (blockDiagonal_inv_mem h))
    (by simpa only [inv_inv] using blockDiagonal_inv_mem (h * g)⁻¹)

end ElementaryBlockFactorization

/-- Whitehead's lemma for the stable general linear group over a unital ring. -/
theorem elementarySubgroup_eq_commutator (R : Type u) [Ring R] :
    ElementarySubgroup R = commutator (StableGL R) := by
  rw [commutator_def]
  apply le_antisymm
  · calc
      ElementarySubgroup R = ⁅ElementarySubgroup R, ElementarySubgroup R⁆ :=
        (Subgroup.isPerfect_iff.mp (elementary_isPerfect R)).symm
      _ ≤ _ := Subgroup.commutator_mono le_top le_top
  · apply Subgroup.commutator_le.mpr
    intro x _ y _
    obtain ⟨n, g, rfl⟩ := StableGL.exists_ofFinite x
    obtain ⟨m, h, rfl⟩ := StableGL.exists_ofFinite y
    let k := max n m
    let a : FiniteGL R k := blockGL (le_max_left n m) g
    let b : FiniteGL R k := blockGL (le_max_right n m) h
    refine mem_elementarySubgroup.mpr ⟨k + k, blockGL (Nat.le_add_right k k) ⁅a, b⁆,
      ElementaryBlockFactorization.blockGL_commutator_mem a b, ?_⟩
    rw [StableGL.ofFinite_blockGL, map_commutatorElement]
    simp [a, b]

/-- The elementary subgroup is normal in the stable general linear group. -/
instance elementarySubgroup_normal (R : Type u) [Ring R] : (ElementarySubgroup R).Normal := by
  rw [elementarySubgroup_eq_commutator]
  infer_instance

namespace KOne

/-- The canonical quotient presentation of absolute `K₁` by elementary matrices. -/
noncomputable def equivElementaryQuotient (R : Type u) [Ring R] :
    KOne R ≃* (StableGL R ⧸ ElementarySubgroup R) :=
  QuotientGroup.quotientMulEquivOfEq (elementarySubgroup_eq_commutator R).symm

@[simp]
theorem equivElementaryQuotient_of (x : StableGL R) :
    equivElementaryQuotient R (of x) = QuotientGroup.mk x :=
  QuotientGroup.quotientMulEquivOfEq_mk _ x

theorem existsUnique_equivElementaryQuotient (R : Type u) [Ring R] :
    ∃ h : (ElementarySubgroup R).Normal, letI := h
      ∃! e : KOne R ≃* (StableGL R ⧸ ElementarySubgroup R),
        ∀ x : StableGL R, e (of x) = QuotientGroup.mk x := by
  refine ⟨elementarySubgroup_normal R, equivElementaryQuotient R, equivElementaryQuotient_of, ?_⟩
  intro e he
  apply MulEquiv.toMonoidHom_injective
  apply Abelianization.hom_ext
  exact MonoidHom.ext fun x => (he x).trans (equivElementaryQuotient_of x).symm

private theorem addClass_reindex {n m : ℕ} (e : Fin n ≃ Fin m) (g : FiniteGL R n) :
    addClass (StableGL.ofFinite m (Units.map (Matrix.reindexRingEquiv R e).toMonoidHom g)) =
      addClass (StableGL.ofFinite n g) := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_fin] at h
  subst m
  let P : FiniteGL R n :=
    { val := e.symm.toPEquiv.toMatrix
      inv := e.toPEquiv.toMatrix
      val_inv := by
        rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
        simp
      inv_val := by
        rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans]
        simp }
  have reindex_eq : Units.map (Matrix.reindexRingEquiv R e).toMonoidHom g = P * g * P⁻¹ := by
    apply Units.ext
    change g.val.submatrix e.symm e.symm =
      (e.symm.toPEquiv.toMatrix * g.val) * e.toPEquiv.toMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
    rfl
  change of (StableGL.ofFinite n (Units.map _ g)) = of (StableGL.ofFinite n g)
  rw [reindex_eq]
  simp only [map_mul, map_inv]
  rw [mul_comm (of (StableGL.ofFinite n P)) (of (StableGL.ofFinite n g)), mul_assoc,
    mul_inv_cancel, mul_one]

private theorem addClass_blockDiagonal_swap {n m : ℕ} (g : FiniteGL R n) (h : FiniteGL R m) :
    addClass (StableGL.ofFinite (m + n) (ElementaryBlockFactorization.blockDiagonal h g)) =
      addClass (StableGL.ofFinite (n + m) (ElementaryBlockFactorization.blockDiagonal g h)) := by
  let e : Fin (n + m) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)
  have swap_eq : Units.map (Matrix.reindexRingEquiv R e).toMonoidHom
      (ElementaryBlockFactorization.blockDiagonal g h) =
        ElementaryBlockFactorization.blockDiagonal h g := by
    apply Units.ext
    ext i j
    obtain ⟨i, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := m) (n := n)).surjective j
    change Matrix.fromBlocks g.val 0 0 h.val
      (finSumFinEquiv.symm (e.symm (finSumFinEquiv i)))
      (finSumFinEquiv.symm (e.symm (finSumFinEquiv j))) =
        Matrix.fromBlocks h.val 0 0 g.val
          (finSumFinEquiv.symm (finSumFinEquiv i)) (finSumFinEquiv.symm (finSumFinEquiv j))
    have swap_index (i : Fin m ⊕ Fin n) :
        finSumFinEquiv.symm (e.symm (finSumFinEquiv i)) = Sum.swap i := by
      simp [e, Equiv.sumComm]
    rw [swap_index, swap_index, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    cases i <;> cases j <;> rfl
  rw [← swap_eq]
  exact addClass_reindex e _

open ElementaryBlockFactorization in
/-- The class of a block sum is the sum of the two classes in additive notation. -/
theorem addClass_blockDiagonal {n m : ℕ} (g : FiniteGL R n) (h : FiniteGL R m) :
    addClass (StableGL.ofFinite (n + m) (blockDiagonal g h)) =
      addClass (StableGL.ofFinite n g) + addClass (StableGL.ofFinite m h) := by
  have split : blockDiagonal g h =
      blockDiagonal g (1 : FiniteGL R m) * blockDiagonal (1 : FiniteGL R n) h := by
    rw [blockDiagonal_mul, mul_one, one_mul]
  rw [split, map_mul, addClass_mul, addClass_blockDiagonal_swap h (1 : FiniteGL R n)]
  simp only [blockDiagonal_one, StableGL.ofFinite_blockGL]

end KOne

end KTheoryFoundations
