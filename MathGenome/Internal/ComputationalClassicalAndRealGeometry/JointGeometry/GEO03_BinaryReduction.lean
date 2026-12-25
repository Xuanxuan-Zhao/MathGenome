import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_BinaryReduction
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D01_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D01_04
import Mathlib.Algebra.BigOperators.Fin

namespace JointGeometry.GEO03_BinaryReduction

open scoped BigOperators

local notation "D" n "," a => QuadraticMap.weightedSumSquares ℚ (fun _ : Fin n => (a : ℚ))

private theorem diagonal_nondegenerate (n : ℕ) {a : ℚ} (ha : a ≠ 0) :
    (D n, a).Nondegenerate := by
  rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, QuadraticForm.radical_weightedSumSquares]
  ext x
  simp [Pi.mem_spanSubset_iff, ha, funext_iff]

/-- Splitting the coordinates gives an orthogonal sum of two constant-weight forms. -/
private def splitDiagonal (m n : ℕ) (a : ℚ) :
    (D (m + n), a).IsometryEquiv ((D m, a).prod (D n, a)) where
  toLinearEquiv :=
    (LinearEquiv.piCongrLeft' ℚ (fun _ : Fin (m + n) => ℚ) finSumFinEquiv.symm).trans
      (LinearEquiv.sumPiEquivProdPi ℚ (Fin m) (Fin n) (fun _ => ℚ))
  map_app' x := by
    simp only [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply]
    exact (Fin.sum_univ_add (fun i => a • (x i * x i))).symm

private theorem cancelFourBlocks (q : ℕ) (hq : 0 < q) (k : ℕ)
    (h : (D (2 + 4 * k), 1).Equivalent (D (2 + 4 * k), (q : ℚ))) :
    (D 2, 1).Equivalent (D 2, (q : ℚ)) := by
  have hqRat : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqInt : (0 : ℤ) < (q : ℤ) := by exact_mod_cast hq
  have hfour : (D 4, (q : ℚ)).Equivalent (D 4, 1) := by
    simpa only [Int.cast_natCast] using
      (GEO03_D01_04.rationalFourDimensionalScaling (q : ℤ) hqInt).symm
  induction k with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using h
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at h
    obtain ⟨e⟩ := h
    have hSplit :
        ((D (2 + 4 * k), 1).prod (D 4, 1)).Equivalent
          ((D (2 + 4 * k), (q : ℚ)).prod (D 4, (q : ℚ))) :=
      ⟨((splitDiagonal (2 + 4 * k) 4 1).symm.trans e).trans
        (splitDiagonal (2 + 4 * k) 4 (q : ℚ))⟩
    exact ih (GEO03.cancel_orthogonal_summand (D (2 + 4 * k), 1)
      (D (2 + 4 * k), (q : ℚ)) (D 4, 1)
      (diagonal_nondegenerate _ one_ne_zero) (diagonal_nondegenerate _ hqRat)
      (diagonal_nondegenerate _ one_ne_zero)
      (hSplit.trans ((QuadraticMap.Equivalent.refl _).prod hfour)))

theorem binaryReduction : Specs.JointGeometry.GEO03_BinaryReduction.BinaryReduction := by
  intro q hq hmod h
  have hdim : q * (q + 1) = 2 + 4 * (q * (q + 1) / 4) := by
    rw [← hmod]
    exact (Nat.mod_add_div _ _).symm
  rw [hdim] at h
  have htwo := cancelFourBlocks q hq (q * (q + 1) / 4) h
  refine ⟨htwo, ?_⟩
  obtain ⟨e⟩ := htwo
  let x : Fin 2 → ℚ := Pi.single 0 1
  let y := e.symm x
  refine ⟨y 0, y 1, ?_⟩
  have hy := e.symm.map_app x
  change (D 2, 1) y = (D 2, (q : ℚ)) x at hy
  simpa [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, smul_eq_mul, x, pow_two]
    using hy.symm

end JointGeometry.GEO03_BinaryReduction
