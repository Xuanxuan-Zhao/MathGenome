import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_SubresultantDefs
import Mathlib.RingTheory.Polynomial.DegreeLT

namespace JointGeometry.Subresultant

open Polynomial

noncomputable section

export SubresultantSpec (rowCount columnCount Multipliers)

abbrev rowPolynomial := @SubresultantSpec.rowPolynomial
abbrev coefficientMatrix := @SubresultantSpec.coefficientMatrix
abbrev minorColumn := @SubresultantSpec.minorColumn
abbrev minorMatrix := @SubresultantSpec.minorMatrix
abbrev minorDet := @SubresultantSpec.minorDet
abbrev subresultantPolynomial := @SubresultantSpec.subresultantPolynomial
abbrev combination := @SubresultantSpec.combination
abbrev coefficientCombination := @SubresultantSpec.coefficientCombination
abbrev truncatedCombination := @SubresultantSpec.truncatedCombination

variable {m n j : ℕ}

/-- The degree selected by a column before the last one in the minor. -/
theorem minorColumn_high_degree (hm : n ≤ m) (hj : j < n) (i : Fin (j + 1))
    (c : Fin (rowCount m n j)) (hc : c.val + 1 < rowCount m n j) :
    (minorColumn hm hj i c).rev.val = columnCount m n j - 1 - c.val := by
  unfold minorColumn SubresultantSpec.minorColumn
  rw [ite_eq_left hc]
  change columnCount m n j - (c.val + 1) = _
  omega

/-- The final column of the minor has degree i. -/
theorem minorColumn_last_degree (hm : n ≤ m) (hj : j < n) (i : Fin (j + 1))
    (c : Fin (rowCount m n j)) (hc : ¬ c.val + 1 < rowCount m n j) :
    (minorColumn hm hj i c).rev.val = i.val := by
  unfold minorColumn SubresultantSpec.minorColumn
  rw [ite_eq_right hc]
  change columnCount m n j - (columnCount m n j - 1 - i.val + 1) = i.val
  have hi := i.isLt
  dsimp [SubresultantSpec.columnCount]
  omega

variable {R : Type*} [CommRing R]

theorem truncatedCombination_apply (f g : R[X]) (hm : n ≤ m) (hj : j < n)
    (ab : Multipliers R m n j) (c : Fin (rowCount m n j)) :
    truncatedCombination f g hm hj ab c =
      (combination f g m n j ab).coeff (columnCount m n j - 1 - c.val) := by
  change (combination f g m n j ab).coeff (minorColumn hm hj (Fin.last j) c).rev.val = _
  by_cases hc : c.val + 1 < rowCount m n j
  · rw [minorColumn_high_degree hm hj _ c hc]
  · rw [minorColumn_last_degree hm hj _ c hc]
    have hlt := c.isLt
    have hlast : (Fin.last j).val = j := rfl
    rw [hlast]
    dsimp [SubresultantSpec.columnCount, SubresultantSpec.rowCount] at *
    congr 1
    omega

/-- The transpose of the chosen minor is the coefficient projection of a
combination in the ordered monomial basis of the multiplier space. -/
theorem toMatrix_truncatedCombination (f g : R[X]) (hm : n ≤ m) (hj : j < n) :
    (truncatedCombination f g hm hj).toMatrix
      (degreeLT.basisProd R (n - j) (m - j)) (Pi.basisFun R (Fin (rowCount m n j))) =
      (minorMatrix f g hm hj (Fin.last j)).transpose := by
  ext c r
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr]
  induction r using Fin.addCases <;>
    simp [SubresultantSpec.truncatedCombination, SubresultantSpec.combination,
      SubresultantSpec.minorMatrix, SubresultantSpec.coefficientMatrix,
      SubresultantSpec.rowPolynomial]

end

end JointGeometry.Subresultant
