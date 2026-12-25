import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SubresultantDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_07_Cofactors

namespace JointGeometry.Subresultant

open Polynomial
open scoped Classical

noncomputable section

universe u v

variable {R : Type u} [CommRing R]

/-- The determinant is a linear function of the replacement column. -/
private def columnDet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (c : ι) : (ι → R) →ₗ[R] R where
  toFun w := (M.updateCol c w).det
  map_add' := Matrix.det_updateCol_add M c
  map_smul' a w := Matrix.det_updateCol_smul M c a w

private theorem det_updateCol_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R) (c : ι) (w : ι → R) :
    (M.updateCol c w).det = ∑ r, (M.updateCol c (Pi.single r 1)).det * w r := by
  have hw : (∑ r : ι, w r • Pi.single r (1 : R)) = w := by
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hri
      simp [Pi.single_eq_of_ne hri.symm]
    · simp
  change columnDet M c w = ∑ r, columnDet M c (Pi.single r 1) * w r
  conv_lhs => rw [← hw]
  simp [map_sum, mul_comm]

section

variable {m n j : ℕ}

private theorem coeff_combination_from_coordinates (f g : R[X])
    (w : Fin (rowCount m n j) → R) (k : ℕ) :
    (combination f g m n j
      ((degreeLTEquiv R (n - j)).symm (fun i => w (i.castAdd (m - j))),
       (degreeLTEquiv R (m - j)).symm (fun i => w (i.natAdd (n - j))))).coeff k =
      ∑ r, w r * (rowPolynomial f g m n j r).coeff k := by
  change (((∑ i : Fin (n - j), monomial i.val (w (i.castAdd (m - j)))) * f) +
    ((∑ i : Fin (m - j), monomial i.val (w (i.natAdd (n - j)))) * g)).coeff k = _
  rw [Fin.sum_univ_add]
  simp only [SubresultantSpec.rowPolynomial, Fin.addCases_left, Fin.addCases_right,
    coeff_add, Finset.sum_mul, finsetSum_coeff, ← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul]

private theorem minorMatrix_apply (f g : R[X]) (hm : n ≤ m) (hj : j < n)
    (i : Fin (j + 1)) (r c : Fin (rowCount m n j)) :
    minorMatrix f g hm hj i r c =
      (rowPolynomial f g m n j r).coeff (minorColumn hm hj i c).rev.val := rfl

private theorem coeff_subresultantPolynomial_low (f g : R[X])
    (hm : n ≤ m) (hj : j < n) (i : Fin (j + 1)) :
    (subresultantPolynomial f g hm hj).coeff i.val = minorDet f g hm hj i := by
  change (∑ l : Fin (j + 1), monomial l.val (minorDet f g hm hj l)).coeff i.val = _
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro l _ hli
    exact coeff_monomial_of_ne _ (fun h => hli (Fin.ext h.symm))
  · simp

end

theorem degree_subresultantPolynomial_le (f g : R[X]) {m n j : ℕ} (hm : n ≤ m) (hj : j < n) :
    (subresultantPolynomial f g hm hj).degree ≤ j := by
  rw [← natDegree_le_iff_degree_le]
  unfold subresultantPolynomial SubresultantSpec.subresultantPolynomial
  exact natDegree_sum_le_of_forall_le Finset.univ _ fun i _ =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

/-- The bounded multipliers have the two blocks of the cofactor vector as
their coefficient lists. -/
theorem cofactor_combination [IsDomain R] (f g : R[X]) {m n j : ℕ} (hf : f.natDegree = m)
    (hg : g.natDegree = n) (hm : n ≤ m) (hj : j < n) :
    ∃ ab : Multipliers R m n j,
      combination f g m n j ab = subresultantPolynomial f g hm hj ∧
      Fin.addCases (degreeLTEquiv R (n - j) ab.1) (degreeLTEquiv R (m - j) ab.2) =
        SubresultantCofactorSpec.cofactorVector f g hm hj := by
  let last : Fin (rowCount m n j) := ⟨rowCount m n j - 1, by dsimp [rowCount]; omega⟩
  let A := minorMatrix f g hm hj (0 : Fin (j + 1))
  let w := SubresultantCofactorSpec.cofactorVector f g hm hj
  refine ⟨((degreeLTEquiv R (n - j)).symm (fun i => w (i.castAdd (m - j))),
    (degreeLTEquiv R (m - j)).symm (fun i => w (i.natAdd (n - j)))), ?_, ?_⟩
  · ext k
    rw [coeff_combination_from_coordinates]
    change (∑ r, (A.updateCol last (Pi.single r 1)).det *
      (rowPolynomial f g m n j r).coeff k) = _
    rw [← det_updateCol_eq_sum]
    have hcol (c : Fin (rowCount m n j)) (hc : c ≠ last) :
        c.val + 1 < rowCount m n j := by
      have hlt := c.isLt
      have hne : c.val ≠ rowCount m n j - 1 := fun h => hc (Fin.ext h)
      omega
    by_cases hk : k ≤ j
    · let i : Fin (j + 1) := ⟨k, by omega⟩
      rw [show k = i.val from rfl, coeff_subresultantPolynomial_low]
      apply congrArg Matrix.det
      ext r c
      by_cases hc : c = last
      · subst c
        rw [Matrix.updateCol_self]
        change _ = minorMatrix f g hm hj i r last
        rw [minorMatrix_apply, minorColumn_last_degree]
        change ¬ (rowCount m n j - 1) + 1 < rowCount m n j
        omega
      · rw [Matrix.updateCol_ne hc]
        change minorMatrix f g hm hj 0 r c = minorMatrix f g hm hj i r c
        rw [minorMatrix_apply, minorMatrix_apply,
          minorColumn_high_degree hm hj _ _ (hcol c hc),
          minorColumn_high_degree hm hj _ _ (hcol c hc)]
    · rw [coeff_eq_zero_of_natDegree_lt
          ((natDegree_le_iff_degree_le.mpr (degree_subresultantPolynomial_le f g hm hj)).trans_lt
            (Nat.lt_of_not_ge hk))]
      by_cases hbound : k < columnCount m n j
      · let c : Fin (rowCount m n j) := ⟨columnCount m n j - 1 - k, by
          dsimp [rowCount, columnCount] at *
          omega⟩
        have hc : c.val + 1 < rowCount m n j := by
          dsimp [c, rowCount, columnCount] at *
          omega
        have hcl : c ≠ last := by
          intro heq
          have hval := congrArg Fin.val heq
          change c.val = rowCount m n j - 1 at hval
          omega
        have hdegree : columnCount m n j - 1 - c.val = k := by
          dsimp [c]
          omega
        have hv : (fun r => (rowPolynomial f g m n j r).coeff k) = fun r => A r c := by
          funext r
          change _ = minorMatrix f g hm hj 0 r c
          rw [minorMatrix_apply, minorColumn_high_degree hm hj _ _ hc, hdegree]
        rw [hv]
        exact Matrix.det_updateCol_eq_zero hcl
      · have hv : (fun r => (rowPolynomial f g m n j r).coeff k) = 0 := by
          funext r
          apply coeff_eq_zero_of_natDegree_lt
          induction r using Fin.addCases with
          | left i =>
            simp only [SubresultantSpec.rowPolynomial, Fin.addCases_left]
            refine natDegree_mul_le.trans_lt ?_
            rw [natDegree_X_pow, hf]
            have hi := i.isLt
            dsimp [columnCount] at *
            omega
          | right i =>
            simp only [SubresultantSpec.rowPolynomial, Fin.addCases_right]
            refine natDegree_mul_le.trans_lt ?_
            rw [natDegree_X_pow, hg]
            have hi := i.isLt
            dsimp [columnCount] at *
            omega
        rw [hv]
        exact Matrix.det_eq_zero_of_column_eq_zero last (fun r => Matrix.updateCol_self)
  · simp only [LinearEquiv.apply_symm_apply]
    funext r
    induction r using Fin.addCases <;> simp [w]

variable [IsDomain R] (K : Type v) [Field K] [Algebra R K]

/-- The monic gcd over the fraction field divides the mapped subresultant. -/
theorem gcd_dvd_subresultantPolynomial [IsFractionRing R K] (f g : R[X]) {m n j : ℕ} (hf : f.natDegree = m)
    (hg : g.natDegree = n) (hm : n ≤ m) (hj : j < n) :
    normalize (EuclideanDomain.gcd (f.map (algebraMap R K)) (g.map (algebraMap R K))) ∣
      (subresultantPolynomial f g hm hj).map (algebraMap R K) := by
  obtain ⟨ab, hab, _⟩ := cofactor_combination f g hf hg hm hj
  rw [← hab]
  change _ ∣ (ab.1.val * f + ab.2.val * g).map (algebraMap R K)
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, normalize_dvd_iff]
  exact dvd_add ((EuclideanDomain.gcd_dvd_left _ _).mul_left _)
    ((EuclideanDomain.gcd_dvd_right _ _).mul_left _)

/-- Vanishing below the gcd degree holds already over the coefficient domain. -/
theorem subresultantPolynomial_eq_zero_of_lt_gcd_degree [IsFractionRing R K] (f g : R[X])
    {m n j : ℕ}
    (hf : f.natDegree = m) (hg : g.natDegree = n) (hm : n ≤ m) (hj : j < n)
    (hlt : j < (normalize (EuclideanDomain.gcd (f.map (algebraMap R K))
      (g.map (algebraMap R K)))).natDegree) :
    subresultantPolynomial f g hm hj = 0 := by
  apply Polynomial.map_injective (algebraMap R K) (IsFractionRing.injective R K)
  rw [Polynomial.map_zero]
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd
    (gcd_dvd_subresultantPolynomial K f g hf hg hm hj) hne
  have hdegree : ((subresultantPolynomial f g hm hj).map (algebraMap R K)).natDegree ≤ j :=
    natDegree_map_le.trans (natDegree_le_iff_degree_le.mpr (degree_subresultantPolynomial_le f g hm hj))
  exact (not_lt_of_ge (hle.trans hdegree)) hlt

end

end JointGeometry.Subresultant
