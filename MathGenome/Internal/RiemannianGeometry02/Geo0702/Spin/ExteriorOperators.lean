import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.ExteriorOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace Geo0702.Spin.Exterior

open ExteriorSpecs (Monomial Space End sign insertionMatrix deletionMatrix)

noncomputable abbrev coordinates := ExteriorSpecs.coordinates
noncomputable abbrev insertion {m : ℕ} := @ExteriorSpecs.insertion m
noncomputable abbrev deletion {m : ℕ} := @ExteriorSpecs.deletion m
noncomputable abbrev generator {m : ℕ} := @ExteriorSpecs.generator m

variable {m : ℕ}

private theorem sign_insert {i j : Fin m} {s : Monomial m} (hj : j ∉ s) :
    sign i (insert j s) = if j < i then -sign i s else sign i s := by
  by_cases h : j < i
  · have hout : j ∉ s.filter (· < i) := fun hm => hj (Finset.mem_filter.mp hm).1
    simp [sign, Finset.filter_insert, h, Finset.card_insert_of_notMem hout, pow_succ]
  · simp [sign, Finset.filter_insert, h]

private theorem sign_erase {i j : Fin m} {s : Monomial m} (hj : j ∈ s) :
    sign i (s.erase j) = if j < i then -sign i s else sign i s := by
  have h := sign_insert (i := i) (Finset.notMem_erase j s)
  rw [Finset.insert_erase hj] at h
  by_cases hlt : j < i
  · rw [ite_eq_left hlt] at h ⊢
    exact (neg_eq_iff_eq_neg.mpr h).symm
  · rw [ite_eq_right hlt] at h ⊢
    exact h.symm

private theorem conj_sign (i : Fin m) (s : Monomial m) :
    star (sign i s) = sign i s := by
  simp [sign]

private theorem sign_mul_self (i : Fin m) (s : Monomial m) :
    sign i s * sign i s = 1 := by
  simp [sign, ← mul_pow]

private theorem insertionMatrix_adjoint (j : Fin m) :
    star (insertionMatrix j) = deletionMatrix j := by
  ext t s
  change star (if j ∉ t ∧ s = insert j t then sign j t else 0) =
    (if j ∈ s ∧ t = s.erase j then sign j s else 0)
  have h : (j ∉ t ∧ s = insert j t) ↔ (j ∈ s ∧ t = s.erase j) := by
    constructor
    · rintro ⟨hj, rfl⟩
      simp [Finset.erase_insert hj]
    · rintro ⟨hj, rfl⟩
      simp [Finset.insert_erase hj]
  by_cases hs : j ∉ t ∧ s = insert j t
  · rw [ite_eq_left hs, ite_eq_left (h.mp hs), conj_sign, hs.2, sign_insert hs.1, ite_eq_right (lt_irrefl j)]
  · rw [ite_eq_right hs, ite_eq_right (h.not.mp hs), star_zero]

private theorem mul_insertion_apply (A : Matrix (Monomial m) (Monomial m) ℂ)
    (j : Fin m) (t s : Monomial m) :
    (A * insertionMatrix j) t s =
      if j ∈ s then 0 else A t (insert j s) * sign j s := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ s
  · simp [insertionMatrix, hj]
  · simp [insertionMatrix, hj, mul_ite, Finset.sum_ite_eq']

private theorem mul_deletion_apply (A : Matrix (Monomial m) (Monomial m) ℂ)
    (j : Fin m) (t s : Monomial m) :
    (A * deletionMatrix j) t s =
      if j ∈ s then A t (s.erase j) * sign j s else 0 := by
  rw [Matrix.mul_apply]
  by_cases hj : j ∈ s
  · simp [deletionMatrix, hj, mul_ite, Finset.sum_ite_eq']
  · simp [deletionMatrix, hj]

private theorem insertionMatrix_anticommutator (i j : Fin m) :
    insertionMatrix i * insertionMatrix j + insertionMatrix j * insertionMatrix i = 0 := by
  ext t s
  simp only [Matrix.add_apply, Matrix.zero_apply, mul_insertion_apply]
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ s <;> simp [hi, insertionMatrix]
  · by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp [hi, hj]
    · simp [hi, hj, insertionMatrix]
    · simp [hi, hj, insertionMatrix]
    · simp only [hi, hj, ite_false, insertionMatrix, Matrix.of_apply, Finset.mem_insert,
        h, Ne.symm h, or_self, not_false_eq_true, true_and]
      rw [Finset.insert_comm j i s]
      by_cases ht : t = insert i (insert j s)
      · simp only [ht, ite_true, sign_insert hi, sign_insert hj]
        rcases lt_or_gt_of_ne h with hl | hl
        · simp [hl, not_lt_of_gt hl]
          ring
        · simp [hl, not_lt_of_gt hl]
          ring
      · simp [ht]

private theorem deletionMatrix_anticommutator (i j : Fin m) :
    deletionMatrix i * deletionMatrix j + deletionMatrix j * deletionMatrix i = 0 := by
  have h := congrArg star (insertionMatrix_anticommutator j i)
  simpa only [star_add, star_mul, star_zero, insertionMatrix_adjoint] using h

private theorem mixedMatrix_anticommutator (i j : Fin m) :
    deletionMatrix i * insertionMatrix j + insertionMatrix j * deletionMatrix i =
      if i = j then 1 else 0 := by
  ext t s
  simp only [Matrix.add_apply, mul_insertion_apply, mul_deletion_apply]
  by_cases h : i = j
  · subst j
    by_cases hi : i ∈ s
    · simp [hi, insertionMatrix, sign_erase hi, Matrix.one_apply,
        ite_mul, sign_mul_self]
    · simp [hi, deletionMatrix, sign_insert hi, Matrix.one_apply,
        ite_mul, sign_mul_self]
  · rw [ite_eq_right h, Matrix.zero_apply]
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · simp [hi, hj, insertionMatrix, Ne.symm h]
    · simp only [hi, hj, ite_true, ite_false, deletionMatrix, insertionMatrix, Matrix.of_apply,
        Finset.mem_insert, h, or_true, Finset.mem_erase, and_false, not_false_eq_true, true_and]
      rw [Finset.erase_insert_of_ne (Ne.symm h)]
      by_cases ht : t = insert j (s.erase i)
      · simp only [ht, ite_true, sign_insert hj, sign_erase hi]
        rcases lt_or_gt_of_ne h with hl | hl
        · simp [hl, not_lt_of_gt hl]
          ring
        · simp [hl, not_lt_of_gt hl]
          ring
      · simp [ht]
    · simp [hi, hj]
    · simp [hi, hj, deletionMatrix, h]

private noncomputable def matrixEquiv (m : ℕ) :
    Matrix (Monomial m) (Monomial m) ℂ ≃⋆ₐ[ℂ] End m :=
  (LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Monomial m) ℂ)).symm

private theorem matrixEquiv_apply (A : Matrix (Monomial m) (Monomial m) ℂ) :
    matrixEquiv m A = A.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  rfl

theorem adjoint : ExteriorSpecs.Adjoint := by
  intro m j
  exact ((insertionMatrix j).toEuclideanLin_conjTranspose_eq_adjoint).symm.trans
    (congrArg Matrix.toEuclideanLin (insertionMatrix_adjoint j))

theorem insertionAnticommutator : ExteriorSpecs.InsertionAnticommutator := by
  intro m i j
  simpa only [map_add, map_mul, map_zero, matrixEquiv_apply, ExteriorSpecs.insertion, ExteriorSpecs.deletion] using
    congrArg (matrixEquiv m) (insertionMatrix_anticommutator i j)

theorem deletionAnticommutator : ExteriorSpecs.DeletionAnticommutator := by
  intro m i j
  simpa only [map_add, map_mul, map_zero, matrixEquiv_apply, ExteriorSpecs.insertion, ExteriorSpecs.deletion] using
    congrArg (matrixEquiv m) (deletionMatrix_anticommutator i j)

theorem mixedAnticommutator : ExteriorSpecs.MixedAnticommutator := by
  intro m i j
  have h := congrArg (matrixEquiv m) (mixedMatrix_anticommutator i j)
  by_cases hij : i = j <;>
    simpa only [hij, ite_true, ite_false, map_add, map_mul, map_zero, map_one, matrixEquiv_apply, ExteriorSpecs.insertion, ExteriorSpecs.deletion]
      using h

theorem generatorSkewAdjoint : ExteriorSpecs.GeneratorSkewAdjoint := by
  intro m a
  have h (j : Fin m) : star (insertion j) = deletion j := adjoint m j
  have h' (j : Fin m) : star (deletion j) = insertion j := by rw [← h, star_star]
  cases a with
  | inl j =>
    rw [← LinearMap.star_eq_adjoint]
    change star (insertion j - deletion j) = -(insertion j - deletion j)
    rw [star_sub, h, h', neg_sub]
  | inr j =>
    rw [← LinearMap.star_eq_adjoint]
    change star (Complex.I • (insertion j + deletion j)) =
      -(Complex.I • (insertion j + deletion j))
    have hI : star Complex.I = -Complex.I := by
      apply Complex.ext <;> simp
    rw [star_smul, hI, star_add, h, h', neg_smul, add_comm (deletion j)]

private def anti (x y : End m) : End m := x * y + y * x

private theorem anti_comm (x y : End m) : anti x y = anti y x := add_comm _ _

private theorem anti_add_left (x y z : End m) :
    anti (x + y) z = anti x z + anti y z := by
  simp only [anti, add_mul, mul_add]
  abel

private theorem anti_add_right (x y z : End m) :
    anti x (y + z) = anti x y + anti x z := by
  rw [anti_comm x (y + z), anti_add_left, anti_comm y x, anti_comm z x]

private theorem anti_smul_left (r : ℂ) (x y : End m) :
    anti (r • x) y = r • anti x y := by
  simp only [anti, smul_mul_assoc, mul_smul_comm, smul_add]

private theorem anti_smul_right (r : ℂ) (x y : End m) :
    anti x (r • y) = r • anti x y := by
  rw [anti_comm x, anti_smul_left, anti_comm y x]

private theorem anti_neg_left (x y : End m) : anti (-x) y = -anti x y := by
  simp only [anti, neg_mul, mul_neg, neg_add]

private theorem anti_neg_right (x y : End m) : anti x (-y) = -anti x y := by
  rw [anti_comm x, anti_neg_left, anti_comm y x]

private theorem generatorRelation (a b : Fin m ⊕ Fin m) :
    anti (generator a) (generator b) = if a = b then -(2 : End m) else 0 := by
  have ins (i j : Fin m) : anti (insertion i) (insertion j) = 0 :=
    insertionAnticommutator m i j
  have del (i j : Fin m) : anti (deletion i) (deletion j) = 0 :=
    deletionAnticommutator m i j
  have mixed (i j : Fin m) : anti (deletion i) (insertion j) =
      if i = j then 1 else 0 := mixedAnticommutator m i j
  have mixed' (i j : Fin m) : anti (insertion i) (deletion j) =
      if i = j then 1 else 0 := by simpa only [eq_comm] using (anti_comm (insertion i) (deletion j)).trans (mixed j i)
  cases a with
  | inl i =>
    cases b with
    | inl j =>
      by_cases h : i = j <;>
        simp [ExteriorSpecs.generator, anti_add_left, anti_add_right, sub_eq_add_neg,
          anti_neg_left, anti_neg_right, ins, del, mixed, mixed', h, ← neg_add, one_add_one_eq_two]
    | inr j =>
      by_cases h : i = j <;>
        simp [ExteriorSpecs.generator, anti_add_left, anti_add_right, sub_eq_add_neg,
          anti_smul_right, anti_neg_left, ins, del, mixed, mixed', h]
  | inr i =>
    cases b with
    | inl j =>
      by_cases h : i = j <;>
        simp [ExteriorSpecs.generator, anti_add_left, anti_add_right, sub_eq_add_neg,
          anti_smul_left, anti_neg_right, ins, del, mixed, mixed', h]
    | inr j =>
      by_cases h : i = j
      · simp [ExteriorSpecs.generator, anti_add_left, anti_add_right, anti_smul_left,
          anti_smul_right, ins, del, mixed, mixed', h, smul_smul, Complex.I_mul_I]
        rw [← neg_add, one_add_one_eq_two]
      · simp [ExteriorSpecs.generator, anti_add_left, anti_add_right, anti_smul_left,
          anti_smul_right, ins, del, mixed, mixed', h]

theorem generatorSquare : ExteriorSpecs.GeneratorSquare := by
  intro m a
  have h := generatorRelation a a
  apply smul_right_injective (End m) (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  rw [two_smul, two_smul]
  change anti (generator a) (generator a) = (-1 : End m) + -1
  rw [← neg_add, one_add_one_eq_two]
  exact h.trans (ite_eq_left rfl)

theorem generatorAnticommutator : ExteriorSpecs.GeneratorAnticommutator := by
  intro m a b h
  exact (generatorRelation a b).trans (ite_eq_right h)


private noncomputable abbrev vectorBasis (m : ℕ) :=
  (EuclideanSpace.basisFun (Fin m) ℂ).toBasis

private noncomputable abbrev monomialBasis (m : ℕ) := (vectorBasis m).ExteriorAlgebra

private noncomputable abbrev exteriorVector (j : Fin m) :=
  ExteriorAlgebra.ι ℂ (vectorBasis m j)

private theorem monomial_eq_listProd (s : Monomial m) :
    monomialBasis m s = (s.sort.map exteriorVector).prod := by
  rw [ExteriorAlgebra.basis_apply_ofCard (vectorBasis m) (s_card := rfl),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  congr 1
  change List.ofFn (fun i => exteriorVector (s.orderEmbOfFin rfl i)) =
    s.sort.map exteriorVector
  rw [← s.listMap_orderEmbOfFin_finRange rfl, List.map_map]
  rw [List.finRange, List.map_ofFn]
  rfl

private theorem monomial_insert_min {j : Fin m} {s : Monomial m}
    (h : ∀ i ∈ s, j < i) :
    monomialBasis m (insert j s) = exteriorVector j * monomialBasis m s := by
  rw [monomial_eq_listProd, monomial_eq_listProd s,
    Finset.sort_insert (· ≤ ·) (fun i hi => (h i hi).le) (fun hj => (lt_irrefl j) (h j hj))]
  rfl

private theorem sign_of_le_all {j : Fin m} {s : Monomial m} (h : ∀ i ∈ s, j ≤ i) :
    sign j s = 1 := by
  rw [sign, Finset.filter_eq_empty_iff.mpr (fun i hi => not_lt_of_ge (h i hi)),
    Finset.card_empty, pow_zero]

private theorem wedge_monomial (j : Fin m) (s : Monomial m) :
    exteriorVector j * monomialBasis m s =
      if j ∈ s then 0 else sign j s • monomialBasis m (insert j s) := by
  induction s using Finset.induction_on_min with
  | empty =>
    rw [monomial_insert_min (s := ∅) (by simp)]
    simp [sign]
  | @insert k s hk ih =>
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · have hmin : ∀ i ∈ insert k s, j < i := by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hjk
        · exact hjk.trans (hk i hi)
      have hn : j ∉ insert k s := fun hj => (lt_irrefl j) (hmin j hj)
      rw [ite_eq_right hn, sign_of_le_all (fun i hi => (hmin i hi).le), one_smul,
        monomial_insert_min hmin]
    · rw [ite_eq_left (Finset.mem_insert_self j s), monomial_insert_min hk, ← mul_assoc,
        ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hswap : exteriorVector j * exteriorVector k =
          -(exteriorVector k * exteriorVector j) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (vectorBasis m j) (vectorBasis m k))
      have hmem : j ∈ insert k s ↔ j ∈ s := by
        simp [hkj.ne.symm]
      rw [monomial_insert_min hk, ← mul_assoc, hswap, neg_mul, mul_assoc, ih]
      by_cases hj : j ∈ s
      · rw [ite_eq_left hj, ite_eq_left (hmem.mpr hj), mul_zero, neg_zero]
      · rw [ite_eq_right hj, ite_eq_right (hmem.not.mpr hj),
          sign_insert (fun h => (lt_irrefl k) (hk k h)), ite_eq_left hkj,
          mul_smul_comm, ← neg_smul, Finset.insert_comm j k,
          monomial_insert_min (j := k) (s := insert j s)]
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact hkj
        · exact hk i hi

private theorem coordinates_monomial (s : Monomial m) :
    coordinates m (monomialBasis m s) = EuclideanSpace.basisFun (Monomial m) ℂ s := by
  change (EuclideanSpace.basisFun (Monomial m) ℂ).toBasis.equivFun.symm
      ((monomialBasis m).equivFun (monomialBasis m s)) =
    (EuclideanSpace.basisFun (Monomial m) ℂ).toBasis s
  apply (EuclideanSpace.basisFun (Monomial m) ℂ).toBasis.equivFun.injective
  funext t
  simp only [LinearEquiv.apply_symm_apply, Module.Basis.equivFun_self]

private theorem insertion_monomial (j : Fin m) (s : Monomial m) :
    insertion j (EuclideanSpace.basisFun (Monomial m) ℂ s) =
      if j ∈ s then 0 else sign j s • EuclideanSpace.basisFun (Monomial m) ℂ (insert j s) := by
  change (insertionMatrix j).toEuclideanLin (EuclideanSpace.basisFun (Monomial m) ℂ s) = _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change Matrix.toLin _ _ (insertionMatrix j) ((EuclideanSpace.basisFun (Monomial m) ℂ).toBasis s) = _
  rw [Matrix.toLin_self]
  by_cases hj : j ∈ s
  · simp [insertionMatrix, hj]
  · simp [insertionMatrix, hj, ite_smul, Finset.sum_ite_eq']

/-- In the increasing monomial coordinates, signed insertion is exterior
multiplication on the left by the corresponding standard basis vector. -/
theorem insertion_eq_wedge (j : Fin m) (x : ExteriorAlgebra ℂ (EuclideanSpace ℂ (Fin m))) :
    insertion j (coordinates m x) =
      coordinates m (ExteriorAlgebra.ι ℂ (EuclideanSpace.basisFun (Fin m) ℂ j) * x) := by
  have h : (insertion j).comp (coordinates m).toLinearMap =
      (coordinates m).toLinearMap.comp (LinearMap.mulLeft ℂ (exteriorVector j)) := by
    apply (monomialBasis m).ext
    intro s
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulLeft_apply]
    rw [coordinates_monomial, insertion_monomial, wedge_monomial]
    split <;> simp [coordinates_monomial]
  exact LinearMap.congr_fun h x

end Geo0702.Spin.Exterior
