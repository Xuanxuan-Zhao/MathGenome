import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryGroups
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ModuleChineseRemainder
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.DeterminantReductionPivots
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.EuclideanDomain.Field
import Mathlib.Data.Matrix.Basis
import Mathlib.RingTheory.Ideal.Nonunits
import Mathlib.RingTheory.Spectrum.Maximal.Basic

namespace KTheoryFoundations.DeterminantReductionPivots

open Matrix
open scoped BigOperators

variable {R : Type*} [CommRing R]

/-- Adding a multiple of column `i` to column `j` changes only column `j`. -/
private theorem right_transvection {n : ℕ} (A : FiniteGL R n) (i j : Fin n)
    (h : i ≠ j) (t : R) (a b : Fin n) :
    (A * finiteTransvection i j h t).val a b =
      A.val a b + if b = j then A.val a i * t else 0 := by
  rw [Units.val_mul, finiteTransvection_val, mul_add, mul_one, Matrix.add_apply]
  split_ifs with hb
  · subst b
    rw [Matrix.mul_single_apply_same]
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb]

/-- Three column additions move column `j` to position `i` with positive sign. -/
private theorem move_column {n : ℕ} (A : FiniteGL R n) (i j : Fin n) (h : j ≠ i) :
    ∃ E ∈ FiniteElementarySubgroup R n, ∀ a, (A * E).val a i = A.val a j := by
  let U := finiteTransvection j i h (1 : R)
  let V := finiteTransvection i j h.symm (-1 : R)
  have hU : U ∈ FiniteElementarySubgroup R n := finiteTransvection_mem j i h (1 : R)
  have hV : V ∈ FiniteElementarySubgroup R n := finiteTransvection_mem i j h.symm (-1 : R)
  refine ⟨U * V * U, Subgroup.mul_mem _ (Subgroup.mul_mem _ hU hV) hU, fun a => ?_⟩
  simp [U, V, ← mul_assoc, right_transvection, h, h.symm]

private theorem firstRow_combination {n : ℕ} (A : FiniteGL R (n + 1)) :
    ∑ i, A.val 0 i * (A⁻¹).val i 0 = 1 := by
  have h := congrArg (fun B : FiniteGL R (n + 1) => B.val 0 0) (mul_inv_cancel A)
  simpa only [Units.val_mul, Matrix.mul_apply, Units.val_one, Matrix.one_apply_eq] using h

/-- A family of transvections with vanishing pairwise products of the off-diagonal
terms realizes the sum of those terms in the elementary subgroup. -/
private theorem shear {n : ℕ} {ι : Type*} (s : Finset ι) (r c : ι → Fin n)
    (t : ι → R) (h : ∀ i j, c i ≠ r j) :
    ∃ E ∈ FiniteElementarySubgroup R n, E.val = 1 + ∑ i ∈ s, Matrix.single (r i) (c i) (t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Subgroup.one_mem _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E, hE, hval⟩ := ih
    refine ⟨finiteTransvection (r i) (c i) (h i i).symm (t i) * E,
      Subgroup.mul_mem _ (finiteTransvection_mem (r i) (c i) (h i i).symm (t i)) hE, ?_⟩
    have hzero : Matrix.single (r i) (c i) (t i) *
        (∑ j ∈ s, Matrix.single (r j) (c j) (t j)) = 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro j _
      exact Matrix.single_mul_single_of_ne _ _ _ _ (h i j) _
    rw [Units.val_mul, finiteTransvection_val, hval, Finset.sum_insert hi,
      add_mul, one_mul, mul_add, mul_one, hzero, add_zero]
    abel

private theorem lower_shear {n : ℕ} (t : Fin n → R) :
    ∃ E ∈ FiniteElementarySubgroup R (n + 1),
      E.val = 1 + ∑ i, Matrix.single i.succ 0 (t i) :=
  shear Finset.univ Fin.succ (fun _ => 0) t (fun _ j => (Fin.succ_ne_zero j).symm)

private theorem upper_shear {n : ℕ} (t : Fin n → R) :
    ∃ E ∈ FiniteElementarySubgroup R (n + 1),
      E.val = 1 + ∑ i, Matrix.single 0 i.succ (t i) :=
  shear Finset.univ (fun _ => 0) Fin.succ t (fun i _ => Fin.succ_ne_zero i)

private theorem mul_lower_shear_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (t : Fin n → R) (i : Fin (n + 1)) :
    (A * (1 + ∑ j : Fin n, Matrix.single j.succ (0 : Fin (n + 1)) (t j))) i 0 =
      A i 0 + ∑ j, A i j.succ * t j := by
  simp [mul_add, Finset.mul_sum, Matrix.sum_apply]

private theorem exists_unit_pivot_euclidean {S : Type*} [EuclideanDomain S] (n : ℕ)
    (A : FiniteGL S (n + 1)) :
    ∃ E ∈ FiniteElementarySubgroup S (n + 1), IsUnit ((A * E).val 0 0) := by
  classical
  let pivots : Set S := {x | x ≠ 0 ∧ ∃ E ∈ FiniteElementarySubgroup S (n + 1),
    (A * E).val 0 0 = x}
  have hp : pivots.Nonempty := by
    have hrow : ∃ j, A.val 0 j ≠ 0 := by
      by_contra! h
      have := firstRow_combination A
      simp [h] at this
    obtain ⟨j, hj⟩ := hrow
    by_cases h : j = 0
    · subst j
      exact ⟨_, hj, 1, Subgroup.one_mem _, by simp⟩
    · obtain ⟨E, hE, he⟩ := move_column A 0 j h
      exact ⟨_, hj, E, hE, he 0⟩
  obtain ⟨x, ⟨hx, E, hE, hxE⟩, hmin⟩ := EuclideanDomain.r_wellFounded.has_min pivots hp
  let B := A * E
  have divides (j : Fin (n + 1)) : x ∣ B.val 0 j := by
    by_cases hj : j = 0
    · subst j
      exact hxE.symm ▸ dvd_rfl
    · let y := B.val 0 j
      suffices hrem : y % x = 0 from EuclideanDomain.mod_eq_zero.mp hrem
      by_contra hrem
      let T := finiteTransvection 0 j (Ne.symm hj) (-(y / x))
      have hT : T ∈ FiniteElementarySubgroup S (n + 1) := finiteTransvection_mem 0 j (Ne.symm hj) (-(y / x))
      have hentry : (B * T).val 0 j = y % x := by
        rw [right_transvection, ite_eq_left rfl, show B.val 0 0 = x from hxE,
          EuclideanDomain.mod_eq_sub_mul_div, mul_neg, ← sub_eq_add_neg]
      obtain ⟨F, hF, hmove⟩ := move_column (B * T) 0 j hj
      have hm : y % x ∈ pivots := ⟨hrem, E * T * F,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ hE hT) hF, by
          rw [← mul_assoc, ← mul_assoc]
          exact (hmove 0).trans hentry⟩
      exact hmin _ hm (EuclideanDomain.remainder_lt _ hx)
  have hdvd : x ∣ (1 : S) := by
    rw [← firstRow_combination B]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (divides j) _
  exact ⟨E, hE, hxE.symm ▸ isUnit_iff_dvd_one.mpr hdvd⟩

theorem euclideanPivot : Specs.DeterminantReductionPivots.EuclideanPivot := by
  intro R _ n A
  exact exists_unit_pivot_euclidean n A

theorem fieldPivot : Specs.DeterminantReductionPivots.FieldPivot := by
  intro R _ n A
  exact exists_unit_pivot_euclidean n A

private theorem scalar_residues_surjective [Finite (MaximalSpectrum R)] :
    Function.Surjective (fun x : R => fun m : MaximalSpectrum R =>
      Ideal.Quotient.mk m.asIdeal x) := by
  have hcrt := moduleChineseRemainder (M := R) (MaximalSpectrum.asIdeal (R := R))
    (fun _ _ h => MaximalSpectrum.isCoprime_of_ne h)
  have hsmul (m : MaximalSpectrum R) :
      m.asIdeal • (⊤ : Submodule R R) = m.asIdeal := by
    rw [Ideal.smul_top_eq_map, Algebra.algebraMap_self, Ideal.map_id]
    rfl
  let e (m : MaximalSpectrum R) := Submodule.quotEquivOfEq _ _ (hsmul m)
  intro residues
  obtain ⟨x, hx⟩ := hcrt (fun m => (e m).symm (residues m))
  refine ⟨x, funext fun m => ?_⟩
  have hm := congrArg (e m) (congrFun hx m)
  change e m (Submodule.Quotient.mk x) = e m ((e m).symm (residues m)) at hm
  change Submodule.quotEquivOfEq _ _ (hsmul m) (Submodule.Quotient.mk x) =
    e m ((e m).symm (residues m)) at hm
  rw [Submodule.quotEquivOfEq_mk, LinearEquiv.apply_symm_apply] at hm
  exact hm

theorem semilocalPivotCoefficients :
    Specs.DeterminantReductionPivots.SemilocalPivotCoefficients := by
  intro R _ _ n A
  classical
  let q (m : MaximalSpectrum R) := Ideal.Quotient.mk m.asIdeal
  have localCoeffs (m : MaximalSpectrum R) :
      ∃ t : Fin n → R ⧸ m.asIdeal,
        q m (A.val 0 0) + ∑ j : Fin n, q m (A.val 0 j.succ) * t j ≠ 0 := by
    by_cases hzero : q m (A.val 0 0) = 0
    · have hsum : ∑ j, q m (A.val 0 j) * q m ((A⁻¹).val j 0) = 1 := by
        simpa only [map_sum, map_mul, map_one] using congrArg (q m) (firstRow_combination A)
      have hnonzero : ∃ j : Fin n, q m (A.val 0 j.succ) ≠ 0 := by
        by_contra! h
        rw [Fin.sum_univ_succ] at hsum
        simp [hzero, h] at hsum
      obtain ⟨j, hj⟩ := hnonzero
      refine ⟨fun k => if k = j then 1 else 0, ?_⟩
      rw [hzero, zero_add, Fintype.sum_eq_single j]
      · simpa using hj
      · intro k hk
        simp [hk]
    · exact ⟨0, by simpa using hzero⟩
  choose t ht using localCoeffs
  choose c hc using fun j : Fin n =>
    scalar_residues_surjective (fun m : MaximalSpectrum R => t m j)
  refine ⟨c, ?_⟩
  by_contra h
  obtain ⟨I, hI, hx⟩ := exists_max_ideal_of_mem_nonunits h
  let m : MaximalSpectrum R := ⟨I, hI⟩
  have hq : q m (A.val 0 0 + ∑ j : Fin n, A.val 0 j.succ * c j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hx
  apply ht m
  simpa only [map_add, map_sum, map_mul, show ∀ j, q m (c j) = t m j from
    fun j => congrFun (hc j) m] using hq

theorem semilocalPivot : Specs.DeterminantReductionPivots.SemilocalPivot := by
  intro R _ _ n A
  obtain ⟨c, hc⟩ := semilocalPivotCoefficients R n A
  obtain ⟨E, hE, hval⟩ := lower_shear c
  refine ⟨E, hE, ?_⟩
  rwa [Units.val_mul, hval, mul_lower_shear_zero]

private theorem zero_ne_fin_succ {n : ℕ} (j : Fin n) : (0 : Fin (n + 1)) ≠ j.succ :=
  (Fin.succ_ne_zero j).symm

private theorem mul_upper_shear_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (t : Fin n → R) (i : Fin (n + 1)) :
    (A * (1 + ∑ j : Fin n, Matrix.single (0 : Fin (n + 1)) j.succ (t j))) i 0 =
      A i 0 := by
  simp only [mul_add, mul_one, Finset.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro k _
  exact Matrix.mul_single_apply_of_ne (t k) (0 : Fin (n + 1)) k.succ i 0
    (zero_ne_fin_succ k) A

private theorem mul_upper_shear_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (t : Fin n → R) (i : Fin (n + 1)) (j : Fin n) :
    (A * (1 + ∑ k : Fin n, Matrix.single (0 : Fin (n + 1)) k.succ (t k))) i j.succ =
      A i j.succ + A i 0 * t j := by
  simp only [mul_add, mul_one, Finset.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  rw [Fintype.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same]
  · intro k hk
    exact Matrix.mul_single_apply_of_ne (t k) (0 : Fin (n + 1)) k.succ i j.succ
      (fun h => hk (Fin.succ_inj.mp h).symm) A

private theorem lower_shear_mul_zero {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (t : Fin n → R) (j : Fin (n + 1)) :
    ((1 + ∑ i : Fin n, Matrix.single i.succ (0 : Fin (n + 1)) (t i)) * A) 0 j =
      A 0 j := by
  simp only [add_mul, one_mul, Finset.sum_mul, Matrix.add_apply, Matrix.sum_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro k _
  exact Matrix.single_mul_apply_of_ne (t k) k.succ (0 : Fin (n + 1)) 0 j
    (zero_ne_fin_succ k) A

private theorem lower_shear_mul_succ {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (t : Fin n → R) (i : Fin n) (j : Fin (n + 1)) :
    ((1 + ∑ k : Fin n, Matrix.single k.succ (0 : Fin (n + 1)) (t k)) * A) i.succ j =
      A i.succ j + t i * A 0 j := by
  simp only [add_mul, one_mul, Finset.sum_mul, Matrix.add_apply, Matrix.sum_apply]
  rw [Fintype.sum_eq_single i]
  · rw [Matrix.single_mul_apply_same]
  · intro k hk
    exact Matrix.single_mul_apply_of_ne (t k) k.succ (0 : Fin (n + 1)) i.succ j
      (fun h => hk (Fin.succ_inj.mp h).symm) A

private theorem clear_first_row_and_column {n : ℕ} (A : FiniteGL R (n + 1)) (u : Rˣ)
    (hu : A.val 0 0 = (u : R)) :
    ∃ L ∈ FiniteElementarySubgroup R (n + 1), ∃ C ∈ FiniteElementarySubgroup R (n + 1),
      (L * A * C).val 0 0 = (u : R) ∧
      (∀ j : Fin n, (L * A * C).val 0 j.succ = 0) ∧
      (∀ i : Fin n, (L * A * C).val i.succ 0 = 0) := by
  let t (j : Fin n) := -((↑u⁻¹ : R) * A.val 0 j.succ)
  obtain ⟨C, hC, hCval⟩ := upper_shear t
  let B := A * C
  have hB : B.val 0 0 = (u : R) := by
    change (A * C).val 0 0 = _
    rwa [Units.val_mul, hCval, mul_upper_shear_zero]
  have hrow (j : Fin n) : B.val 0 j.succ = 0 := by
    change (A * C).val 0 j.succ = 0
    rw [Units.val_mul, hCval, mul_upper_shear_succ, hu]
    simp [t, ← mul_assoc]
  let s (i : Fin n) := -(B.val i.succ 0 * (↑u⁻¹ : R))
  obtain ⟨L, hL, hLval⟩ := lower_shear s
  refine ⟨L, hL, C, hC, ?_⟩
  simp only [mul_assoc]
  change (L * B).val 0 0 = ↑u ∧ (∀ j : Fin n, (L * B).val 0 j.succ = 0) ∧
    (∀ i : Fin n, (L * B).val i.succ 0 = 0)
  simp only [Units.val_mul, hLval, lower_shear_mul_zero, lower_shear_mul_succ, hB, hrow,
    true_and]
  refine ⟨fun _ => trivial, fun i => ?_⟩
  simp [s, mul_assoc]

/-- Block diagonal matrix on the first coordinate and the remaining coordinates. -/
private def splitMatrix {n : ℕ} (a : R) (D : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of (Fin.cases (Fin.cons a fun _ => 0) (fun i => Fin.cons 0 (D i)))

private theorem splitMatrix_one {n : ℕ} :
    splitMatrix (1 : R) (1 : Matrix (Fin n) (Fin n) R) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [splitMatrix, Matrix.one_apply, zero_ne_fin_succ]

private theorem splitMatrix_mul {n : ℕ} (a b : R) (D F : Matrix (Fin n) (Fin n) R) :
    splitMatrix a D * splitMatrix b F = splitMatrix (a * b) (D * F) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [splitMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem splitMatrix_diagonal {n : ℕ} (a : R) (d : Fin n → R) :
    splitMatrix a (Matrix.diagonal d) = Matrix.diagonal (Fin.cons a d) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [splitMatrix, Matrix.diagonal_apply, zero_ne_fin_succ]

private def tailEmbedding (n : ℕ) : FiniteGL R n →* FiniteGL R (n + 1) :=
  Units.map
    { toFun := splitMatrix (1 : R)
      map_one' := splitMatrix_one
      map_mul' := fun D F => by rw [splitMatrix_mul, one_mul] }

private theorem tailEmbedding_val {n : ℕ} (A : FiniteGL R n) :
    (tailEmbedding n A).val = splitMatrix 1 A.val := rfl

private theorem tailEmbedding_transvection {n : ℕ} (i j : Fin n) (h : i ≠ j) (a : R) :
    tailEmbedding n (finiteTransvection i j h a) =
      finiteTransvection i.succ j.succ (fun e => h (Fin.succ_inj.mp e)) a := by
  apply Units.ext
  rw [tailEmbedding_val, finiteTransvection_val, finiteTransvection_val]
  ext k l
  refine Fin.cases ?_ (fun k => ?_) k <;>
    refine Fin.cases ?_ (fun l => ?_) l <;>
    simp [splitMatrix, Matrix.single_apply, Matrix.one_apply, zero_ne_fin_succ]

private theorem tailEmbedding_mem {n : ℕ} {A : FiniteGL R n}
    (hA : A ∈ FiniteElementarySubgroup R n) :
    tailEmbedding n A ∈ FiniteElementarySubgroup R (n + 1) := by
  have hle : FiniteElementarySubgroup R n ≤
      (FiniteElementarySubgroup R (n + 1)).comap (tailEmbedding n) := by
    change Subgroup.closure _ ≤ _
    apply (Subgroup.closure_le _).2
    rintro _ ⟨i, j, hij, a, rfl⟩
    change tailEmbedding n (finiteTransvection i j hij a) ∈ FiniteElementarySubgroup R (n + 1)
    rw [tailEmbedding_transvection]
    exact finiteTransvection_mem _ _ _ _
  exact hle hA

private theorem split_off_first {n : ℕ} (A : FiniteGL R (n + 1)) (a : R)
    (ha : A.val 0 0 = a) (hr : ∀ j : Fin n, A.val 0 j.succ = 0)
    (hc : ∀ i : Fin n, A.val i.succ 0 = 0) :
    ∃ B : FiniteGL R n, A.val = splitMatrix a B.val := by
  let D := A.val.submatrix Fin.succ Fin.succ
  let F := (A⁻¹).val.submatrix Fin.succ Fin.succ
  have hDF : D * F = 1 := by
    ext i j
    have h := congrArg (fun M : FiniteGL R (n + 1) => M.val i.succ j.succ) (mul_inv_cancel A)
    change (A * A⁻¹).val i.succ j.succ = (1 : FiniteGL R (n + 1)).val i.succ j.succ at h
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_succ,
      hc, zero_mul, zero_add, Matrix.one_apply, Fin.succ_inj] at h
    simpa only [D, F, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] using h
  have hFD : F * D = 1 := by
    ext i j
    have h := congrArg (fun M : FiniteGL R (n + 1) => M.val i.succ j.succ) (inv_mul_cancel A)
    change (A⁻¹ * A).val i.succ j.succ = (1 : FiniteGL R (n + 1)).val i.succ j.succ at h
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, Fin.sum_univ_succ,
      hr, mul_zero, zero_add, Matrix.one_apply, Fin.succ_inj] at h
    simpa only [D, F, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply] using h
  refine ⟨⟨D, F, hDF, hFD⟩, ?_⟩
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;>
    refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [splitMatrix, D, ha, hr, hc]

/-- Once every positive size admits pivoting, elimination gives a unit diagonal
using elementary operations on the original matrix. -/
theorem diagonalReductionOfPivot
    (pivot : Specs.DeterminantReductionPivots.HasElementaryPivot R) :
    Specs.DeterminantReductionPivots.HasElementaryDiagonalReduction R := by
  intro n
  induction n with
  | zero =>
    intro A
    refine ⟨1, 1, Fin.elim0, Subgroup.one_mem _, Subgroup.one_mem _, ?_⟩
    exact Subsingleton.elim _ _
  | succ n ih =>
    intro A
    obtain ⟨P, hP, u, hu⟩ := pivot n A
    obtain ⟨L, hL, C, hC, h0, hr, hc⟩ := clear_first_row_and_column (A * P) u hu.symm
    obtain ⟨B, hB⟩ := split_off_first (L * (A * P) * C) (u : R) h0 hr hc
    obtain ⟨L', C', d, hL', hC', hd⟩ := ih B
    refine ⟨tailEmbedding n L' * L, P * C * tailEmbedding n C', Fin.cons u d,
      Subgroup.mul_mem _ (tailEmbedding_mem hL') hL,
      Subgroup.mul_mem _ (Subgroup.mul_mem _ hP hC) (tailEmbedding_mem hC'), ?_⟩
    have hrearrange : tailEmbedding n L' * L * A * (P * C * tailEmbedding n C') =
        tailEmbedding n L' * (L * (A * P) * C) * tailEmbedding n C' := by
      simp only [mul_assoc]
    rw [hrearrange, Units.val_mul, Units.val_mul, tailEmbedding_val, tailEmbedding_val, hB,
      splitMatrix_mul, splitMatrix_mul, one_mul, mul_one]
    simp only [Units.val_mul] at hd
    rw [hd, splitMatrix_diagonal]
    congr 1
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

theorem fieldDiagonalReduction : Specs.DeterminantReductionPivots.FieldDiagonalReduction := by
  intro R _
  exact diagonalReductionOfPivot (fieldPivot R)

theorem euclideanDiagonalReduction :
    Specs.DeterminantReductionPivots.EuclideanDiagonalReduction := by
  intro R _
  exact diagonalReductionOfPivot (euclideanPivot R)

theorem semilocalDiagonalReduction :
    Specs.DeterminantReductionPivots.SemilocalDiagonalReduction := by
  intro R _ _
  exact diagonalReductionOfPivot (semilocalPivot R)

end KTheoryFoundations.DeterminantReductionPivots
