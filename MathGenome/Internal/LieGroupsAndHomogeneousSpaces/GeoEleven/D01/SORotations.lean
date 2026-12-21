import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixModels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SORotations
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

open Matrix Set Topology
open scoped Matrix

namespace GeoEleven

open GeoEleven.MatrixModels Specs.GeoEleven.MatrixModels Specs.GeoEleven.SORotations

noncomputable section

/-- Work in matrix coordinates until the final transport to the subgroup of units. -/
private def specialOrthogonalSet (ι : Type) [Fintype ι] [DecidableEq ι] :
    Set (Matrix ι ι ℝ) :=
  { A | Aᵀ * A = 1 ∧ A.det = 1 }

private theorem one_mem_SOSet {ι : Type} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ) ∈ specialOrthogonalSet ι := by
  change (1 : Matrix ι ι ℝ)ᵀ * 1 = 1 ∧ det (1 : Matrix ι ι ℝ) = 1
  simp

private theorem mul_mem_SOSet {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A ∈ specialOrthogonalSet ι) (hB : B ∈ specialOrthogonalSet ι) :
    A * B ∈ specialOrthogonalSet ι := by
  obtain ⟨hA₁, hA₂⟩ := hA
  obtain ⟨hB₁, hB₂⟩ := hB
  change (A * B)ᵀ * (A * B) = 1 ∧ (A * B).det = 1
  constructor
  · rw [transpose_mul, ← mul_assoc, mul_assoc Bᵀ, hA₁, mul_one, hB₁]
  · rw [det_mul, hA₂, hB₂, mul_one]

private theorem submatrix_equiv_mem_SOSet {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : κ ≃ ι) (A : Matrix ι ι ℝ) :
    A.submatrix e e ∈ specialOrthogonalSet κ ↔ A ∈ specialOrthogonalSet ι := by
  change ((A.submatrix e e)ᵀ * A.submatrix e e = 1 ∧ (A.submatrix e e).det = 1) ↔ Aᵀ * A = 1 ∧ A.det = 1
  rw [transpose_submatrix, submatrix_mul_equiv, det_submatrix_equiv_self,
    ← submatrix_one_equiv e]
  exact and_congr_left' ⟨fun h => by
    have h' := congrArg (fun M : Matrix κ κ ℝ => M.submatrix e.symm e.symm) h
    calc
      Aᵀ * A = ((Aᵀ * A).submatrix e e).submatrix e.symm e.symm := by
        ext i j
        simp
      _ = 1 := by simpa only [submatrix_one_equiv] using h',
    fun h => congrArg (fun M : Matrix ι ι ℝ => M.submatrix e e) h⟩

private theorem fromBlocks_mem_SOSet {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (hA : A ∈ specialOrthogonalSet ι) (hB : B ∈ specialOrthogonalSet κ) :
    fromBlocks A 0 0 B ∈ specialOrthogonalSet (ι ⊕ κ) := by
  obtain ⟨hA₁, hA₂⟩ := hA
  obtain ⟨hB₁, hB₂⟩ := hB
  change (fromBlocks A 0 0 B)ᵀ * fromBlocks A 0 0 B = 1 ∧ (fromBlocks A 0 0 B).det = 1
  simp [fromBlocks_transpose, fromBlocks_multiply, hA₁, hB₁, fromBlocks_one,
    det_fromBlocks_zero₂₁, hA₂, hB₂]

private def rotationBlock (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t]

private theorem rotationBlock_zero : rotationBlock 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [rotationBlock, Matrix.one_apply]

private theorem rotationBlock_mem (t : ℝ) : rotationBlock t ∈ specialOrthogonalSet (Fin 2) := by
  change (rotationBlock t)ᵀ * rotationBlock t = 1 ∧ (rotationBlock t).det = 1
  have ht := Real.sin_sq_add_cos_sq t
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotationBlock, mul_apply, Fin.sum_univ_two, transpose_apply, one_apply] <;>
      nlinarith
  · simp [rotationBlock, det_fin_two]
    nlinarith

private theorem rotationBlock_continuous : Continuous rotationBlock := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationBlock] <;> fun_prop

private def axes {ι : Type} (i j : ι) (k : Fin 2) : ι := ![i, j] k

private theorem axes_injective {ι : Type} {i j : ι} (h : i ≠ j) :
    Function.Injective (axes i j) := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [axes]

private def planeEquiv {ι : Type} {i j : ι} (h : i ≠ j) :
    Fin 2 ⊕ ((range (axes i j))ᶜ : Set ι) ≃ ι := by
  classical
  exact ((Equiv.ofInjective _ (axes_injective h)).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl _)

private theorem planeEquiv_inl {ι : Type} {i j : ι} (h : i ≠ j) (k : Fin 2) :
    planeEquiv h (.inl k) = axes i j k := by
  classical
  simp [planeEquiv]

private theorem planeEquiv_inr {ι : Type} {i j : ι} (h : i ≠ j)
    (k : ((range (axes i j))ᶜ : Set ι)) :
    planeEquiv h (.inr k) = k.val := by
  classical
  simp [planeEquiv]

private def planeRotation {ι : Type} [DecidableEq ι] {i j : ι} (h : i ≠ j) (t : ℝ) :
    Matrix ι ι ℝ := by
  classical
  exact (fromBlocks (rotationBlock t) 0 0 1).submatrix (planeEquiv h).symm (planeEquiv h).symm

private theorem planeRotation_mem {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (t : ℝ) : planeRotation h t ∈ specialOrthogonalSet ι := by
  classical
  exact (submatrix_equiv_mem_SOSet (planeEquiv h).symm _).2
    (fromBlocks_mem_SOSet (rotationBlock_mem t) one_mem_SOSet)

private theorem planeRotation_zero {ι : Type} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    planeRotation h 0 = 1 := by
  classical
  unfold planeRotation
  rw [rotationBlock_zero, fromBlocks_one, submatrix_one_equiv]

private theorem planeRotation_continuous {ι : Type} [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    Continuous (planeRotation h) := by
  classical
  apply Continuous.matrix_submatrix
  apply continuous_matrix
  intro a b
  cases a <;> cases b
  · exact rotationBlock_continuous.matrix_elem _ _
  all_goals exact continuous_const

private theorem planeRotation_joined {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (t : ℝ) :
    JoinedIn (specialOrthogonalSet ι) 1 (planeRotation h t) := by
  refine JoinedIn.ofLine (f := fun s : ℝ => planeRotation h (s * t))
    ((planeRotation_continuous h).comp (continuous_id.mul continuous_const)).continuousOn
    (by simp [planeRotation_zero]) (by simp) ?_
  rintro _ ⟨s, _, rfl⟩
  exact planeRotation_mem h (s * t)

open Classical in
private theorem planeRotation_mul_entry {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (t : ℝ) (A : Matrix ι ι ℝ)
    (a : Fin 2 ⊕ ((range (axes i j))ᶜ : Set ι)) (b : ι) :
    (planeRotation h t * A) (planeEquiv h a) b =
      (show Matrix (Fin 2 ⊕ ((range (axes i j))ᶜ : Set ι))
          (Fin 2 ⊕ ((range (axes i j))ᶜ : Set ι)) ℝ from
        fromBlocks (rotationBlock t) 0 0 1 *
          A.submatrix (planeEquiv h) (planeEquiv h)) a ((planeEquiv h).symm b) := by
  classical
  have hBlock : (planeRotation h t).submatrix (planeEquiv h) (planeEquiv h) =
      fromBlocks (rotationBlock t) 0 0 1 := by
    ext u v
    simp [planeRotation]
  have eq := submatrix_mul_equiv (planeRotation h t) A (planeEquiv h) (planeEquiv h) (planeEquiv h)
  rw [hBlock] at eq
  simpa using (congrArg (fun M => M a ((planeEquiv h).symm b)) eq).symm

private theorem planeRotation_mul_first {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (t : ℝ) (A : Matrix ι ι ℝ) (b : ι) :
    (planeRotation h t * A) i b = Real.cos t * A i b + Real.sin t * A j b := by
  classical
  simpa [planeEquiv_inl, axes, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, rotationBlock]
    using planeRotation_mul_entry h t A (.inl 0) b

private theorem planeRotation_mul_second {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (t : ℝ) (A : Matrix ι ι ℝ) (b : ι) :
    (planeRotation h t * A) j b = -Real.sin t * A i b + Real.cos t * A j b := by
  classical
  simpa [planeEquiv_inl, axes, mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, rotationBlock]
    using planeRotation_mul_entry h t A (.inl 1) b

private theorem planeRotation_mul_other {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} (h : i ≠ j) (t : ℝ) (A : Matrix ι ι ℝ) {a : ι} (hai : a ≠ i) (haj : a ≠ j)
    (b : ι) : (planeRotation h t * A) a b = A a b := by
  classical
  let k : ((range (axes i j))ᶜ : Set ι) := ⟨a, by
    rintro ⟨v, hv⟩
    fin_cases v
    · exact hai hv.symm
    · exact haj hv.symm⟩
  simpa [planeEquiv_inr, mul_apply, Fintype.sum_sum_type, Matrix.one_apply, k]
    using planeRotation_mul_entry h t A (.inr k) b

/-- The argument of the pair chooses the rotation with nonnegative first output. -/
private theorem angle_eliminate (x y : ℝ) :
    ∃ t : ℝ, 0 ≤ Real.cos t * x + Real.sin t * y ∧
      -Real.sin t * x + Real.cos t * y = 0 := by
  let z : ℂ := ⟨x, y⟩
  let t := z.arg
  have hx : ‖z‖ * Real.cos t = x := Complex.norm_mul_cos_arg z
  have hy : ‖z‖ * Real.sin t = y := Complex.norm_mul_sin_arg z
  refine ⟨t, ?_, ?_⟩
  · calc
      0 ≤ ‖z‖ := norm_nonneg _
      _ = Real.cos t * x + Real.sin t * y := by
        rw [← hx, ← hy]
        nlinarith [congrArg (‖z‖ * ·) (Real.sin_sq_add_cos_sq t)]
  · rw [← hx, ← hy]
    ring

/-- Successively clear the selected entries of the first column. -/
private theorem clearColumn {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : A ∈ specialOrthogonalSet _) (s : Finset (Fin n)) :
    ∃ B, JoinedIn (specialOrthogonalSet _) A B ∧
      (∀ j ∈ s, B j.succ 0 = 0) ∧ (s.Nonempty → 0 ≤ B 0 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A, JoinedIn.refl hA, by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨B, hp, hzeros, _⟩ := ih
    obtain ⟨t, ht₀, ht₁⟩ := angle_eliminate (B 0 0) (B j.succ 0)
    have h : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    let R := planeRotation h t
    have hstep : JoinedIn (specialOrthogonalSet _) B (R * B) := by
      have hc : Continuous fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ => M * B :=
        continuous_id.mul continuous_const
      have hmap := (planeRotation_joined h t).map hc.continuousOn
      rw [one_mul] at hmap
      exact hmap.mono (by
        rintro _ ⟨M, hM, rfl⟩
        exact mul_mem_SOSet hM hp.target_mem)
    refine ⟨R * B, hp.trans hstep, ?_, fun _ => ?_⟩
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · rw [planeRotation_mul_second h]
        exact ht₁
      · rw [planeRotation_mul_other h t B (Fin.succ_ne_zero k)
          (fun e => hj (Fin.succ_injective _ e ▸ hk))]
        exact hzeros _ hk
    · rw [planeRotation_mul_first h]
      exact ht₀

private def firstCoordinateEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) :=
  ((Equiv.sumComm _ _).trans (Equiv.optionEquivSumPUnit (Fin n)).symm).trans
    (finSuccEquiv n).symm

private theorem firstCoordinateEquiv_inl (n : ℕ) (u : Unit) :
    firstCoordinateEquiv n (.inl u) = 0 := by
  cases u
  simp [firstCoordinateEquiv, finSuccEquiv_symm_none]

private theorem firstCoordinateEquiv_inr {n : ℕ} (j : Fin n) :
    firstCoordinateEquiv n (.inr j) = j.succ := by
  simp [firstCoordinateEquiv, finSuccEquiv_symm_some]

private def extendMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 A).submatrix
    (firstCoordinateEquiv n).symm (firstCoordinateEquiv n).symm

private theorem extendMatrix_continuous {n : ℕ} : Continuous (extendMatrix (n := n)) := by
  apply Continuous.matrix_submatrix
  apply continuous_matrix
  intro i j
  cases i <;> cases j
  all_goals first | exact continuous_const | exact continuous_id.matrix_elem _ _

private theorem extendMatrix_mem_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    extendMatrix A ∈ specialOrthogonalSet _ ↔ A ∈ specialOrthogonalSet _ := by
  rw [extendMatrix, submatrix_equiv_mem_SOSet]
  refine ⟨?_, fromBlocks_mem_SOSet one_mem_SOSet⟩
  rintro ⟨h, hd⟩
  change Aᵀ * A = 1 ∧ A.det = 1
  constructor
  · have hb := congrArg toBlocks₂₂ h
    simpa [fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one] using hb
  · simpa [det_fromBlocks_zero₂₁] using hd

private theorem extendMatrix_one (n : ℕ) :
    extendMatrix (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  rw [extendMatrix, fromBlocks_one, submatrix_one_equiv]

/-- Once the first column is the first coordinate vector, the remaining
entries in the first row vanish, leaving a smaller special orthogonal matrix. -/
private theorem splitFirstColumn {n : ℕ} {B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : B ∈ specialOrthogonalSet _) (hzeros : ∀ j : Fin n, B j.succ 0 = 0)
    (hpos : 0 ≤ B 0 0) :
    ∃ C, C ∈ specialOrthogonalSet (Fin n) ∧ B = extendMatrix C := by
  have horth := hB.1
  have hentry (j : Fin (n + 1)) : B 0 0 * B 0 j = (1 : Matrix (Fin (n + 1)) _ ℝ) 0 j := by
    have h := congrArg (fun M : Matrix (Fin (n + 1)) _ ℝ => M 0 j) horth
    simpa [mul_apply, Fin.sum_univ_succ, hzeros] using h
  have h00 : B 0 0 = 1 := by
    have h := hentry 0
    simp at h
    nlinarith
  have hrow (j : Fin n) : B 0 j.succ = 0 := by
    simpa [h00, Matrix.one_apply, (Fin.succ_ne_zero j).symm] using hentry j.succ
  let C := B.submatrix Fin.succ Fin.succ
  have heq : B = extendMatrix C := by
    ext i j
    obtain ⟨i, rfl⟩ := (firstCoordinateEquiv n).surjective i
    obtain ⟨j, rfl⟩ := (firstCoordinateEquiv n).surjective j
    simp only [extendMatrix, submatrix_apply, Equiv.symm_apply_apply]
    cases i <;> cases j <;>
      simp [firstCoordinateEquiv_inl, firstCoordinateEquiv_inr, h00, hzeros, hrow, C]
  exact ⟨C, (extendMatrix_mem_iff C).mp (heq ▸ hB), heq⟩

private theorem matrix_one_of_det_one {A : Matrix (Fin 1) (Fin 1) ℝ} (hA : A.det = 1) :
    A = 1 := by
  ext i j
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  rw [hi, hj]
  simpa [det_fin_one] using hA

private theorem joined_one_SOSet (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hA : A ∈ specialOrthogonalSet _) : JoinedIn (specialOrthogonalSet _) A 1 := by
  induction n with
  | zero =>
    rw [matrix_one_of_det_one hA.2]
    exact JoinedIn.refl one_mem_SOSet
  | succ n ih =>
    obtain ⟨B, hp, hzeros, hpos⟩ := clearColumn A hA Finset.univ
    obtain ⟨C, hC, heq⟩ := splitFirstColumn hp.target_mem
      (fun j => hzeros j (Finset.mem_univ j)) (hpos Finset.univ_nonempty)
    have hc := (ih C hC).map extendMatrix_continuous.continuousOn
    have hc' := hc.mono (by
      rintro _ ⟨D, hD, rfl⟩
      exact (extendMatrix_mem_iff D).mpr hD)
    rw [← heq, extendMatrix_one] at hc'
    exact hp.trans hc'

private theorem range_subgroupMatrixVal_SO (n : ℕ) :
    range (subgroupMatrixValValue (SOValue n)) = specialOrthogonalSet (Fin n) := by
  ext A
  constructor
  · rintro ⟨a, rfl⟩
    exact (mem_SO (a : GLValue n ℝ)).mp a.property
  · intro hA
    have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hA.2]; exact isUnit_one)
    obtain ⟨u, rfl⟩ := hu
    exact ⟨⟨u, (mem_SO u).mpr hA⟩, rfl⟩

theorem specialOrthogonal_pathConnected : specialOrthogonal_pathConnectedType := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [pathConnectedSpace_iff_univ,
      (subgroupMatrixVal_isEmbedding (SOValue (n + 1))).isInducing.isPathConnected_iff,
      image_univ]
    change IsPathConnected (range (subgroupMatrixValValue (SOValue (n + 1))))
    rw [range_subgroupMatrixVal_SO]
    exact ⟨1, one_mem_SOSet, fun A hA => (joined_one_SOSet n A hA).symm⟩

theorem specialOrthogonal_one_subsingleton : specialOrthogonal_one_subsingletonType := by
  constructor
  intro A B
  apply (subgroupMatrixVal_isEmbedding (SOValue 1)).injective
  have hA := (mem_SO (A : GLValue 1 ℝ)).mp A.property
  have hB := (mem_SO (B : GLValue 1 ℝ)).mp B.property
  exact (matrix_one_of_det_one hA.2).trans (matrix_one_of_det_one hB.2).symm

end

end GeoEleven
