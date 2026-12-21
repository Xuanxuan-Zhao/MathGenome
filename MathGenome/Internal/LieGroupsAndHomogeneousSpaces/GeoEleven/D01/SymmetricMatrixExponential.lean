import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.SymmetricMatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Maps.Proper.Basic

open scoped InnerProductSpace Matrix.Norms.Operator
open NormedSpace Module

noncomputable section

namespace GeoEleven.SymmetricMatrixExponential

open Specs.GeoEleven.SymmetricMatrixExponential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev PositiveDefinite := PositiveDefiniteValue (E := E)

variable [FiniteDimensional ℝ E]

abbrev positiveLog := positiveLogValue (E := E)

private def matrixCoordinates {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℝ E) :
    (E →L[ℝ] E) ≃ₐ[ℝ] Matrix ι ι ℝ :=
  (Module.End.toContinuousLinearMap E).symm.trans (LinearMap.toMatrixAlgEquiv b)

private theorem matrixCoordinates_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (A : E →L[ℝ] E) :
    matrixCoordinates b A = A.toLinearMap.toMatrix b b := rfl

private theorem matrixCoordinates_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (A : E →L[ℝ] E) :
    matrixCoordinates b (exp A) = exp (matrixCoordinates b A) := by
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  exact map_exp (matrixCoordinates b)
    (matrixCoordinates b).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional A

private theorem matrixCoordinates_eigenbasis (A : E →L[ℝ] E)
    (hA : A.toLinearMap.IsSymmetric) :
    matrixCoordinates (hA.eigenvectorBasis rfl).toBasis A = Matrix.diagonal (hA.eigenvalues rfl) := by
  rw [matrixCoordinates_apply]
  simpa using hA.toMatrix_eigenvectorBasis rfl

private theorem matrixCoordinates_exp_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℝ E) (A : E →L[ℝ] E) (d : ι → ℝ)
    (h : matrixCoordinates b A = Matrix.diagonal d) :
    matrixCoordinates b (exp A) = Matrix.diagonal (fun i => Real.exp (d i)) := by
  rw [matrixCoordinates_exp, h, Matrix.exp_diagonal]
  rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]

private theorem repr_apply_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E} {d : ι → ℝ}
    (h : matrixCoordinates b.toBasis A = Matrix.diagonal d) (v : E) (i : ι) :
    b.repr (A v) i = d i * b.repr v i := by
  rw [matrixCoordinates_apply] at h
  have hc := A.toLinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis v
  rw [h] at hc
  simpa only [Matrix.mulVec_diagonal, ContinuousLinearMap.coe_coe, ← b.coe_toBasis_repr_apply] using (congrFun hc i).symm

private theorem inner_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E} {d : ι → ℝ}
    (h : matrixCoordinates b.toBasis A = Matrix.diagonal d) (x y : E) :
    ⟪A x, y⟫_ℝ = ∑ i, d i * b.repr x i * b.repr y i := by
  rw [← b.sum_inner_mul_inner (A x) y]
  simp_rw [← real_inner_comm (A x), ← b.repr_apply_apply, repr_apply_diagonal b h]

private theorem symmetric_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E) {A : E →L[ℝ] E} {d : ι → ℝ}
    (h : matrixCoordinates b.toBasis A = Matrix.diagonal d) : A.toLinearMap.IsSymmetric := by
  intro x y
  change ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ
  rw [real_inner_comm (A y) x, inner_diagonal b h, inner_diagonal b h]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem exp_positiveDefinite (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric) :
    PositiveDefinite (exp A) := by
  let b := hA.eigenvectorBasis rfl
  have hd := matrixCoordinates_exp_diagonal b.toBasis A _ (matrixCoordinates_eigenbasis A hA)
  refine ⟨symmetric_diagonal b hd, fun v hv => ?_⟩
  rw [inner_diagonal b hd]
  have hex : ∃ i, b.repr v i ≠ 0 := by
    by_contra! h
    apply hv
    apply b.repr.injective
    ext i
    simpa using h i
  obtain ⟨i, hi⟩ := hex
  simp_rw [mul_assoc, ← pow_two]
  refine Finset.sum_pos' (fun j _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ⟨i, by simp, ?_⟩
  exact mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi)

private theorem log_coordinates (P : E →L[ℝ] E) (hP : PositiveDefinite P) :
    matrixCoordinates (hP.1.eigenvectorBasis rfl).toBasis (positiveLog P hP) =
      Matrix.diagonal (fun i => Real.log (hP.1.eigenvalues rfl i)) :=
  (matrixCoordinates (hP.1.eigenvectorBasis rfl).toBasis).apply_symm_apply _

private theorem positive_eigenvalues (P : E →L[ℝ] E) (hP : PositiveDefinite P)
    (i : Fin (Module.finrank ℝ E)) :
    0 < hP.1.eigenvalues rfl i := by
  let b := hP.1.eigenvectorBasis rfl
  have hb : b i ≠ 0 := b.orthonormal.ne_zero i
  have h := hP.2 (b i) hb
  change 0 < ⟪P.toLinearMap (b i), b i⟫_ℝ at h
  rwa [hP.1.apply_eigenvectorBasis, real_inner_smul_left, real_inner_self_eq_norm_sq,
    b.norm_eq_one, one_pow, mul_one] at h

private theorem log_rightInverse (P : E →L[ℝ] E) (hP : PositiveDefinite P) :
    (positiveLog P hP).toLinearMap.IsSymmetric ∧ exp (positiveLog P hP) = P := by
  let b := hP.1.eigenvectorBasis rfl
  refine ⟨symmetric_diagonal b (log_coordinates P hP), ?_⟩
  apply (matrixCoordinates b.toBasis).injective
  rw [matrixCoordinates_exp_diagonal _ _ _ (log_coordinates P hP),
    matrixCoordinates_eigenbasis P hP.1]
  simp_rw [Real.exp_log (positive_eigenvalues P hP _)]

theorem positiveLogEigenvector : positiveLogEigenvectorType := by
  intro E _ _ _ P hP eigenvalue v hv
  let b := hP.1.eigenvectorBasis rfl
  apply b.repr.injective
  ext i
  have hi : hP.1.eigenvalues rfl i * b.repr v i = eigenvalue * b.repr v i := by
    rw [← repr_apply_diagonal b (matrixCoordinates_eigenbasis P hP.1), hv]
    simp
  change b.repr (positiveLog P hP v) i = b.repr (eigenvalue.log • v) i
  rw [repr_apply_diagonal b (log_coordinates P hP)]
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul]
  rcases mul_eq_mul_right_iff.mp hi with he | hz
  · rw [he]
  · simp [hz]

private theorem log_leftInverse (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric)
    (hP : PositiveDefinite (exp A)) : positiveLog (exp A) hP = A := by
  let b := hA.eigenvectorBasis rfl
  apply ContinuousLinearMap.coe_injective
  apply b.toBasis.ext
  intro i
  change positiveLog (exp A) hP (b i) = A (b i)
  have he : exp A (b i) = Real.exp (hA.eigenvalues rfl i) • b i := by
    have hd := matrixCoordinates_eigenbasis A hA
    have hexp := matrixCoordinates_exp_diagonal b.toBasis A _ hd
    apply b.repr.injective
    ext j
    change b.repr (exp A (b i)) j = b.repr (Real.exp (hA.eigenvalues rfl i) • b i) j
    rw [repr_apply_diagonal b hexp]
    simp only [map_smul, PiLp.smul_apply, smul_eq_mul, ← b.coe_toBasis_repr_apply]
    simp only [← b.coe_toBasis, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst j
      rfl
    · simp [h]
  rw [positiveLogEigenvector (exp A) hP _ _ he, Real.log_exp]
  exact (hA.apply_eigenvectorBasis rfl i).symm

private theorem exp_injOn_symmetric :
    Set.InjOn (exp : (E →L[ℝ] E) → E →L[ℝ] E) {A | A.toLinearMap.IsSymmetric} := by
  intro A hA B hB hab
  have hPA := exp_positiveDefinite A hA
  have hPB := exp_positiveDefinite B hB
  calc
    A = positiveLog (exp A) hPA := (log_leftInverse A hA hPA).symm
    _ = positiveLog (exp B) hPB := by congr
    _ = B := log_leftInverse B hB hPB

theorem expBijOn : expBijOnType := by
  intro E _ _ _
  exact ⟨fun A hA => exp_positiveDefinite A hA, exp_injOn_symmetric,
    fun P hP => ⟨positiveLog P hP, (log_rightInverse P hP).1, (log_rightInverse P hP).2⟩⟩

theorem positiveLogInverse : positiveLogInverseType := by
  intro E _ _ _
  exact ⟨log_rightInverse, log_leftInverse⟩

theorem detExp : detExpType := by
  intro E _ _ _ A hA
  let b := (hA.eigenvectorBasis rfl).toBasis
  change LinearMap.det (exp A).toLinearMap = _
  rw [← LinearMap.det_toMatrix b (exp A).toLinearMap,
    LinearMap.trace_eq_matrix_trace ℝ b A.toLinearMap,
    ← matrixCoordinates_apply, ← matrixCoordinates_apply,
    matrixCoordinates_exp_diagonal _ _ _ (matrixCoordinates_eigenbasis A hA),
    matrixCoordinates_eigenbasis A hA, Matrix.det_diagonal, Matrix.trace_diagonal, Real.exp_sum]

theorem isOpenPositiveDefinite : isOpenPositiveDefiniteType := by
  intro E _ _ _
  let S := {A : E →L[ℝ] E // A.toLinearMap.IsSymmetric}
  let U := Metric.sphere (0 : E) 1
  let : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q : S × U → ℝ := fun p => ⟪p.1.val p.2.val, p.2.val⟫_ℝ
  have hq : Continuous q := by
    have hf : Continuous (fun p : S × U => p.1.val) := continuous_subtype_val.comp continuous_fst
    have hg : Continuous (fun p : S × U => p.2.val) := continuous_subtype_val.comp continuous_snd
    exact (hf.clm_apply hg).inner hg
  have hc : IsClosed (Prod.fst '' {p : S × U | q p ≤ 0}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le hq continuous_const)
  change IsOpen ({P : S | PositiveDefinite P.val})
  convert hc.isOpen_compl using 1
  ext P
  change PositiveDefinite P.val ↔ ¬ P ∈ Prod.fst '' {p : S × U | q p ≤ 0}
  constructor
  · rintro hP ⟨⟨Q, u⟩, hu, rfl⟩
    have hn : ‖u.val‖ = 1 := by simpa only [U, Metric.mem_sphere, dist_zero_right] using u.property
    have hne : u.val ≠ 0 := by
      intro h
      simp [h] at hn
    exact (not_le_of_gt (hP.2 _ hne)) hu
  · intro h
    refine ⟨P.property, fun v hv => ?_⟩
    let u : U := ⟨(‖v‖⁻¹ : ℝ) • v, by simpa [U, Metric.mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hv⟩
    have hp : 0 < q (P, u) := lt_of_not_ge fun hn => h ⟨(P, u), hn, rfl⟩
    change 0 < ⟪P.val ((‖v‖⁻¹ : ℝ) • v), (‖v‖⁻¹ : ℝ) • v⟫_ℝ at hp
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc] at hp
    exact pos_of_mul_pos_right hp (mul_nonneg (by positivity) (by positivity))

end GeoEleven.SymmetricMatrixExponential
