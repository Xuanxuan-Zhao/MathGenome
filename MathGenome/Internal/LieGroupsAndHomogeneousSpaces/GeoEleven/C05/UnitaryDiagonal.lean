import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.UnitaryDiagonal
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.MatrixModels
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusDefs
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Group.Units

noncomputable section

open Matrix Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix.Norms.Elementwise

namespace GeoEleven.UnitaryDiagonal

open GeoEleven.MatrixModels
open Specs.GeoEleven.UnitaryDiagonal

abbrev diagonalCircle (n : ℕ) : (Fin n → Circle) →* U n := diagonalCircleValue n
abbrev diagonalTorus (n : ℕ) : Subgroup (U n) := diagonalTorusValue n

private abbrev val {n : ℕ} := subgroupMatrixVal (U n)

private theorem val_embedding (n : ℕ) : IsEmbedding (val (n := n)) :=
  subgroupMatrixVal_isEmbedding (U n)

private theorem val_diagonal {n : ℕ} (z : Fin n → Circle) :
    val (diagonalCircle n z) = diagonal (fun i => (z i : ℂ)) := rfl

private theorem val_unitary {n : ℕ} (x : U n) :
    star (val x) * val x = 1 :=
  (mem_isometrySubgroup x.val).mp x.prop

private theorem diagonalCircle_injective (n : ℕ) :
    Function.Injective (diagonalCircle n) := by
  intro z w h
  have hm := congrArg (val (n := n)) h
  rw [val_diagonal, val_diagonal] at hm
  exact funext fun i => Subtype.ext (congrFun (diagonal_injective hm) i)

private theorem diagonalCircle_continuous (n : ℕ) : Continuous (diagonalCircle n) := by
  apply (val_embedding n).continuous_iff.mpr
  change Continuous (fun z : Fin n → Circle => diagonal (fun i => (z i : ℂ)))
  exact Continuous.matrix_diagonal (continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_apply i))

theorem diagonalEquiv (n : ℕ) :
    ∃ e : (Fin n → Circle) ≃* diagonalTorus n, Continuous e ∧ Continuous e.symm ∧
      ∀ z, (e z : U n) = diagonalCircle n z := by
  let f := (diagonalCircle n).rangeRestrict
  let e : (Fin n → Circle) ≃* diagonalTorus n :=
    MulEquiv.ofBijective f ⟨fun _ _ h => diagonalCircle_injective n (congrArg Subtype.val h),
      fun ⟨_, z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  have hc : Continuous e := (diagonalCircle_continuous n).subtype_mk _
  exact ⟨e, hc, hc.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv), fun _ => rfl⟩

theorem diagonalSmooth : diagonalSmoothType := by
  intro n E M _ _ _ _ _ f
  let : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  have hentry (x : M) (i j : Fin n) :
      Specs.GeoEleven.MatrixModels.subgroupMatrixValValue (Specs.GeoEleven.MatrixModels.UValue n) (diagonalCircleValue n (f x)) i j =
        diagonal (fun k => (f x k : ℂ)) i j := rfl
  rw [contMDiff_pi_iff, contMDiff_pi_module_iff]
  constructor
  · intro h i
    apply contMDiff_pi_module_iff.mpr
    intro j
    by_cases hij : i = j
    · subst j
      simp only [hentry, diagonal_apply_eq]
      exact (contMDiff_coe_sphere (E := ℂ) (m := ∞) (n := 1)).comp (h i)
    · simpa only [hentry, diagonal_apply_ne _ hij] using
        (contMDiff_const : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun _ : M => (0 : ℂ)))
  · intro h i
    have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => (f x i : ℂ)) := by
      simpa only [hentry, diagonal_apply_eq] using contMDiff_pi_module_iff.mp (h i) i
    exact hi.codRestrict_sphere (n := 1) (fun x => (f x i).prop)

private theorem norm_entry_le_one {n : ℕ} {A : CMatrix n}
    (hA : star A * A = 1) (i j : Fin n) : ‖A i j‖ ≤ 1 := by
  have hh := congrArg (fun M : CMatrix n => M j j) hA
  simp only [mul_apply, star_eq_conjTranspose, conjTranspose_apply, one_apply_eq] at hh
  simp_rw [Complex.star_def, mul_comm (conj _) _, Complex.mul_conj] at hh
  have hsum : ∑ k, Complex.normSq (A k j) = 1 := by exact_mod_cast hh
  have hle := Finset.single_le_sum
    (f := fun k => Complex.normSq (A k j))
    (fun k _ => Complex.normSq_nonneg (A k j)) (Finset.mem_univ i)
  rw [hsum, Complex.normSq_eq_norm_sq] at hle
  nlinarith [norm_nonneg (A i j)]

theorem unitaryCompact : unitaryCompactType := by
  intro n
  have hr : Set.range (val (n := n)) = {A : CMatrix n | star A * A = 1} := by
    ext A
    exact ⟨fun ⟨x, hx⟩ => hx ▸ val_unitary x, fun h =>
      ⟨unitarySubgroupUnitsEquiv.symm ⟨A, mem_unitaryGroup_iff'.mpr h⟩, rfl⟩⟩
  have hclosed : IsClosed {A : CMatrix n | star A * A = 1} :=
    isClosed_eq (continuous_star.mul continuous_id) continuous_const
  have hc := (isCompact_closedBall (0 : CMatrix n) 1).of_isClosed_subset hclosed
    (fun A hA => by
      rw [Metric.mem_closedBall, dist_zero_right, Matrix.norm_le_iff zero_le_one]
      exact norm_entry_le_one hA)
  apply isCompact_univ_iff.mp
  apply (val_embedding n).isCompact_iff.mpr
  change IsCompact ((val (n := n) : U n → CMatrix n) '' Set.univ)
  rw [Set.image_univ, hr]
  exact hc

private theorem eq_diagonal_of_offDiagonal_zero {n : ℕ} (A : CMatrix n)
    (h : ∀ i j, i ≠ j → A i j = 0) : A = diagonal (fun i => A i i) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp
  · rw [diagonal_apply_ne _ hij, h i j hij]

private theorem mem_diagonalTorus_iff {n : ℕ} (x : U n) :
    x ∈ diagonalTorus n ↔ ∀ i j, i ≠ j → val x i j = 0 := by
  constructor
  · intro hx i j hij
    change x ∈ (diagonalCircle n).range at hx
    obtain ⟨z, rfl⟩ := hx
    rw [val_diagonal, diagonal_apply_ne _ hij]
  · intro h
    have hd := eq_diagonal_of_offDiagonal_zero (val x) h
    have hu : diagonal (fun i => val x i i) ∈ unitary (CMatrix n) := by
      rw [← hd]
      exact mem_unitaryGroup_iff'.mpr (val_unitary x)
    rw [diagonal_mem_unitary, Unitary.mem_iff_star_mul_self] at hu
    let z (i : Fin n) : Circle := ⟨val x i i, by
      have hi := congrFun hu i
      change star (val x i i) * val x i i = 1 at hi
      rw [Complex.star_def, mul_comm, Complex.mul_conj] at hi
      have hn : Complex.normSq (val x i i) = 1 := by exact_mod_cast hi
      change val x i i ∈ Metric.sphere 0 1
      rw [Metric.mem_sphere, dist_zero_right]
      rw [Complex.normSq_eq_norm_sq] at hn
      nlinarith [norm_nonneg (val x i i)]⟩
    exact ⟨z, (val_embedding n).injective hd.symm⟩

theorem matrixCentralizer : matrixCentralizerType := by
  intro n A
  constructor
  · intro h i j hij
    let z (k : Fin n) : Circle := if k = i then -1 else 1
    let t : diagonalTorus n := ⟨diagonalCircle n z, ⟨z, rfl⟩⟩
    have ht := (h t).eq
    change A * val (diagonalCircle n z) = val (diagonalCircle n z) * A at ht
    rw [val_diagonal] at ht
    have he := congrArg (fun M : CMatrix n => M i j) ht
    simp [mul_diagonal, diagonal_mul, z, hij.symm] at he
    linear_combination he / 2
  · intro h t
    obtain ⟨z, hz⟩ := t.prop
    change diagonalCircle n z = t.val at hz
    change Commute A (val t.val)
    rw [← hz, val_diagonal, eq_diagonal_of_offDiagonal_zero A h]
    exact (commute_iff_eq _ _).mpr (by simp [diagonal_mul_diagonal, mul_comm])

theorem diagonalCentralizer (n : ℕ) :
    Subgroup.centralizer (diagonalTorus n : Set (U n)) = diagonalTorus n := by
  ext x
  rw [Subgroup.mem_centralizer_iff, mem_diagonalTorus_iff, ← matrixCentralizer n]
  constructor
  · intro h t
    exact (show Commute t.val x from h t.val t.prop).symm.map val
  · intro h t ht
    apply (val_embedding n).injective
    exact (h ⟨t, ht⟩).symm.eq

theorem diagonalMaximal (n : ℕ) : IsMaximalTorus (diagonalTorus n) := by
  obtain ⟨e, _, _, _⟩ := diagonalEquiv n
  have hc : Continuous (diagonalCircle n) := diagonalCircle_continuous n
  have hr : (diagonalTorus n : Set (U n)) = range (diagonalCircle n) := rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [hr]
    exact isCompact_range hc
  · rw [hr]
    exact isConnected_range hc
  · intro x y
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b, rfl⟩ := e.surjective y
    exact (e.map_mul a b).symm.trans ((congrArg e (mul_comm a b)).trans (e.map_mul b a))
  · intro T hT hle
    refine le_antisymm (fun x hx => ?_) hle
    rw [← diagonalCentralizer n, Subgroup.mem_centralizer_iff]
    intro t ht
    exact congrArg Subtype.val (hT.2.2 ⟨t, hle ht⟩ ⟨x, hx⟩)

/-- The two Hermitian parts of a unitary matrix commute, so their joint
eigenspaces admit a subordinate orthonormal basis. -/
private theorem unitary_eigenbasis {n : ℕ} (A : U n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) (d : Fin n → ℂ),
      ∀ i j, (val A *ᵥ WithLp.ofLp (b j)) i = d j * b j i := by
  classical
  let M := val A
  let H : CMatrix n := M + star M
  let K : CMatrix n := Complex.I • (M - star M)
  have hH : H.IsHermitian := by
    change star H = H
    simp [H, add_comm]
  have hK : K.IsHermitian := by
    change star (Complex.I • (M - star M)) = Complex.I • (M - star M)
    rw [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_star,
      neg_smul, ← smul_neg, neg_sub]
  have hM : Commute M (star M) :=
    (commute_iff_eq _ _).2 ((mul_eq_one_comm.mp (val_unitary A)).trans (val_unitary A).symm)
  have hHK : Commute H K :=
    ((Commute.refl M).add_left hM.symm |>.sub_right
      (hM.add_left (Commute.refl (star M)))).smul_right Complex.I
  have hS := isSymmetric_toEuclideanLin_iff.mpr hH
  have hT := isSymmetric_toEuclideanLin_iff.mpr hK
  let S := H.toEuclideanLin
  let T := K.toEuclideanLin
  have hST : Commute S T := hHK.map (Matrix.toLpLinAlgEquiv 2)
  have hI := hS.directSum_isInternal_of_commute hT hST
  have hO := hS.orthogonalFamily_eigenspace_inf_eigenspace hT
  let V (p : ℂ × ℂ) := Module.End.eigenspace S p.2 ⊓ Module.End.eigenspace T p.1
  let v (p : ℂ × ℂ) := stdOrthonormalBasis ℂ (V p)
  let B := hI.collectedBasis (fun p => (v p).toBasis)
  have hB : Orthonormal ℂ B :=
    hI.collectedBasis_orthonormal hO (fun p => (v p).orthonormal)
  have := Module.Finite.finite_basis B
  let : Fintype (Σ p : ℂ × ℂ, Fin (Module.finrank ℂ (V p))) := Fintype.ofFinite _
  have hn : Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) = n := finrank_euclideanSpace_fin
  let e := Fintype.equivFinOfCardEq ((Module.finrank_eq_card_basis B).symm.trans hn)
  let B' := B.reindex e
  have hB' : Orthonormal ℂ B' := by
    simpa only [B', Module.Basis.coe_reindex] using hB.comp e.symm e.symm.injective
  let b := B'.toOrthonormalBasis hB'
  let l (j : Fin n) := (e.symm j).1
  refine ⟨b, fun j => ((l j).2 - Complex.I * (l j).1) / 2, ?_⟩
  intro i j
  have hj : b j ∈ V (l j) := by
    simpa only [b, Module.Basis.coe_toOrthonormalBasis, B', Module.Basis.reindex_apply, l]
      using hI.collectedBasis_mem (fun p => (v p).toBasis) (e.symm j)
  have ejH := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i)
    (Module.End.mem_eigenspace_iff.mp hj.1)
  have ejK := congrArg (fun v : EuclideanSpace ℂ (Fin n) => v i)
    (Module.End.mem_eigenspace_iff.mp hj.2)
  change (H *ᵥ WithLp.ofLp (b j)) i = (l j).2 * b j i at ejH
  change (K *ᵥ WithLp.ofLp (b j)) i = (l j).1 * b j i at ejK
  simp only [H, add_mulVec, Pi.add_apply] at ejH
  simp only [K, smul_mulVec, Pi.smul_apply, smul_eq_mul, sub_mulVec, Pi.sub_apply] at ejK
  change (M *ᵥ WithLp.ofLp (b j)) i = _
  linear_combination (ejH - Complex.I * ejK +
    ((M *ᵥ WithLp.ofLp (b j)) i - (star M *ᵥ WithLp.ofLp (b j)) i) * Complex.I_mul_I) / 2

theorem unitaryDiagonalize (n : ℕ) (A : U n) :
    ∃ (P : U n) (z : Fin n → Circle), A = P * diagonalCircle n z * P⁻¹ := by
  obtain ⟨b, d, hb⟩ := unitary_eigenbasis A
  let b₀ := EuclideanSpace.basisFun (Fin n) ℂ
  let P : U n := unitarySubgroupUnitsEquiv.symm
    ⟨b₀.toBasis.toMatrix b.toBasis, b₀.toMatrix_orthonormalBasis_mem_unitary b⟩
  have hP (i j : Fin n) : val P i j = b j i := rfl
  have hAP : val A * val P = val P * diagonal d := by
    ext i j
    rw [mul_apply, mul_diagonal, hP, mul_comm]
    simpa only [mulVec, dotProduct, hP] using hb i j
  have he : val (P⁻¹ * A * P) = diagonal d := by
    rw [map_mul, map_mul, mul_assoc, hAP, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  obtain ⟨z, hz⟩ := (mem_diagonalTorus_iff (P⁻¹ * A * P)).mpr
    (fun i j hij => by rw [he, diagonal_apply_ne _ hij])
  refine ⟨P, z, ?_⟩
  change diagonalCircle n z = P⁻¹ * A * P at hz
  rw [hz]
  group

theorem unitaryPathConnected (n : ℕ) : PathConnectedSpace (U n) := by
  have h (A : U n) : Joined 1 A := by
    obtain ⟨P, z, rfl⟩ := unitaryDiagonalize n A
    have hc : Continuous (fun z : Fin n → Circle => P * diagonalCircle n z * P⁻¹) :=
      (continuous_const.mul (diagonalCircle_continuous n)).mul continuous_const
    simpa using (PathConnectedSpace.joined 1 z).map hc
  exact ⟨⟨1⟩, fun A B => (h A).symm.trans (h B)⟩

end GeoEleven.UnitaryDiagonal
