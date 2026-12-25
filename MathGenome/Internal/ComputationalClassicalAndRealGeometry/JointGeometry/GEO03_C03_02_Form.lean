import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Quadrics
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_02_Form
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open Matrix WithLp
open scoped InnerProductSpace

namespace JointGeometry.QuadricForm

open QuadricFormSpec

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

omit [DecidableEq ι] in
private theorem dot_eq_inner (x y : E) : ofLp x ⬝ᵥ ofLp y = ⟪x, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- The image and kernel split the coefficient, and the image component can be canceled
by a translation within the image. -/
theorem orthogonal_decomposition : orthogonalDecomposition := by
  intro ι _ _ q
  have hs := Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (Matrix.isHermitian_iff_isSymm.mpr q.symmetric)
  have hk : q.A.toEuclideanLin.ker = q.A.toEuclideanLin.rangeᗮ := by
    rw [LinearMap.orthogonal_range, hs.adjoint_eq]
  have hu : rangeComponent q ∈ q.A.toEuclideanLin.range := Submodule.starProjection_apply_mem _ _
  have hn : kernelComponent q ∈ q.A.toEuclideanLin.ker := Submodule.starProjection_apply_mem _ _
  refine ⟨hk, hu, hn, ?_, ?_⟩
  · have hdiff : kernelComponent q = toLp 2 q.b - rangeComponent q := by
      apply Submodule.eq_starProjection_of_mem_orthogonal
      · rw [hk]
        exact q.A.toEuclideanLin.range.sub_starProjection_mem_orthogonal _
      · rw [sub_sub_cancel, hk]
        exact Submodule.le_orthogonal_orthogonal _ hu
    rw [hdiff]
    abel
  · obtain ⟨z, hz⟩ := LinearMap.mem_range.mp (Submodule.neg_mem _ hu)
    refine ⟨q.A.toEuclideanLin.range.starProjection z, Submodule.starProjection_apply_mem _ _, ?_⟩
    have ho := q.A.toEuclideanLin.range.sub_starProjection_mem_orthogonal z
    rw [← hk, LinearMap.mem_ker, map_sub, sub_eq_zero] at ho
    exact ho.symm.trans hz

private theorem translated_eval (q : Quadrics.AffineQuadric ι)
    (h z : E) (hh : q.A.toEuclideanLin h = -rangeComponent q) :
    Quadrics.affineEval q (ofLp (h + z)) =
      ⟪z, q.A.toEuclideanLin z⟫_ℝ + 2 * ⟪kernelComponent q, z⟫_ℝ +
        Quadrics.affineEval q (ofLp h) := by
  have hd := (orthogonal_decomposition q).2.2.2.1
  have hb : q.A.toEuclideanLin h + toLp 2 q.b = kernelComponent q := by
    rw [hh, ← hd, neg_add_cancel_left]
  have hb' : q.A *ᵥ ofLp h + q.b = ofLp (kernelComponent q) :=
    congrArg ofLp hb
  have hs : ofLp h ⬝ᵥ (q.A *ᵥ ofLp z) = ofLp z ⬝ᵥ (q.A *ᵥ ofLp h) := by
    simpa only [q.symmetric.eq] using Matrix.dotProduct_transpose_mulVec q.A (ofLp h) (ofLp z)
  change Quadrics.affineEval q (ofLp h + ofLp z) = _
  rw [← dot_eq_inner, ← dot_eq_inner, ← hb']
  change Quadrics.affineEval q (ofLp h + ofLp z) =
    (ofLp z ⬝ᵥ (q.A *ᵥ ofLp z)) + 2 * ((q.A *ᵥ ofLp h + q.b) ⬝ᵥ ofLp z) +
      Quadrics.affineEval q (ofLp h)
  simp only [Quadrics.affineEval, QuadricsSpec.affineEval, mulVec_add, dotProduct_add,
    add_dotProduct, hs]
  rw [dotProduct_comm (q.A *ᵥ ofLp h) (ofLp z)]
  ring

/-- A critical point exists precisely when the kernel component vanishes. In that case
the critical points form the translate of the kernel, with a common polynomial value. -/
theorem critical_points : criticalPoints := by
  intro ι _ _ q h hh x
  obtain ⟨hk, _, hn, hd, _⟩ := orthogonal_decomposition q
  have he : q.A.toEuclideanLin (x - h) + kernelComponent q =
      q.A.toEuclideanLin x + toLp 2 q.b := by
    rw [map_sub, hh, ← hd]
    abel
  have hc : Quadrics.IsCritical q (ofLp x) ↔
      q.A.toEuclideanLin (x - h) + kernelComponent q = 0 := by
    rw [he]
    change ofLp (q.A.toEuclideanLin x + toLp 2 q.b) = 0 ↔ _
    exact WithLp.ofLp_eq_zero 2
  have hz : Quadrics.IsCritical q (ofLp x) ↔
      kernelComponent q = 0 ∧ x - h ∈ q.A.toEuclideanLin.ker := by
    rw [hc, LinearMap.mem_ker]
    constructor
    · intro hzero
      have hr : kernelComponent q ∈ q.A.toEuclideanLin.range := by
        rw [eq_neg_of_add_eq_zero_right hzero]
        exact Submodule.neg_mem _ (LinearMap.mem_range_self _ _)
      have hinf : kernelComponent q ∈ q.A.toEuclideanLin.range ⊓ q.A.toEuclideanLin.rangeᗮ :=
        ⟨hr, hk ▸ hn⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hinf
      exact ⟨hinf, by simpa [hinf] using hzero⟩
    · rintro ⟨hz, hv⟩
      rw [hz, hv, add_zero]
  refine ⟨hz, fun hcr ↦ ?_⟩
  obtain ⟨hb, hx⟩ := hz.mp hcr
  have ha := translated_eval q h (x - h) hh
  have hsum : h + (x - h) = x := by abel
  simpa [hsum, hb, LinearMap.mem_ker.mp hx] using ha

omit [DecidableEq ι] in
private theorem apply_basis_coordinates
    (A : E →ₗ[ℝ] E) (B : OrthonormalBasis ι ℝ E) (eigen : ι → ℝ)
    (he : ∀ i, A (B i) = eigen i • B i) (z : E) :
    A (B.repr.symm z) = B.repr.symm (toLp 2 (fun i => eigen i * z i)) := by
  rw [← B.sum_repr_symm z, ← B.sum_repr_symm (toLp 2 _), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, he, smul_smul, mul_comm]

omit [DecidableEq ι] in
private theorem inner_diagonal
    (A : E →ₗ[ℝ] E) (B : OrthonormalBasis ι ℝ E) (eigen : ι → ℝ)
    (he : ∀ i, A (B i) = eigen i • B i) (y : ι → ℝ) :
    ⟪B.repr.symm (toLp 2 y), A (B.repr.symm (toLp 2 y))⟫_ℝ =
      diagonalEval eigen y := by
  rw [apply_basis_coordinates A B eigen he, B.repr.symm.inner_map_map, ← dot_eq_inner]
  change (∑ i, y i * (eigen i * y i)) = _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [DecidableEq ι] in
private theorem axes_orthogonal (B : OrthonormalBasis ι ℝ E) :
    QuadricsSpec.IsOrthogonal (axes B) := by
  intro x y
  change ofLp (B.repr.symm (toLp 2 x)) ⬝ᵥ ofLp (B.repr.symm (toLp 2 y)) = _
  rw [dot_eq_inner, B.repr.symm.inner_map_map, ← dot_eq_inner]

omit [DecidableEq ι] in
private theorem align_kernel_axis
    (A : E →ₗ[ℝ] E) (hk : A.ker = A.rangeᗮ) (B : OrthonormalBasis ι ℝ E)
    (eigen : ι → ℝ) (he : ∀ i, A (B i) = eigen i • B i)
    {b : E} (hb : b ∈ A.ker) (hb₀ : b ≠ 0) :
    ∃ (C : OrthonormalBasis ι ℝ E) (j : ι),
      (∀ i, A (C i) = eigen i • C i) ∧ eigen j = 0 ∧ b = ‖b‖ • C j := by
  have hAz : A b = 0 := LinearMap.mem_ker.mp hb
  have hprod (i : ι) : eigen i * B.repr b i = 0 := by
    have hz := apply_basis_coordinates A B eigen he (B.repr b)
    rw [B.repr.symm_apply_apply, hAz] at hz
    have hz' := congrArg B.repr hz
    simpa only [map_zero, B.repr.apply_symm_apply, ofLp_zero, Pi.zero_apply] using
      congrArg (fun x : E ↦ x i) hz'.symm
  obtain ⟨j, hj⟩ : ∃ j, eigen j = 0 := by
    by_contra! hz
    apply hb₀
    apply B.repr.injective
    apply ofLp_injective 2
    funext i
    simpa only [map_zero, ofLp_zero, Pi.zero_apply] using
      (mul_eq_zero.mp (hprod i)).resolve_left (hz i)
  let u : E := ‖b‖⁻¹ • b
  have hnorm : ‖u‖ = 1 := by
    rw [show u = ‖b‖⁻¹ • b from rfl, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb₀)]
  have hu : u ∈ A.ker := Submodule.smul_mem _ _ hb
  have hjker : B j ∈ A.ker := by
    rw [LinearMap.mem_ker, he, hj, zero_smul]
  let L : Submodule ℝ E := ℝ ∙ (B j - u)
  let R : E ≃ₗᵢ[ℝ] E := Lᗮ.reflection
  have hL : L ≤ A.ker :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (Submodule.sub_mem _ hjker hu)
  have hRj : R (B j) = u :=
    Submodule.reflection_sub ((B.orthonormal.1 j).trans hnorm.symm)
  have hRrange (v : E) (hv : v ∈ A.range) : R v = v := by
    apply Submodule.reflection_mem_subspace_eq_self
    exact Submodule.orthogonal_le hL (hk ▸ A.range.le_orthogonal_orthogonal hv)
  have hAR (v : E) : A (R v) = A v := by
    have hp : A (L.starProjection v) = 0 :=
      LinearMap.mem_ker.mp (hL (L.starProjection_apply_mem v))
    change A (Lᗮ.reflection v) = A v
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply, map_neg,
      map_sub, map_nsmul, hp]
    simp
  refine ⟨B.map R, j, ?_, hj, ?_⟩
  · intro i
    rw [OrthonormalBasis.map_apply, hAR, ← R.map_smul, ← he,
      hRrange _ (LinearMap.mem_range_self _ _)]
  · rw [OrthonormalBasis.map_apply, hRj]
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hb₀), one_smul]

private theorem eval_on_axes (q : Quadrics.AffineQuadric ι)
    (B : OrthonormalBasis ι ℝ E) (eigen : ι → ℝ)
    (he : ∀ i, q.A.toEuclideanLin (B i) = eigen i • B i)
    (h : E) (hh : q.A.toEuclideanLin h = -rangeComponent q) (y : ι → ℝ) :
    Quadrics.affineEval q (axes B y + ofLp h) =
      diagonalEval eigen y + 2 * ⟪kernelComponent q, B.repr.symm (toLp 2 y)⟫_ℝ +
        Quadrics.affineEval q (ofLp h) := by
  rw [← inner_diagonal _ B eigen he]
  have haxes : axes B y + ofLp h = ofLp (h + B.repr.symm (toLp 2 y)) :=
    add_comm _ _
  rw [haxes]
  exact translated_eval q h (B.repr.symm (toLp 2 y)) hh

/-- Orthogonal axes and a translation put the polynomial into its centered or
noncentered diagonal form, retaining the eigenvalues with multiplicities. -/
theorem normal_forms : normalForms := by
  intro ι _ _ q h hh
  let hA : q.A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr q.symmetric
  let B := hA.eigenvectorBasis
  let eigen := hA.eigenvalues
  have he (i : ι) : q.A.toEuclideanLin (B i) = eigen i • B i :=
    ofLp_injective 2 (hA.mulVec_eigenvectorBasis i)
  have hm : Quadrics.eigenvalueMultiset q = Finset.univ.val.map eigen :=
    Quadrics.eigenvalueMultiset_eq_eigenvalues q hA
  by_cases hb : kernelComponent q = 0
  · refine ⟨B, eigen, he, hm, axes_orthogonal B, ?_, fun hn ↦ (hn hb).elim⟩
    intro _ y
    simpa [hb] using eval_on_axes q B eigen he h hh y
  · obtain ⟨hk, _, hker, _, _⟩ := orthogonal_decomposition q
    obtain ⟨C, j, hc, hj, hbj⟩ := align_kernel_axis _ hk B eigen he hker hb
    refine ⟨C, eigen, hc, hm, axes_orthogonal C, fun hz ↦ (hb hz).elim, ?_⟩
    intro _
    let r := ‖kernelComponent q‖
    let a := -Quadrics.affineEval q (ofLp h) / (2 * r)
    have hr : r ≠ 0 := norm_ne_zero_iff.mpr hb
    have hz : q.A.toEuclideanLin (a • C j) = 0 := by
      rw [map_smul, hc, hj, zero_smul, smul_zero]
    have hh' : q.A.toEuclideanLin (h + a • C j) = -rangeComponent q := by
      rw [map_add, hh, hz, add_zero]
    have hconst : Quadrics.affineEval q (ofLp (h + a • C j)) = 0 := by
      rw [translated_eval q h (a • C j) hh, hz, inner_zero_right, zero_add]
      rw [hbj, real_inner_smul_left, real_inner_smul_right,
        inner_self_eq_one_of_norm_eq_one (C.orthonormal.1 j), mul_one]
      change 2 * (r * a) + Quadrics.affineEval q (ofLp h) = 0
      dsimp only [a]
      field_simp
      ring
    refine ⟨j, a, hj, hbj, fun y ↦ ?_⟩
    change Quadrics.affineEval q (axes C y + ofLp (h + a • C j)) = _
    rw [eval_on_axes q C eigen hc _ hh', hconst, add_zero]
    have hi : ⟪C j, C.repr.symm (toLp 2 y)⟫_ℝ = y j := by
      rw [← C.repr_apply_apply, C.repr.apply_symm_apply]
    have hinner : ⟪kernelComponent q, C.repr.symm (toLp 2 y)⟫_ℝ = r * y j :=
      calc
        _ = ⟪r • C j, C.repr.symm (toLp 2 y)⟫_ℝ :=
          congrArg (fun w : EuclideanSpace ℝ ι ↦ ⟪w, C.repr.symm (toLp 2 y)⟫_ℝ) hbj
        _ = _ := by rw [real_inner_smul_left, hi]
    rw [hinner, mul_assoc]

end JointGeometry.QuadricForm
