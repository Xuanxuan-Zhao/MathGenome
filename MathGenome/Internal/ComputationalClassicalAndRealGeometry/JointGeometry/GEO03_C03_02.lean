import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_02_Form
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_C03_02
import Mathlib.Data.Multiset.Fintype

open Matrix WithLp
open scoped InnerProductSpace

namespace JointGeometry.QuadricReduction

open QuadricsSpec QuadricFormSpec

@[inherit_doc QuadricReductionSpec.kernelNorm]
noncomputable abbrev kernelNorm := @QuadricReductionSpec.kernelNorm

@[inherit_doc QuadricReductionSpec.criticalValues]
abbrev criticalValues := @QuadricReductionSpec.criticalValues

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι
local notation "V" => ι → ℝ

/-- Orthogonal axes and translation give the two diagonal normal forms. -/
theorem reduction : QuadricReductionSpec.reduction := by
  intro ι _ _ q
  obtain ⟨h, _, hh⟩ := (QuadricForm.orthogonal_decomposition q).2.2.2.2
  obtain ⟨B, eigen, he, hm, horth, hcenter, hlinear⟩ := QuadricForm.normal_forms q h hh
  refine ⟨B, eigen, he, hm, horth, ?_, ?_⟩
  · intro hz
    have hk : kernelComponent q = 0 := norm_eq_zero.mp hz
    have hc : IsCritical q (ofLp h) := (QuadricForm.critical_points q h hh h).1.mpr
      ⟨hk, by simp⟩
    refine ⟨ofLp h, hc, ?_, hcenter hk⟩
    ext v
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact Set.mem_singleton_iff.mpr ((QuadricForm.critical_points q h hh (toLp 2 x)).2 hx)
    · intro hv
      exact ⟨ofLp h, hc, (Set.mem_singleton_iff.mp hv).symm⟩
  · intro hn
    have hk : kernelComponent q ≠ 0 := norm_ne_zero_iff.mp hn
    obtain ⟨j, a, hj, _, hev⟩ := hlinear hk
    refine ⟨j, ofLp (h + a • B j), hj, ?_, hev⟩
    exact Set.eq_empty_iff_forall_notMem.mpr fun v ⟨x, hx, _⟩ ↦
      hk ((QuadricForm.critical_points q h hh (toLp 2 x)).1.mp hx).1

omit [DecidableEq ι] in
private theorem orthogonal_symm {R : V ≃ₗ[ℝ] V} (hR : IsOrthogonal R) : IsOrthogonal R.symm := by
  intro x y
  simpa only [LinearEquiv.apply_symm_apply] using (hR (R.symm x) (R.symm y)).symm

omit [DecidableEq ι] in
private theorem orthogonal_trans {R S : V ≃ₗ[ℝ] V} (hR : IsOrthogonal R)
    (hS : IsOrthogonal S) : IsOrthogonal (R.trans S) :=
  fun x y ↦ (hS (R x) (R y)).trans (hR x y)

private theorem transpose_mulVec_eq_symm (R : V ≃ₗ[ℝ] V) (hR : IsOrthogonal R) (x : V) :
    (LinearMap.toMatrix' R.toLinearMap)ᵀ *ᵥ x = R.symm x := by
  apply sub_eq_zero.mp
  apply dotProduct_eq_zero_iff.mp
  intro y
  rw [sub_dotProduct, dotProduct_comm _ y, dotProduct_transpose_mulVec,
    LinearMap.toMatrix'_mulVec]
  have h := hR (R.symm x) y
  rw [LinearEquiv.apply_symm_apply] at h
  exact sub_eq_zero.mpr h

private def pullback (q : AffineQuadric ι) (R : V ≃ₗ[ℝ] V) (t : V) (μ : ℝ) :
    AffineQuadric ι :=
  let M := LinearMap.toMatrix' R.toLinearMap
  ⟨μ • (Mᵀ * q.A * M), by
      rw [IsSymm, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
        q.symmetric.eq, Matrix.mul_assoc],
    μ • (Mᵀ *ᵥ (q.A *ᵥ t + q.b)), μ * affineEval q t⟩

private theorem pullback_eval (q : AffineQuadric ι) (R : V ≃ₗ[ℝ] V)
    (t : V) (μ : ℝ) (y : V) :
    affineEval (pullback q R t μ) y = μ * affineEval q (R y + t) := by
  have hs : t ⬝ᵥ (q.A *ᵥ R y) = R y ⬝ᵥ (q.A *ᵥ t) := by
    simpa only [q.symmetric.eq] using dotProduct_transpose_mulVec q.A t (R y)
  simp only [affineEval, pullback, smul_mulVec, ← mulVec_mulVec, dotProduct_smul,
    smul_dotProduct, dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_coe, mulVec_add, add_dotProduct, dotProduct_add, hs, smul_eq_mul]
  rw [dotProduct_comm (q.A *ᵥ R y) (R y)]
  rw [dotProduct_comm (_ᵀ *ᵥ (q.A *ᵥ t)) y, dotProduct_comm (_ᵀ *ᵥ q.b) y]
  simp only [dotProduct_transpose_mulVec, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]
  rw [dotProduct_comm (q.A *ᵥ t) (R y)]
  ring

private theorem pullback_matrix (q : AffineQuadric ι) (R : V ≃ₗ[ℝ] V)
    (hR : IsOrthogonal R) (t : V) (μ : ℝ) (y : V) :
    (pullback q R t μ).A *ᵥ y = μ • R.symm (q.A *ᵥ R y) := by
  simp only [pullback, smul_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec,
    LinearEquiv.coe_coe, transpose_mulVec_eq_symm R hR]

private theorem pullback_critical (q : AffineQuadric ι) (R : V ≃ₗ[ℝ] V)
    (hR : IsOrthogonal R) (t : V) {μ : ℝ} (hμ : μ ≠ 0) (y : V) :
    IsCritical (pullback q R t μ) y ↔ IsCritical q (R y + t) := by
  unfold IsCritical
  rw [pullback_matrix q R hR]
  change μ • R.symm (q.A *ᵥ R y) +
    μ • ((LinearMap.toMatrix' R.toLinearMap)ᵀ *ᵥ (q.A *ᵥ t + q.b)) = 0 ↔ _
  rw [transpose_mulVec_eq_symm R hR, ← smul_add, ← map_add, smul_eq_zero_iff_right hμ,
    map_eq_zero_iff R.symm R.symm.injective, mulVec_add, add_assoc]

private theorem pullback_criticalValues (q : AffineQuadric ι) (R : V ≃ₗ[ℝ] V)
    (hR : IsOrthogonal R) (t : V) {μ : ℝ} (hμ : μ ≠ 0) :
    criticalValues (pullback q R t μ) = (fun a => μ * a) '' criticalValues q := by
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨affineEval q (R y + t), ⟨R y + t, (pullback_critical q R hR t hμ y).mp hy, rfl⟩,
      (pullback_eval q R t μ y).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    let y := R.symm (x - t)
    have hy : R y + t = x := by simp [y]
    refine ⟨y, (pullback_critical q R hR t hμ y).mpr (hy ▸ hx), ?_⟩
    rw [pullback_eval, hy]

private theorem pullback_eigenvalues (q : AffineQuadric ι) (R : V ≃ₗ[ℝ] V)
    (hR : IsOrthogonal R) (t : V) (μ : ℝ) :
    eigenvalueMultiset (pullback q R t μ) = (eigenvalueMultiset q).map (fun a => μ * a) := by
  let M := LinearMap.toMatrix' R.toLinearMap
  have hM : M * Mᵀ = 1 := by
    apply Matrix.ext_iff_mulVec.mpr
    intro x
    rw [← mulVec_mulVec, transpose_mulVec_eq_symm R hR]
    simp [M, LinearMap.toMatrix'_mulVec]
  have hc : (pullback q R t μ).A.charpoly = (μ • q.A).charpoly := by
    change (μ • (Mᵀ * q.A * M)).charpoly = _
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, Matrix.mul_assoc, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc, hM, mul_one]
  let hA : q.A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr q.symmetric
  have hs : (μ • q.A).charpoly = (diagonal (fun i => μ * hA.eigenvalues i)).charpoly := by
    conv_lhs => rw [hA.spectral_theorem, ← map_smul, Unitary.conjStarAlgAut_apply,
      Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [← diagonal_smul, Pi.smul_def, smul_eq_mul]
  rw [eigenvalueMultiset, hc, hs, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · have he : eigenvalueMultiset q = Finset.univ.val.map hA.eigenvalues :=
      Quadrics.eigenvalueMultiset_eq_eigenvalues q hA
    rw [he]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map,
      Function.comp_def]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _

private theorem pullback_kernelNorm (q : AffineQuadric ι) (R : V ≃ₗ[ℝ] V)
    (hR : IsOrthogonal R) (t : V) (μ : ℝ) :
    kernelNorm (pullback q R t μ) = |μ| * kernelNorm q := by
  let r := pullback q R t μ
  let S : E ≃ₗ[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ V).trans (R.symm.trans (WithLp.linearEquiv 2 ℝ V).symm)
  obtain ⟨_, hu, hk, hsum, _⟩ := QuadricForm.orthogonal_decomposition q
  have ha (x : E) : r.A.toEuclideanLin x = μ • S (q.A.toEuclideanLin (S.symm x)) :=
    WithLp.ofLp_injective 2 (pullback_matrix q R hR t μ (ofLp x))
  have hb : toLp 2 r.b = μ • S (q.A.toEuclideanLin (toLp 2 t) + toLp 2 q.b) := by
    apply WithLp.ofLp_injective 2
    change μ • ((LinearMap.toMatrix' R.toLinearMap)ᵀ *ᵥ (q.A *ᵥ t + q.b)) = _
    rw [transpose_mulVec_eq_symm R hR]
    rfl
  have hker : μ • S (kernelComponent q) ∈ r.A.toEuclideanLin.ker := by
    rw [LinearMap.mem_ker, map_smul, ha, S.symm_apply_apply, LinearMap.mem_ker.mp hk,
      map_zero, smul_zero, smul_zero]
  obtain ⟨u, h_u⟩ := LinearMap.mem_range.mp hu
  have hrange : toLp 2 r.b - μ • S (kernelComponent q) ∈ r.A.toEuclideanLin.range := by
    refine LinearMap.mem_range.mpr ⟨S (toLp 2 t + u), ?_⟩
    rw [ha, S.symm_apply_apply, hb, ← smul_sub, ← map_sub, map_add, h_u, ← hsum,
      ← add_assoc, add_sub_cancel_right]
  have hproj : kernelComponent r = μ • S (kernelComponent q) := by
    apply Submodule.eq_starProjection_of_mem_orthogonal hker
    rw [(QuadricForm.orthogonal_decomposition r).1]
    exact Submodule.le_orthogonal_orthogonal _ hrange
  have hnorm (x : E) : ‖S x‖ = ‖x‖ := by
    have hdot (z : E) : ⟪z, z⟫_ℝ = ofLp z ⬝ᵥ ofLp z := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [norm_eq_sqrt_real_inner (S x), norm_eq_sqrt_real_inner x, hdot, hdot]
    congr 1
    exact orthogonal_symm hR (ofLp x) (ofLp x)
  change ‖kernelComponent r‖ = |μ| * ‖kernelComponent q‖
  rw [hproj, norm_smul, hnorm, Real.norm_eq_abs]

/-- Coefficients and invariant data under a scaled Euclidean substitution. -/
theorem change_of_variables : QuadricReductionSpec.changeOfVariables := by
  intro ι _ _ q r R t μ hR hμ heval
  have hr : r = pullback q R t μ := Quadrics.affineEval_injective
    (funext fun y ↦ (heval y).trans (pullback_eval q R t μ y).symm)
  subst r
  exact ⟨rfl, rfl, rfl, pullback_eigenvalues q R hR t μ,
    pullback_kernelNorm q R hR t μ, pullback_criticalValues q R hR t hμ⟩

omit [DecidableEq ι] in
private theorem match_eigenvalues (f g : ι → ℝ)
    (h : Finset.univ.val.map f = Finset.univ.val.map g) :
    ∃ e : Equiv.Perm ι, ∀ i, g (e i) = f i := by
  classical
  have hcard (a : ℝ) : Fintype.card {i // f i = a} = Fintype.card {i // g i = a} := by
    have hc := congrArg (Multiset.count a) h
    simpa only [Multiset.count_map, Fintype.card_subtype, Finset.card, Finset.filter_val,
      eq_comm (a := a)] using hc
  let fibers (a : ℝ) := Fintype.equivOfCardEq (hcard a)
  exact ⟨Equiv.ofFiberEquiv fibers, Equiv.ofFiberEquiv_map fibers⟩

omit [Fintype ι] [DecidableEq ι] in
private theorem match_distinguished_axis {f g : ι → ℝ} {j k : ι} (hjk : f j = g k)
    (e : Equiv.Perm ι) (he : ∀ i, g (e i) = f i) :
    ∃ e' : Equiv.Perm ι, (∀ i, g (e' i) = f i) ∧ e' j = k := by
  classical
  refine ⟨e.trans (Equiv.swap (e j) k), ?_, by simp⟩
  intro i
  have hs : g (e j) = g k := (he j).trans hjk
  rw [Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs with h₁ h₂
  · rw [← hs, ← h₁, he]
  · rw [hs, ← h₂, he]
  · exact he i

omit [DecidableEq ι] in
private theorem equivalent_of_reindexed_forms (q r : AffineQuadric ι)
    (Rq Rr : V ≃ₗ[ℝ] V) (hq : IsOrthogonal Rq) (hr : IsOrthogonal Rr)
    (tq tr : V) (e : Equiv.Perm ι)
    (h : ∀ y, affineEval r (Rr y + tr) = affineEval q (Rq (fun i => y (e i)) + tq)) :
    EuclideanEquivalent q r := by
  let P : V ≃ₗ[ℝ] V := LinearEquiv.piCongrLeft' ℝ (fun _ : ι => ℝ) e.symm
  have hP : IsOrthogonal P := by
    intro x y
    change (∑ i, x (e i) * y (e i)) = ∑ i, x i * y i
    exact Equiv.sum_comp e (fun i => x i * y i)
  let R := Rr.symm.trans (P.trans Rq)
  refine ⟨R, tq - R tr, orthogonal_trans (orthogonal_symm hr) (orthogonal_trans hP hq), ?_⟩
  intro x
  let y := Rr.symm (x - tr)
  have hx : Rr y + tr = x := by simp [y]
  have hRq : Rq (fun i => y (e i)) = R x - R tr := by
    change R (x - tr) = _
    exact map_sub R x tr
  rw [← hx, h, hRq, hx]
  congr 1
  abel

omit [DecidableEq ι] in
private theorem diagonalEval_reindex {f g : ι → ℝ} {e : Equiv.Perm ι}
    (he : ∀ i, g (e i) = f i) (y : V) :
    diagonalEval f (fun i => y (e i)) = diagonalEval g y := by
  simp only [diagonalEval, ← he]
  exact Equiv.sum_comp e (fun i => g i * y i ^ 2)

/-- The eigenvalue multiset, kernel norm and critical values classify Euclidean equivalence. -/
theorem classification : QuadricReductionSpec.classification := by
  intro ι _ _ q r
  constructor
  · rintro ⟨R, t, hR, hev⟩
    obtain ⟨_, _, _, hm, hn, hc⟩ := change_of_variables q r R t 1 hR one_ne_zero
      (by simpa only [one_mul] using hev)
    exact ⟨by simpa using hm, by simpa using hn, by simpa using hc⟩
  · rintro ⟨hm, hn, hc⟩
    obtain ⟨Bq, f, _, hf, hBq, hq₀, hq₁⟩ := reduction q
    obtain ⟨Br, g, _, hg, hBr, hr₀, hr₁⟩ := reduction r
    obtain ⟨e, he⟩ := match_eigenvalues f g (hf.symm.trans (hm.symm.trans hg))
    by_cases hz : kernelNorm q = 0
    · obtain ⟨tq, _, hqv, hq⟩ := hq₀ hz
      obtain ⟨tr, _, hrv, hr⟩ := hr₀ (hn.trans hz)
      have hv : affineEval r tr = affineEval q tq := by
        rw [hqv, hrv, Set.singleton_eq_singleton_iff] at hc
        exact hc
      apply equivalent_of_reindexed_forms q r _ _ hBq hBr tq tr e
      intro y
      rw [hr, hq, diagonalEval_reindex he, hv]
    · have hzr : kernelNorm r ≠ 0 := fun h ↦ hz (hn.symm.trans h)
      obtain ⟨j, tq, hj, _, hq⟩ := hq₁ hz
      obtain ⟨k, tr, hk, _, hr⟩ := hr₁ hzr
      obtain ⟨e', he', hjk⟩ := match_distinguished_axis (hj.trans hk.symm) e he
      apply equivalent_of_reindexed_forms q r _ _ hBq hBr tq tr e'
      intro y
      rw [hr, hq, diagonalEval_reindex he', hjk, hn]

/-- Euclidean equivalence up to a nonzero scalar is characterized by the scaled invariant data. -/
theorem scaled_classification : QuadricReductionSpec.scaledClassification := by
  intro ι _ _ q r
  constructor
  · rintro ⟨R, t, μ, hR, hμ, he⟩
    obtain ⟨_, _, _, hm, hn, hc⟩ := change_of_variables q r R t μ hR hμ he
    exact ⟨μ, hμ, hm, hn, hc⟩
  · rintro ⟨μ, hμ, hm, hn, hc⟩
    let I := LinearEquiv.refl ℝ (ι → ℝ)
    let s := pullback q I 0 μ
    have hs (y : ι → ℝ) : affineEval s y = μ * affineEval q y := by
      simpa [I] using pullback_eval q I 0 μ y
    have hI : IsOrthogonal I := fun _ _ ↦ rfl
    obtain ⟨_, _, _, hsm, hsn, hsc⟩ := change_of_variables q s I 0 μ hI hμ
      (by simpa [I] using hs)
    obtain ⟨R, t, hR, hev⟩ := (classification s r).mpr
      ⟨hm.trans hsm.symm, hn.trans hsn.symm, hc.trans hsc.symm⟩
    exact ⟨R, t, μ, hR, hμ, fun y ↦ (hev y).trans (hs (R y + t))⟩

end JointGeometry.QuadricReduction
