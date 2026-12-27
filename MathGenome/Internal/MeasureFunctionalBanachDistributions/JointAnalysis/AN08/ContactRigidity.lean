import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Bodies
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

open scoped RealInnerProductSpace
open Matrix WithLp
namespace JointAnalysis.AN08.John
variable {n m : ℕ} [NeZero n] {K : Set (Space n)}
  {u : Fin m → Space n} {c : Fin m → ℝ}

theorem contact_norm_sq (h : IsContactDecomposition K u c) (x : Space n) :
    ‖x‖ ^ 2 = ∑ i, c i * ⟪u i, x⟫ ^ 2 := by
  have e := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ =>
    ofLp x ⬝ᵥ (M *ᵥ ofLp x)) h.2.2.2.1
  dsimp only at e
  rw [sum_mulVec, one_mulVec, dotProduct_sum] at e
  rw [← real_inner_self_eq_norm_sq]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [← e]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mulVec, vecMulVec_mulVec, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (fun j => u i j), sq]
  rfl

private theorem support_sq (a v : Space n)
    (A : Space n ≃ₗ[ℝ] Space n) (he : ellipsoid a A ⊆ K)
    (hs : ∀ y ∈ K, |⟪v, y⟫| ≤ 1) :
    ⟪v, a⟫ ^ 2 + ‖A.toLinearMap.adjoint v‖ ^ 2 ≤ 1 := by
  let w := A.toLinearMap.adjoint v
  let x := ‖w‖⁻¹ • w
  have hx : ‖x‖ ≤ 1 := by
    by_cases hw : w = 0
    · simp [x, hw]
    · exact (norm_smul_inv_norm (𝕜 := ℝ) hw).le
  have hwx : ⟪v, A x⟫ = ‖w‖ := by
    change ⟪v, A.toLinearMap x⟫ = ‖w‖
    rw [← LinearMap.adjoint_inner_left A.toLinearMap x v]
    change ⟪w, ‖w‖⁻¹ • w⟫ = ‖w‖
    rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
    by_cases hw : ‖w‖ = 0
    · simp [hw]
    exact inv_mul_cancel_left₀ hw _
  have hp := hs _ (he ⟨x, by simpa [ball, Specs.JointAnalysis.AN08.John.ball] using hx, rfl⟩)
  have hm := hs _ (he ⟨-x, by simpa [ball, Specs.JointAnalysis.AN08.John.ball] using hx, rfl⟩)
  rw [inner_add_right, hwx, abs_le] at hp
  dsimp only at hm
  rw [map_neg, inner_add_right, inner_neg_right, hwx, abs_le] at hm
  change ⟪v, a⟫ ^ 2 + ‖w‖ ^ 2 ≤ 1
  nlinarith [mul_nonneg (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hp.1),
    mul_nonneg (sub_nonneg.mpr hm.2) (sub_nonneg.mpr hm.1)]

private theorem trace_bound (h : IsContactDecomposition K u c)
    (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) (he : ellipsoid a A ⊆ K)
    (b : OrthonormalBasis (Fin n) ℝ (Space n)) :
    ‖a‖ ^ 2 + ∑ j, ‖A (b j)‖ ^ 2 ≤ (n : ℝ) := by
  simp_rw [contact_norm_sq h]
  rw [Finset.sum_comm (f := fun j i => c i * ⟪u i, A (b j)⟫ ^ 2),
    ← Finset.sum_add_distrib, ← h.2.2.1]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.mul_sum, ← mul_add]
  apply mul_le_of_le_one_right (h.2.1 i).le
  have p := support_sq a (u i) A he (h.2.2.2.2 i)
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (A.toLinearMap.adjoint (u i))] at p
  simpa only [real_inner_comm (A.toLinearMap.adjoint _) (b _),
    LinearMap.adjoint_inner_left, LinearEquiv.coe_coe, sq] using p

omit [NeZero n] in
private theorem rigidity_of_prod_ge (d : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (a : Space n) (hs : ‖a‖ ^ 2 + ∑ i, d i ≤ (n : ℝ)) (hp : 1 ≤ ∏ i, d i) :
    a = 0 ∧ ∀ i, d i = 1 := by
  have hlog := Real.log_nonneg hp
  rw [Real.log_prod (fun i _ => (hd i).ne')] at hlog
  have hl : ∀ i ∈ Finset.univ, Real.log (d i) ≤ d i - 1 :=
    fun i _ => Real.log_le_sub_one_of_pos (hd i)
  have hu : ∑ i, (d i - 1) ≤ -‖a‖ ^ 2 := by
    rw [Finset.sum_sub_distrib]
    simp
    linarith
  have he := Finset.sum_le_sum hl
  constructor
  · apply norm_eq_zero.mp
    nlinarith
  · intro i
    have hi := (Finset.sum_eq_sum_iff_of_le hl).mp
      (he.antisymm (by linarith [sq_nonneg ‖a‖])) i (Finset.mem_univ i)
    by_contra hn
    exact (Real.log_lt_sub_one_of_pos (hd i) hn).ne hi

theorem contactRigidity (_hb : ball n ⊆ K) (hc : HasContactDecomposition K)
    (a : Space n) (A : Space n ≃ₗ[ℝ] Space n) (he : ellipsoid a A ⊆ K) :
    |LinearMap.det A.toLinearMap| ≤ 1 ∧
      (|LinearMap.det A.toLinearMap| = 1 → a = 0 ∧ ∀ x, ‖A x‖ = ‖x‖) := by
  obtain ⟨m, u, c, h⟩ := hc
  let L := A.toLinearMap
  let T := L.adjoint ∘ₗ L
  have ht : T.IsSymmetric := L.isSymmetric_adjoint_comp_self
  have hn : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  let b := ht.eigenvectorBasis hn
  let d := ht.eigenvalues hn
  have hd (i : Fin n) : ‖A (b i)‖ ^ 2 = d i := by
    change ‖L (b i)‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
    change ⟪T (b i), b i⟫ = _
    have e : T (b i) = d i • b i := ht.apply_eigenvectorBasis hn i
    rw [e, real_inner_smul_left, real_inner_self_eq_norm_sq, b.norm_eq_one]
    simp
  have pos (i : Fin n) : 0 < d i := by
    rw [← hd]
    have hb : b i ≠ 0 := norm_ne_zero_iff.mp (by rw [b.norm_eq_one]; exact one_ne_zero)
    exact pow_pos (norm_pos_iff.mpr (A.map_ne_zero_iff.mpr hb)) _
  have hs := trace_bound h a A he b
  simp_rw [hd] at hs
  have detAdj : LinearMap.det L.adjoint = LinearMap.det L := by
    rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint,
      Matrix.det_conjTranspose, star_trivial, LinearMap.det_toMatrix]
  have hp : |LinearMap.det L| ^ 2 = ∏ i, d i := by
    calc
      _ = LinearMap.det T := by
        rw [sq_abs, sq, LinearMap.det_comp, detAdj]
      _ = _ := ht.det_eq_prod_eigenvalues hn
  change |LinearMap.det L| ≤ 1 ∧ (|LinearMap.det L| = 1 → _)
  constructor
  · by_contra! hp'
    have hgt : 1 < ∏ i, d i := by rw [← hp]; nlinarith
    have hall := (rigidity_of_prod_ge d pos a hs hgt.le).2
    simp [hall] at hgt
  · intro heq
    rw [heq, one_pow] at hp
    obtain ⟨ha, hall⟩ := rigidity_of_prod_ge d pos a hs hp.le
    refine ⟨ha, fun x => ?_⟩
    have tx : T x = x := by
      apply b.repr.injective
      ext i
      have e : b.repr (T x) i = d i * b.repr x i :=
        ht.eigenvectorBasis_apply_self_apply hn x i
      simpa only [hall, one_mul] using e
    have e : ‖L x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
      change ⟪T x, x⟫ = _
      rw [tx, real_inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp e

end JointAnalysis.AN08.John
