import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_D03_05_Margin
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointGeometry.GramMargin

open Matrix EuclideanGeometry
open scoped BigOperators

private theorem block_sub_norm_le {B : Type*} [Fintype B] {n : B → Type*}
    [∀ b, Fintype (n b)] (q r : Coordinates n) (b : B) :
    frobeniusNorm (block q b - block r b) ≤ ‖q - r‖ := by
  unfold frobeniusNorm
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [Fintype.sum_sigma]
  exact Finset.single_le_sum
    (f := fun c : B => ∑ ij : n c × n c, ((q - r) ⟨c, ij⟩) ^ 2)
    (fun c _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)

private theorem abs_quadratic_le {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) :
    |x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)| ≤ frobeniusNorm A * ‖x‖ ^ 2 := by
  have hform : x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) =
      ∑ ij : ι × ι, A ij.1 ij.2 * (x ij.1 * x ij.2) := by
    rw [Fintype.sum_prod_type]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    congr 1
    ext i
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hprod : (∑ ij : ι × ι, (x ij.1 * x ij.2) ^ 2) = (‖x‖ ^ 2) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    simp only [mul_pow]
  rw [hform, ← sq_le_sq₀ (abs_nonneg _) (by unfold frobeniusNorm; positivity), sq_abs]
  calc
    _ ≤ (∑ ij : ι × ι, A ij.1 ij.2 ^ 2) *
        (∑ ij : ι × ι, (x ij.1 * x ij.2) ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = _ := by
      rw [hprod, mul_pow]
      simp [frobeniusNorm, EuclideanSpace.real_norm_sq_eq]

private theorem quadratic_ge_of_eigenvalues_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {η : ℝ}
    (hη : ∀ i, η ≤ hA.eigenvalues i) (x : EuclideanSpace ℝ ι) :
    η * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
  let U := hA.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ _ U
  let D : Matrix ι ι ℝ := diagonal hA.eigenvalues
  have hdiag : A = e D := hA.spectral_theorem
  have hD : (D - η • 1).PosSemidef := by
    rw [show D - η • 1 = diagonal (fun i => hA.eigenvalues i - η) by
      rw [← diagonal_one, ← diagonal_smul, ← diagonal_sub]
      simp [D, Pi.smul_def]]
    exact posSemidef_diagonal_iff.mpr fun i => sub_nonneg.mpr (hη i)
  have hpsd : (A - η • 1).PosSemidef := by
    rw [show A - η • 1 = e (D - η • 1) by rw [map_sub, map_smul, map_one, ← hdiag]]
    change ((U : Matrix ι ι ℝ) * (D - η • 1) * star (U : Matrix ι ι ℝ)).PosSemidef
    exact (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr hD
  have h := hpsd.dotProduct_mulVec_nonneg x.ofLp
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [dotProduct, pow_two]
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hnorm] at h
  exact sub_nonneg.mp h

theorem projectionMargin : projectionMarginType := by
  intro B _ n _ _ L hsym qStar y hqStar η hη heig hy
  have : Nonempty L := ⟨⟨qStar, hqStar⟩⟩
  let q : Coordinates n := orthogonalProjection L y
  have hq : q ∈ L := orthogonalProjection_mem y
  have hdist : ‖q - qStar‖ ≤ ‖y - qStar‖ := by
    change ‖(orthogonalProjection L y : Coordinates n) - qStar‖ ≤ ‖y - qStar‖
    rw [orthogonalProjection_apply_mem L hqStar]
    simpa using L.direction.norm_orthogonalProjectionOnto_apply_le (y - qStar)
  refine ⟨hq, hdist, fun b => ?_⟩
  obtain ⟨hStar, hbound⟩ := heig b
  have hblock := block_sub_norm_le q qStar b
  have hpositive : 0 < η - ‖y - qStar‖ := sub_pos.mpr hy
  have hquadratic (x : EuclideanSpace ℝ (n b)) :
      (η - ‖y - qStar‖) * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ (block q b *ᵥ x.ofLp) := by
    have hbase := quadratic_ge_of_eigenvalues_ge hStar hbound x
    have herror := (abs_le.mp (abs_quadratic_le (block q b - block qStar b) x)).1
    rw [sub_mulVec, dotProduct_sub] at herror
    have hsize := mul_le_mul_of_nonneg_right (hblock.trans hdist) (sq_nonneg ‖x‖)
    linarith only [hbase, herror, hsize]
  refine ⟨posDef_iff_dotProduct_mulVec.mpr ⟨hsym q hq b, ?_⟩, hblock, ?_⟩
  · intro v hv
    let x : EuclideanSpace ℝ (n b) := WithLp.toLp 2 v
    have hx : x ≠ 0 := fun h => hv (congrArg WithLp.ofLp h)
    simpa only [star_trivial] using
      (mul_pos hpositive (pow_pos (norm_pos_iff.mpr hx) 2)).trans_le (hquadratic x)
  · intro x hx
    simpa [hx] using And.intro (abs_quadratic_le (block q b - block qStar b) x) (hquadratic x)

end JointGeometry.GramMargin
