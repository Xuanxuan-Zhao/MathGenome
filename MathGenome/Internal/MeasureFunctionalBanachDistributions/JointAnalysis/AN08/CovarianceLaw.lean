import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.CovarianceLaw

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace

namespace JointAnalysis.AN08
local notation "E" ι:arg => EuclideanSpace ℝ ι
variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]

private lemma inner_matrix_transpose (A : Matrix ι κ ℝ) (x : E κ) (t : E ι) :
    ⟪A.toEuclideanLin x, t⟫ = ⟪x, Aᵀ.toEuclideanLin t⟫ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change t.ofLp ⬝ᵥ A *ᵥ x.ofLp = (Aᵀ *ᵥ t.ofLp) ⬝ᵥ x.ofLp
  rw [dotProduct_comm (Aᵀ *ᵥ t.ofLp), dotProduct_transpose_mulVec]

private lemma transpose_norm_sq (A : Matrix ι κ ℝ) (t : E ι) :
    ‖Aᵀ.toEuclideanLin t‖ ^ 2 = t.ofLp ⬝ᵥ (A * Aᵀ) *ᵥ t.ofLp := by
  rw [← real_inner_self_eq_norm_sq, ← inner_matrix_transpose A,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← mulVec_mulVec]
  rfl

private lemma charFun_matrix (A : Matrix ι κ ℝ) (t : E ι) :
    charFun ((stdGaussian (E κ)).map A.toEuclideanLin) t =
      charFun (stdGaussian (E κ)) (Aᵀ.toEuclideanLin t) := by
  rw [charFun_apply, charFun_apply, integral_map
    A.toEuclideanLin.continuous_of_finiteDimensional.aemeasurable
    (Measurable.aestronglyMeasurable (by fun_prop))]
  simp_rw [inner_matrix_transpose]

theorem map_stdGaussian_eq_of_mul_transpose_eq (A : Matrix ι κ ℝ) (B : Matrix ι σ ℝ)
    (h : A * Aᵀ = B * Bᵀ) :
    (stdGaussian (E κ)).map A.toEuclideanLin =
      (stdGaussian (E σ)).map B.toEuclideanLin := by
  apply Measure.ext_of_charFun
  funext t
  have hn : ‖Aᵀ.toEuclideanLin t‖ = ‖Bᵀ.toEuclideanLin t‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [transpose_norm_sq, transpose_norm_sq, h]
  rw [charFun_matrix, charFun_matrix, charFun_stdGaussian, charFun_stdGaussian, hn]

theorem map_stdGaussian_of_mul_transpose_eq_one (A : Matrix ι κ ℝ) (h : A * Aᵀ = 1) :
    (stdGaussian (E κ)).map A.toEuclideanLin = stdGaussian (E ι) := by
  rw [map_stdGaussian_eq_of_mul_transpose_eq A (1 : Matrix ι ι ℝ) (by simp [h])]
  have hid : ⇑(Matrix.toEuclideanLin (1 : Matrix ι ι ℝ)) = id := by
    funext t
    change WithLp.toLp 2 ((1 : Matrix ι ι ℝ) *ᵥ t.ofLp) = t
    rw [one_mulVec]
  rw [hid, Measure.map_id]

end JointAnalysis.AN08
