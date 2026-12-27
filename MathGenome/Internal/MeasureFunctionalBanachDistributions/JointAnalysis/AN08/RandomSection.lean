import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_GAUSS_CONCENTRATION
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.CovarianceLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.RandomSection

open MeasureTheory ProbabilityTheory Matrix
open scoped NNReal
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
local notation "Entries" n:arg k:arg => EuclideanSpace ℝ (Fin n × Fin k)
variable {n k : ℕ}

private noncomputable def rows (n : ℕ) (v : E k) : Matrix (Fin n) (Fin n × Fin k) ℝ :=
  Matrix.of fun i p => if p.1 = i then v p.2 else 0

private lemma rows_cov (v : E k) (hv : ‖v‖ = 1) :
    rows n v * (rows n v)ᵀ = 1 := by
  have hs : ∑ j, v j * v j = 1 := by
    have h : ‖v‖ ^ 2 = 1 := by rw [hv, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at h
    simpa only [sq] using h
  ext i l
  by_cases h : i = l
  · subst l
    simp [Matrix.mul_apply, rows, Fintype.sum_prod_type, ite_mul, hs]
  · simp [Matrix.mul_apply, rows, Fintype.sum_prod_type, ite_mul, h, Ne.symm h]

private lemma rows_apply (z : Entries n k) (v : E k) :
    (rows n v).toEuclideanLin z =
      (Matrix.of fun (i : Fin n) (j : Fin k) => z (i,j)).toEuclideanLin v := by
  ext i
  change ((rows n v) *ᵥ z.ofLp) i = ((Matrix.of fun i j => z (i,j)) *ᵥ v.ofLp) i
  simp [Matrix.mulVec, dotProduct, rows, Fintype.sum_prod_type, mul_comm]

private lemma lip_of_bound (f : E n → ℝ) {b : ℝ}
    (ha : ∀ x y, f (x + y) ≤ f x + f y) (hf : ∀ x, f x ≤ b * ‖x‖)
    (hb : 0 < b) : LipschitzWith ⟨b, hb.le⟩ f := by
  have h (x y : E n) : f x - f y ≤ b * ‖x - y‖ := by
    apply le_trans _ (hf (x - y))
    exact sub_le_iff_le_add.mpr (by simpa using ha (x - y) y)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_sub_le_iff.mpr ⟨h x y, by rw [norm_sub_rev]; exact h y x⟩

theorem randomSection {n k : ℕ} (f : E n → ℝ) {b δ : ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (ha : ∀ x y, f (x + y) ≤ f x + f y)
    (hf : ∀ x, f x ≤ b * ‖x‖) (hb : 0 < b) (hδ : 0 < δ)
    (S : Finset (E k)) (hu : ∀ v ∈ S, ‖v‖ = 1) :
    let M := ∫ x, f x ∂stdGaussian (E n)
    2 * (S.card : ℝ) * Real.exp (-(δ ^ 2 * M ^ 2) / (2 * b ^ 2)) < 1 →
    (S.Nonempty → 0 < M) ∧
    ∃ A : Matrix (Fin n) (Fin k) ℝ, ∀ v ∈ S,
      (1 - δ) * M ≤ f (A.toEuclideanLin v) ∧ f (A.toEuclideanLin v) ≤ (1 + δ) * M := by
  intro M hsmall
  rcases S.eq_empty_or_nonempty with he | he
  · subst S
    exact ⟨by simp, 0, by simp⟩
  have hM : 0 < M := by
    have h0 : 0 ≤ M := integral_nonneg hf0
    by_contra! h
    rw [le_antisymm h h0] at hsmall
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one] at hsmall
    have hc : (1 : ℝ) ≤ S.card := by exact_mod_cast he.card_pos
    linarith
  refine ⟨fun _ => hM, ?_⟩
  have hl := lip_of_bound f ha hf hb
  let T := {x : E n | δ * M ≤ |f x - M|}
  have ht : MeasurableSet T :=
    measurableSet_le measurable_const ((hl.continuous.sub continuous_const).abs.measurable)
  let p := Real.exp (-(δ ^ 2 * M ^ 2) / (2 * b ^ 2))
  have hp : (stdGaussian (E n)).real T ≤ 2 * p := by
    have hc := gaussianConcentration hl (by exact hb) (δ * M) (mul_pos hδ hM)
    rw [mul_pow] at hc
    exact hc
  let μ := stdGaussian (Entries n k)
  let bad := fun v : E k => (rows n v).toEuclideanLin ⁻¹' T
  have hbad (v : E k) (hv : v ∈ S) : μ.real (bad v) ≤ 2 * p := by
    unfold bad μ
    rw [← map_measureReal_apply
      (rows n v).toEuclideanLin.continuous_of_finiteDimensional.measurable ht,
      map_stdGaussian_of_mul_transpose_eq_one _ (rows_cov v (hu v hv))]
    exact hp
  have hlt : μ.real (⋃ v ∈ S, bad v) < 1 := by
    refine lt_of_le_of_lt ((measureReal_biUnion_finset_le S bad).trans
      (Finset.sum_le_sum hbad)) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    convert hsmall using 1
    unfold p
    ring
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ⋃ v ∈ S, bad v := by
    by_contra! h
    rw [Set.eq_univ_of_forall h, probReal_univ] at hlt
    exact lt_irrefl _ hlt
  refine ⟨Matrix.of fun i j => z (i,j), fun v hv => ?_⟩
  have hn : z ∉ bad v := fun h => hz (Set.mem_biUnion hv h)
  change ¬ δ * M ≤ |f ((rows n v).toEuclideanLin z) - M| at hn
  rw [rows_apply] at hn
  obtain ⟨h₁, h₂⟩ := abs_lt.mp (lt_of_not_ge hn)
  constructor <;> linarith

end JointAnalysis.AN08
