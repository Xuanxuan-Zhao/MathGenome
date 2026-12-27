import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.GaussianType
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.CovarianceLaw
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.QuadraticSandwich
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.FiniteHilbert

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
namespace JointAnalysis.AN08
open Rademacher QuadraticSandwichSpec
universe u
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {n m : ℕ}
local notation "V" k:arg => (Fin k → ℝ)
local notation "Eu" k:arg => EuclideanSpace ℝ (Fin k)

private lemma listSum {α β : Type} [AddCommMonoid β] (l : List α) (f : α → β) :
    (l.map f).sum = ∑ i, f (l.get i) := by
  simpa only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] using
    congrArg (fun s : List α => (s.map f).sum) (List.ofFn_get l).symm

private def columns (v : Fin m → V n) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => v j i

private lemma covariance (v : Fin m → V n) :
    columns v * (columns v)ᵀ = ∑ j, vecMulVec (v j) (v j) := by
  ext i k
  rw [Matrix.sum_apply, Matrix.mul_apply]
  rfl

private lemma gaussianIntegral (f : (V n) →ₗ[ℝ] X) (v : Fin m → V n) :
    (∫ z : Eu n, ‖f z.ofLp‖ ^ 2 ∂(stdGaussian (Eu m)).map (columns v).toEuclideanLin) =
    ∫ g : Eu m, ‖∑ i, g i • f (v i)‖ ^ 2 ∂stdGaussian _ := by
  have hf := f.continuous_of_finiteDimensional
  have hmeas : Continuous (fun z : Eu n => ‖f z.ofLp‖ ^ 2) :=
    (hf.comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))).norm.pow 2
  rw [integral_map (columns v).toEuclideanLin.continuous_of_finiteDimensional.aemeasurable
    hmeas.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with g
  have he : ((columns v).toEuclideanLin g).ofLp = ∑ i, g i • v i := by
    funext j
    change (columns v *ᵥ g.ofLp) j = _
    simp [mulVec, dotProduct, columns, Finset.sum_apply, mul_comm]
  rw [he, map_sum]
  simp only [map_smul]

variable [CompleteSpace X] [Nontrivial X] {T C : ℝ}

private lemma compareLists (ht : hasType X 2 T) (hc : hasCotype X 2 C)
    (f : (V n) →ₗ[ℝ] X) (x y : List (V n))
    (h : (y.map fun v => vecMulVec v v).sum = (x.map fun v => vecMulVec v v).sum) :
    (y.map fun v => ‖f v‖ ^ 2).sum ≤ (Real.sqrt (Real.pi / 2) * T * C)^2 *
      (x.map fun v => ‖f v‖ ^ 2).sum := by
  simp only [listSum] at h ⊢
  have law := map_stdGaussian_eq_of_mul_transpose_eq (columns y.get) (columns x.get)
    (by rw [covariance, covariance]; exact h)
  obtain ⟨_, hC, bounds⟩ := gaussianTypeBounds ht hc
  have lo := (bounds (fun i => f (y.get i))).1
  have hi := (bounds (fun i => f (x.get i))).2
  rw [← gaussianIntegral f y.get, law, gaussianIntegral f x.get] at lo
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hp := Real.pi_pos
  apply le_of_mul_le_mul_left _ (show 0 < (Real.sqrt (2 / Real.pi) / C)^2 by positivity)
  refine (lo.trans hi).trans_eq ?_
  rw [← mul_assoc, div_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity)]
  field_simp

private def pairMatrix (x y : V n) : symmetric n :=
  ⟨(2⁻¹ : ℝ) • (vecMulVec x y + vecMulVec y x), by
    show Matrix.IsSymm _
    ext i j
    simp [vecMulVec_apply]
    ring⟩

private def form (L : symmetric n →ₗ[ℝ] ℝ) : (V n) →ₗ[ℝ] (V n) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => L (pairMatrix x y))
    (by
      intros
      rw [← map_add]
      apply congrArg L
      ext i j
      simp [pairMatrix, vecMulVec_apply]
      ring)
    (by
      intros
      rw [← map_smul]
      apply congrArg L
      ext i j
      simp [pairMatrix, vecMulVec_apply]
      ring)
    (by
      intros
      rw [← map_add]
      apply congrArg L
      ext i j
      simp [pairMatrix, vecMulVec_apply]
      ring)
    (by
      intros
      rw [← map_smul]
      apply congrArg L
      ext i j
      simp [pairMatrix, vecMulVec_apply]
      ring)

theorem finiteHilbert : Specs.finiteHilbert.{u} := by
  intro X _ _ _ _ T C ht hc E _
  let n := Module.finrank ℝ E
  let e : E ≃ₗ[ℝ] (V n) := (Module.finBasis ℝ E).equivFun
  let f : (V n) →ₗ[ℝ] X := E.subtype.comp e.symm.toLinearMap
  let p := (normSeminorm ℝ X).comp f
  let D := Real.sqrt (Real.pi / 2) * T * C
  obtain ⟨hT, hC⟩ := type_constants_ge_one ht hc
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])) hT) hC
  obtain ⟨L, hL⟩ := QuadraticSandwich.sandwich n p D hD (compareLists ht hc f)
  let B := (form L).compl₁₂ e.toLinearMap e.toLinearMap
  have diag (x : E) : ‖x‖ ^ 2 ≤ B x x ∧ B x x ≤ D ^ 2 * ‖x‖ ^ 2 := by
    have hp : p (e x) = ‖x‖ := by
      change ‖(e.symm (e x) : X)‖ = _
      rw [e.symm_apply_apply]
      rfl
    have he : pairMatrix (e x) (e x) =
        (⟨vecMulVec (e x) (e x), by
          show Matrix.IsSymm _
          ext i j
          exact mul_comm _ _⟩ : symmetric n) := by
      ext i j
      simp [pairMatrix]
      ring
    change ‖x‖ ^ 2 ≤ L (pairMatrix (e x) (e x)) ∧ L (pairMatrix (e x) (e x)) ≤ _
    rw [he, ← hp]
    exact hL (e x)
  refine ⟨B, ?_, ?_, ?_⟩
  · intro x y
    change L (pairMatrix (e x) (e y)) = L (pairMatrix (e y) (e x))
    simp only [pairMatrix, add_comm]
  · intro x hx
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.mpr hx) 2) (diag x).1
  · intro x
    obtain ⟨lo, hi⟩ := diag x
    refine ⟨lo, hi, (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans lo)).mpr lo,
      Real.sqrt_le_iff.mpr ⟨mul_nonneg (zero_le_one.trans hD) (norm_nonneg _), ?_⟩⟩
    rw [mul_pow]
    exact hi

end JointAnalysis.AN08
