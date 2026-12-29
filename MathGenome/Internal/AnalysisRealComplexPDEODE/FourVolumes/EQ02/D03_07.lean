import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_07
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.Linear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
noncomputable section
open scoped Matrix Matrix.Norms.Operator ContDiff
open Real Matrix
namespace FourVolumes.EQ02.D03_07

private lemma smooth : ContDiff ℝ ∞ rotatingField := by
  have h : rotation = fun t => cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      sin t • !![0, -1; 1, 0] := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  have ht : (fun t => (rotation t)ᵀ) = fun t => cos t • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      sin t • !![0, -1; 1, 0] := by
    ext t i j
    fin_cases i <;> fin_cases j <;> simp [rotation]
  have hr : ContDiff ℝ ∞ rotation := by rw [h]; fun_prop
  have hs : ContDiff ℝ ∞ (fun t => (rotation t)ᵀ) := by rw [ht]; fun_prop
  exact (hr.mul contDiff_const).mul hs

private lemma entries (t : ℝ) : rotatingField t =
    !![-1 + 4 * cos t * sin t, -4 * cos t ^ 2;
        4 * sin t ^ 2, -1 - 4 * cos t * sin t] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotatingField, rotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination -(sin_sq_add_cos_sq t)

private lemma spec (t : ℝ) : spectrum ℂ (complexMatrix (rotatingField t)) = {-1} := by
  rw [show complexMatrix (rotatingField t) = _ from Linear.complexMatrix_real _, entries]
  ext z
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Set.mem_singleton_iff, Matrix.algebraMap_eq_diagonal, Matrix.det_fin_two]
  simp
  calc
    _ ↔ (z - (-1)) ^ 2 = 0 := by
      apply iff_of_eq
      apply congrArg (fun w : ℂ => w = 0)
      ring1
    _ ↔ z = -1 := by rw [sq_eq_zero_iff, sub_eq_zero]

private def path (t : ℝ) : Fin 2 → ℝ :=
  ![exp ((√3 - 1) * t) * (√3 * cos t + sin t),
    exp ((√3 - 1) * t) * (√3 * sin t - cos t)]

private lemma root : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma growth (t : ℝ) :
    ‖(WithLp.toLp 2 (path t) : EuclideanSpace ℝ (Fin 2))‖ =
      2 * exp ((√3 - 1) * t) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp [path]
  generalize exp ((√3 - 1) * t) = e
  linear_combination e^2 * (sin t ^ 2 + cos t ^ 2) * root + 4 * e^2 * sin_sq_add_cos_sq t

private lemma motion (t : ℝ) : HasDerivAt path (rotatingField t *ᵥ path t) t := by
  have he := ((hasDerivAt_id' t).const_mul (√3 - 1)).exp
  have hc := Real.hasDerivAt_cos t
  have hs := Real.hasDerivAt_sin t
  rw [entries, hasDerivAt_pi]
  intro i
  fin_cases i
  · refine (he.mul ((hc.const_mul √3).add hs)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, path]
    linear_combination exp ((√3 - 1) * t) * cos t * root -
      4 * exp ((√3 - 1) * t) * cos t * sin_sq_add_cos_sq t
  · refine (he.mul ((hs.const_mul √3).sub hc)).congr_deriv ?_
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, path]
    linear_combination exp ((√3 - 1) * t) * sin t * root -
      4 * exp ((√3 - 1) * t) * sin t * sin_sq_add_cos_sq t

theorem stableGrowing : stableGrowingStatement := by
  have hp : Function.Periodic rotatingField (2 * π) := by
    intro t
    simp [rotatingField, rotation, sin_add_two_pi, cos_add_two_pi]
  refine ⟨smooth, hp.isBounded_of_continuous (by positivity) smooth.continuous,
    spec, ?_, path, ⟨?_, ?_⟩, growth⟩
  · nlinarith [root, Real.sqrt_nonneg 3]
  · apply ContDiff.contDiffOn
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp [path] <;> fun_prop
  · intro t _
    simpa using (motion t).hasDerivWithinAt (s := Set.univ)

end FourVolumes.EQ02.D03_07
