import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Gaussian
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_TYPE_DEF
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GaussianType
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory ProbabilityTheory
noncomputable section
namespace JointAnalysis.AN08
open Rademacher SignLaw
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ} {T C : ℝ}

private lemma sign_bounds (ht : hasType X 2 T) (hc : hasCotype X 2 C) (x : Fin n → X) :
    let A := Real.sqrt (∑ i, ‖x i‖ ^ 2)
    let B := Real.sqrt (expectation fun ω => ‖signSum x ω‖ ^ 2)
    B ≤ T * A ∧ A ≤ C * B := by
  simpa [quadraticMean, SignLaw.moment, cotypeNorm, listNorm, Real.rpow_two, Real.sqrt_eq_rpow]
    using And.intro (ht.2 x) (hc.2 x)

lemma type_constants_ge_one [Nontrivial X] (ht : hasType X 2 T) (hc : hasCotype X 2 C) :
    1 ≤ T ∧ 1 ≤ C := by
  obtain ⟨z, hz⟩ := exists_ne (0 : X)
  have h := sign_bounds ht hc (fun _ : Fin 1 => z)
  have hs (ω : Fin 1 → Bool) : ‖signSum (fun _ : Fin 1 => z) ω‖ = ‖z‖ := by
    simp [signSum, sign]; split <;> simp
  simp only [hs, expectation, Fintype.expect_const, Fin.sum_univ_one,
    Real.sqrt_sq (norm_nonneg _)] at h
  have hp := norm_pos_iff.mpr hz
  exact ⟨le_of_mul_le_mul_right (by simpa using h.1) hp,
    le_of_mul_le_mul_right (by simpa using h.2) hp⟩

private lemma coord_sq (i : Fin n) :
    (∫ g : E n, g i ^ 2 ∂stdGaussian _) = 1 := by
  have h := variance_dual_stdGaussian (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))
  rw [variance_eq_integral (by fun_prop), integral_strongDual_stdGaussian] at h
  simpa [innerSL_apply_apply, EuclideanSpace.inner_single_left] using h

private def flipSigns (ω : Fin n → Bool) : E n ≃ₗᵢ[ℝ] E n where
  toFun g := WithLp.toLp 2 (fun i => sign i ω * g i)
  invFun g := WithLp.toLp 2 (fun i => sign i ω * g i)
  left_inv g := by ext i; simp [sign]; split <;> simp
  right_inv g := by ext i; simp [sign]; split <;> simp
  map_add' g h := by ext i; simp [mul_add]
  map_smul' r g := by ext i; simp [mul_left_comm]
  norm_map' g := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    simp [sign]

private def energy (x : Fin n → X) (g : E n) := ∑ i, ‖g i • x i‖ ^ 2
private def average (x : Fin n → X) (g : E n) :=
  expectation fun ω => ‖signSum (fun i => g i • x i) ω‖ ^ 2

private lemma energy_integral (x : Fin n → X) :
    Integrable (energy x) (stdGaussian _) ∧
    (∫ g, energy x g ∂stdGaussian _) = ∑ i, ‖x i‖ ^ 2 := by
  have hi (i : Fin n) : Integrable (fun g : E n => g i ^ 2 * ‖x i‖ ^ 2) (stdGaussian _) := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (IsGaussian.memLp_two_id (μ := stdGaussian (E n)))
    simpa [Function.comp_def] using h.integrable_sq.mul_const (‖x i‖ ^ 2)
  unfold energy
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp_rw [integral_mul_const, coord_sq, one_mul]

private lemma average_integral (x : Fin n → X) :
    Integrable (average x) (stdGaussian _) ∧
    (∫ g, average x g ∂stdGaussian _) =
    ∫ g : E n, ‖∑ i, g i • x i‖ ^ 2 ∂stdGaussian _ := by
  let F := fun g : E n => ‖∑ i, g i • x i‖ ^ 2
  have hf : Integrable F (stdGaussian _) := by
    let L : E n →L[ℝ] X := ∑ i, (EuclideanSpace.proj i).smulRight (x i)
    have h := (L.comp_memLp' (IsGaussian.memLp_two_id (μ := stdGaussian (E n)))).norm.integrable_sq
    simpa [F, L, sum_apply, Function.comp_def] using h
  have hm (ω : Fin n → Bool) : MeasurePreserving (flipSigns ω)
      (stdGaussian _) (stdGaussian _) :=
    ⟨(flipSigns ω).continuous.measurable, stdGaussian_map _⟩
  have hi (ω : Fin n → Bool) : Integrable (fun g => F (flipSigns ω g)) (stdGaussian _) :=
    (hm ω).integrable_comp_of_integrable hf
  have he (ω : Fin n → Bool) :
      (∫ g, F (flipSigns ω g) ∂stdGaussian _) = ∫ g, F g ∂stdGaussian _ := by
    simpa only [stdGaussian_map] using
      (integral_map (μ := stdGaussian _) (flipSigns ω).continuous.aemeasurable
        (f := F) (by unfold F; fun_prop)).symm
  have ha (g : E n) : average x g = expectation (fun ω => F (flipSigns ω g)) := by
    simp [average, signSum, F, flipSigns, mul_smul]
  change Integrable (fun g => average x g) _ ∧ _
  simp_rw [ha, expectation_eq]
  refine ⟨(integrable_finsetSum _ (fun ω _ => hi ω)).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (fun ω _ => hi ω)]
  simp_rw [he]
  rw [← expectation_eq]
  exact Fintype.expect_const _

private lemma pointwise (ht : hasType X 2 T) (hc : hasCotype X 2 C)
    (x : Fin n → X) (g : E n) :
    energy x g ≤ C ^ 2 * average x g ∧ average x g ≤ T ^ 2 * energy x g := by
  have h : Real.sqrt (average x g) ≤ T * Real.sqrt (energy x g) ∧
      Real.sqrt (energy x g) ≤ C * Real.sqrt (average x g) :=
    sign_bounds ht hc (fun i => g i • x i)
  have ha : 0 ≤ average x g := by
    unfold average
    rw [expectation_eq]
    positivity
  have hb : 0 ≤ energy x g := by unfold energy; positivity
  simpa only [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb] using
    And.intro (pow_le_pow_left₀ (Real.sqrt_nonneg _) h.2 2)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) h.1 2)

lemma gaussianSquaredBounds (ht : hasType X 2 T) (hc : hasCotype X 2 C)
    (x : Fin n → X) :
    let G := ∫ g : E n, ‖∑ i, g i • x i‖ ^ 2 ∂stdGaussian _
    (∑ i, ‖x i‖ ^ 2) ≤ C ^ 2 * G ∧ G ≤ T ^ 2 * (∑ i, ‖x i‖ ^ 2) := by
  obtain ⟨hi, he⟩ := energy_integral x
  obtain ⟨hj, hf⟩ := average_integral x
  have lo := integral_mono hi (hj.const_mul (C ^ 2)) (fun g => (pointwise ht hc x g).1)
  have up := integral_mono hj (hi.const_mul (T ^ 2)) (fun g => (pointwise ht hc x g).2)
  rw [integral_const_mul, he, hf] at lo up
  exact ⟨lo, up⟩

theorem gaussianTypeBounds [CompleteSpace X] [Nontrivial X] {T C : ℝ}
    (ht : hasType X 2 T) (hc : hasCotype X 2 C) :
    1 ≤ T ∧ 1 ≤ C ∧ ∀ {m : ℕ} (x : Fin m → X),
      let G := ∫ g : E m, ‖∑ i, g i • x i‖ ^ 2 ∂stdGaussian _
      (Real.sqrt (2 / Real.pi) / C) ^ 2 * (∑ i, ‖x i‖ ^ 2) ≤ G ∧
      G ≤ T ^ 2 * (∑ i, ‖x i‖ ^ 2) := by
  obtain ⟨hT, hC⟩ := type_constants_ge_one ht hc
  refine ⟨hT, hC, ?_⟩
  intro m x
  obtain ⟨lo, up⟩ := gaussianSquaredBounds ht hc x
  refine ⟨?_, up⟩
  have hp : 0 < C := lt_of_lt_of_le zero_lt_one hC
  rw [div_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity), mul_comm _ (C ^ 2)]
  exact le_trans (mul_le_of_le_one_left (by positivity)
    ((div_le_one Real.pi_pos).mpr Real.two_le_pi)) lo

end JointAnalysis.AN08
