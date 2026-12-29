import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.MomentUniqueness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory JointExpansions.AN19 Complex
namespace JointExpansions.AN16.MomentUniqueness
variable {n : ℕ}

private lemma expIntegral (f z : E n → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f) (hz : Continuous z)
    (hm : ∀ k : ℕ, (∫ x, z x ^ k * f x) = 0) :
    (∫ x, exp (z x) * f x) = 0 := by
  let F := fun (k : ℕ) (x : E n) => z x ^ k / (k.factorial : ℂ) * f x
  let B := fun (k : ℕ) (x : E n) => ‖z x‖ ^ k / (k.factorial : ℝ) * ‖f x‖
  have hb (x : E n) : HasSum (fun k => B k x) (Real.exp ‖z x‖ * ‖f x‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖z x‖).mul_right _
  have hi : Integrable (fun x => ∑' k, B k x) := by
    simp_rw [fun x => (hb x).tsum_eq]
    exact ((hz.norm.rexp).mul hf.norm).integrable_of_hasCompactSupport
      (hs.norm.mul_left)
  have h := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := F) (f := fun x => exp (z x) * f x) B
    (fun k => (show Continuous (F k) by unfold F; fun_prop).aestronglyMeasurable)
    (fun k => Filter.Eventually.of_forall fun x => by simp [F, B, norm_pow])
    (Filter.Eventually.of_forall fun x => (hb x).summable) hi
    (Filter.Eventually.of_forall fun x => by
      rw [Complex.exp_eq_exp_ℂ]
      exact (NormedSpace.expSeries_div_hasSum_exp (z x)).mul_right _)
  have hzero (k : ℕ) : (∫ x, F k x) = 0 := by
    simp only [F, div_eq_inv_mul, mul_assoc, integral_const_mul, hm, mul_zero]
  simp_rw [hzero] at h
  exact h.unique (hasSum_zero)

set_option maxHeartbeats 600000 in
private lemma linearMoments (c : Fin n → ℂ) (f : E n → ℂ) (hf : Continuous f)
    (hs : HasCompactSupport f)
    (hm : ∀ α : Fin n → ℕ, (∫ x : E n, (∏ j, (x j : ℂ) ^ α j) * f x) = 0)
    (k : ℕ) : (∫ x : E n, (∑ j, c j * (x j : ℂ)) ^ k * f x) = 0 := by
  induction k generalizing f with
  | zero => simpa using hm (fun _ => 0)
  | succ k ih =>
    let z := fun x : E n => ∑ j, c j * (x j : ℂ)
    have hz : Continuous z := by unfold z; fun_prop
    let g := fun (i : Fin n) (x : E n) => (x i : ℂ) * f x
    have hg (i) : Continuous (g i) := by unfold g; fun_prop
    have hgs (i) : HasCompactSupport (g i) :=
      hs.mul_left (f := fun x : E n => (x i : ℂ))
    have he (x : E n) : z x ^ (k+1) * f x = ∑ i, c i * (z x ^ k * g i x) := by
      rw [pow_succ, show z x = ∑ i, c i * (x i : ℂ) from rfl, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      unfold g
      ring
    change (∫ x, z x ^ (k+1) * f x) = 0
    simp_rw [he]
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro i _
      rw [integral_const_mul, show (∫ x, z x ^ k * g i x) = 0 from ?_, mul_zero]
      apply ih _ (hg i) (hgs i)
      intro α
      have hh := hm (fun j => α j + if j = i then 1 else 0)
      simp only [pow_add, Finset.prod_mul_distrib] at hh
      simpa [apply_ite, mul_assoc, g] using hh
    · intro i _
      exact (((hz.pow k).mul (hg i)).integrable_of_hasCompactSupport
        ((hgs i).mul_left (f := fun x => z x ^ k))).const_mul _

theorem euclidean : Expected.euclidean := by
  intro n _ f hf hs hm
  have hF : fourier f = 0 := by
    funext ξ
    let c := fun j => -I * (ξ j : ℂ)
    have he (x : E n) : -I * (dot x ξ : ℂ) = ∑ j, c j * (x j : ℂ) := by
      simp only [dot, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        ofReal_sum, ofReal_mul, Finset.mul_sum, c, mul_assoc]
    unfold JointExpansions.AN19.fourier euclideanVolume
    simp_rw [he]
    exact expIntegral f _ hf hs (by fun_prop) (linearMoments c f hf hs hm)
  have hi : Integrable (fourier f) := hF.symm ▸ integrable_zero _ _ _
  have hinv := ((FourierScale.l1 f (hf.integrable_of_hasCompactSupport hs)).2.2.2 hi).2
  funext x
  rw [hinv x hf.continuousAt, hF]
  simp [inverseFourier]

theorem real : Expected.real := by
  intro f hf hs hm
  let e : E 1 ≃ₜ ℝ := (PiLp.homeomorph 2 (fun _ : Fin 1 => ℝ)).trans
    (Homeomorph.funUnique (Fin 1) ℝ)
  let m : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hp : MeasurePreserving m :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  have hz : f ∘ e = 0 := by
    apply euclidean (by decide) _ (hf.comp e.continuous) (hs.comp_homeomorph e)
    intro α
    simp only [Function.comp_apply, Fin.prod_univ_one]
    exact (hp.integral_comp' (fun t : ℝ => (t : ℂ) ^ α 0 * f t)).trans (hm _)
  funext t
  simpa using congrFun hz (e.symm t)

end JointExpansions.AN16.MomentUniqueness
