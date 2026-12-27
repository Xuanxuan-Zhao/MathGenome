import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Herbst
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.LipschitzApprox
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.SubGaussian

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

private theorem integrableExpAffine {n : ℕ} (a d : ℝ) :
    Integrable (fun x : E n => Real.exp (a + d * ‖x‖)) (stdGaussian (E n)) := by
  obtain ⟨C, hC, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (E n))
  refine (hi.const_mul (Real.exp (a + d^2 / (4*C)))).mono' (by fun_prop) ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add, Real.exp_le_exp]
  have h : d * ‖x‖ - C * ‖x‖ ^ 2 ≤ d ^ 2 / (4*C) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2*C*‖x‖ - d)]
  linarith

theorem gaussianLipschitzSubgaussian {n : ℕ} {b : ℝ≥0} {f : E n → ℝ}
    (hf : LipschitzWith b f) :
    let μ := stdGaussian (E n)
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂μ) (b ^ 2) μ := by
  let μ := stdGaussian (E n)
  obtain ⟨u, hu, lim⟩ := lipschitzApprox hf
  let B := fun x : E n => |f 0| + (b : ℝ) * (‖x‖ + 1)
  have hi : Integrable B μ := by
    have hn : Integrable (fun x : E n => ‖x‖) μ := (IsGaussian.integrable_id (μ := μ)).norm
    exact (integrable_const _).add (((hn.add (integrable_const 1))).const_mul (b : ℝ))
  have bound (j : ℕ) (x : E n) : ‖u j x‖ ≤ B x := by
    rw [Real.norm_eq_abs]
    exact (hu j).2.2.2.2.2 x
  have cont (j : ℕ) := (hu j).2.1.continuous
  let m := fun g : E n → ℝ => ∫ x, g x ∂μ
  have ml : Tendsto (fun j => m (u j)) atTop (𝓝 (m f)) :=
    tendsto_integral_of_dominated_convergence B (fun j => (cont j).aestronglyMeasurable)
      hi (fun j => .of_forall (bound j)) (.of_forall lim)
  have step (t : ℝ) :
      Integrable (fun x => Real.exp (t * (f x - m f))) μ ∧
      (∫ x, Real.exp (t * (f x - m f)) ∂μ) ≤ Real.exp ((b : ℝ)^2 * t^2 / 2) := by
    let F := fun (g : E n → ℝ) (x : E n) => Real.exp (t * (g x - m g))
    let D := fun x : E n => Real.exp (|t| * (B x + m B))
    have di : Integrable D μ := by
      convert integrableExpAffine (n := n) (|t| * (|f 0| + b + m B)) (|t| * b) using 1
      funext x
      dsimp [D, B]
      congr 1
      ring
    have db (j : ℕ) (x : E n) : ‖F (u j) x‖ ≤ D x := by
      unfold F D
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add (bound j x)
        (norm_integral_le_of_norm_le hi (.of_forall (bound j))))
    have fl (x : E n) : Tendsto (fun j => F (u j) x) atTop (𝓝 (F f x)) :=
      (tendsto_const_nhds.mul ((lim x).sub ml)).rexp
    have fc (g : E n → ℝ) (hg : Continuous g) : Continuous (F g) := by
      unfold F
      fun_prop
    refine ⟨di.mono' (fc f hf.continuous).aestronglyMeasurable
      (.of_forall fun x => le_of_tendsto (fl x).norm (.of_forall fun j => db j x)), ?_⟩
    have il := tendsto_integral_of_dominated_convergence D
      (fun j => (fc (u j) (cont j)).aestronglyMeasurable) di
      (fun j => .of_forall (db j)) (.of_forall fl)
    apply le_of_tendsto il
    refine .of_forall fun j => Real.le_exp_of_log_le ?_
    obtain ⟨_, h2, lip, ⟨C, h⟩, _⟩ := hu j
    exact herbst (u j) b lip h2 C (fun x => by rw [Real.norm_eq_abs]; exact (h x).1)
      (fun x => (h x).2.1) (fun x => (h x).2.2) t
  exact ⟨fun t => (step t).1, fun t => by rw [NNReal.coe_pow]; exact (step t).2⟩

theorem gaussianConcentration {n : ℕ} {b : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : LipschitzWith b f) (_hb : 0 < b) (r : ℝ) (hr : 0 < r) :
    let μ := stdGaussian (EuclideanSpace ℝ (Fin n))
    μ.real {x | r ≤ |f x - ∫ y, f y ∂μ|} ≤
      2 * Real.exp (-(r ^ 2) / (2 * (b : ℝ) ^ 2)) := by
  let μ := stdGaussian (E n)
  let X := fun x => f x - ∫ y, f y ∂μ
  have h : HasSubgaussianMGF X (b ^ 2) μ := gaussianLipschitzSubgaussian hf
  have events : {x | r ≤ |X x|} = {x | r ≤ X x} ∪ {x | r ≤ (-X) x} := by
    ext x
    exact le_abs (a := r) (b := X x)
  change μ.real {x | r ≤ |X x|} ≤ _
  rw [events, two_mul]
  refine (measureReal_union_le _ _).trans ?_
  simpa only [NNReal.coe_pow] using add_le_add (h.measure_ge_le hr.le) (h.neg.measure_ge_le hr.le)

end JointAnalysis.AN08
