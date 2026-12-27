import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_LOG_SOBOLEV
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Herbst
import Mathlib.Probability.Moments.MGFAnalytic

open MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal RealInnerProductSpace
noncomputable section
namespace JointAnalysis.AN08
open private energy energyData from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_LOG_SOBOLEV
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

private lemma sumCoord (h : E n → ℝ) (x : E n) :
    ∑ i, coordD i h x ^ 2 = ‖fderiv ℝ h x‖ ^ 2 := by
  unfold coordD
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ (E n)).surjective (fderiv ℝ h x)
  rw [← hv, LinearIsometryEquiv.norm_map, PiLp.norm_sq_eq_of_L2]
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right,
    Real.norm_eq_abs]

private lemma scaledHessian (t : ℝ) (L : E n →L[ℝ] E n →L[ℝ] ℝ) :
    ‖t • L‖ ≤ ‖t‖ * ‖L‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm x) (norm_nonneg _)

private lemma expEntropy {g : E n → ℝ} (hg : ContDiff ℝ 2 g)
    {A K D : ℝ} (u : ∀ x, ‖g x‖ ≤ A) (d : ∀ x, ‖fderiv ℝ g x‖ ≤ K)
    (dd : ∀ x, ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ D) :
    let μ := stdGaussian (E n)
    let m := ∫ x, Real.exp (g x) ∂μ
    (∫ x, g x * Real.exp (g x) ∂μ) - m * Real.log m ≤ 1/2 * (K^2 * m) := by
  let h := fun x => Real.exp (g x)
  let B := Real.exp A
  have hp (x) : 0 < h x := Real.exp_pos _
  have ub (x) : ‖h x‖ ≤ B := by
    rw [Real.norm_eq_abs, abs_of_pos (hp x)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (u x))
  have lb (x) : Real.exp (-A) ≤ h x :=
    Real.exp_le_exp.mpr (abs_le.mp (u x)).1
  have hc : ContDiff ℝ 2 h := hg.exp
  have dh : fderiv ℝ h = h • fderiv ℝ g := by
    ext1 x
    exact fderiv_exp (hg.differentiable (by norm_num) x)
  have db (x) : ‖fderiv ℝ h x‖ ≤ B*K := by
    rw [dh, show (h • fderiv ℝ g) x = h x • fderiv ℝ g x from rfl, norm_smul]
    exact mul_le_mul (ub x) (d x) (norm_nonneg _) (Real.exp_pos _).le
  have ddb (x) : ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ B*D + B*K*K := by
    rw [dh, fderiv_smul (hc.differentiable (by norm_num) x)
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)]
    apply le_trans (norm_add_le (h x • fderiv ℝ (fderiv ℝ g) x) ((fderiv ℝ h x).smulRight (fderiv ℝ g x)))
    apply add_le_add
    · apply le_trans (scaledHessian (h x) (fderiv ℝ (fderiv ℝ g) x))
      exact mul_le_mul (ub x) (dd x) (norm_nonneg (fderiv ℝ (fderiv ℝ g) x)) (Real.exp_pos _).le
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (db x) (d x) (norm_nonneg _) ((norm_nonneg _).trans (db x))
  let C := max B (max (B*K) (B*D + B*K*K))
  have H := gaussianLogSobolev h hc _ C (Real.exp_pos (-A))
    (fun x => ⟨lb x, ((le_abs_self _).trans (ub x)).trans (le_max_left _ _)⟩)
    (fun x => (db x).trans (le_max_of_le_right (le_max_left _ _)))
    (fun x => (ddb x).trans (le_max_of_le_right (le_max_right _ _)))
  have heq : (fun x => h x * Real.log (h x)) = fun x => g x * Real.exp (g x) := by
    ext x
    simp [h, mul_comm]
  rw [heq] at H
  obtain ⟨ec,eb⟩ := energyData hc (Real.exp_pos _) lb db
  refine H.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [← integral_const_mul]
  refine integral_mono (Integrable.of_bound ec.aestronglyMeasurable _ (.of_forall eb))
    ((Integrable.of_bound hc.continuous.aestronglyMeasurable B (.of_forall ub)).const_mul _) ?_
  intro x
  change energy h x ≤ K^2 * h x
  unfold energy
  rw [sumCoord, dh, show (h • fderiv ℝ g) x = h x • fderiv ℝ g x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (hp x)]
  apply (div_le_iff₀ (hp x)).mpr
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (d x) 2)
    (sq_nonneg (h x))).trans_eq (by ring)

private lemma slopeBound {p q : ℝ → ℝ} {a : ℝ} (z : p 0 = 0)
    (dp : ∀ s, HasDerivAt p (q s) s)
    (bound : ∀ s, s * q s - p s ≤ a * s^2) :
    p 1 - q 0 ≤ a := by
  let F := fun s => p s / s - a*s
  have df (s : ℝ) (hs : 0 < s) :
      HasDerivAt F ((q s * s - p s * 1) / s^2 - a * 1) s :=
    ((dp s).div (hasDerivAt_id' s) hs.ne').sub ((hasDerivAt_id' s).const_mul a)
  have anti : AntitoneOn F (Set.Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun s hs => (df s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (df s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have h : 0 < s := interior_subset hs
      rw [(df s h).deriv, sub_nonpos, mul_one, mul_one, div_le_iff₀ (by positivity), mul_comm (q s)]
      exact bound s
  have lim : Tendsto (fun s => p s / s) (𝓝[>] 0) (𝓝 (q 0)) := by
    have H := (hasDerivAt_iff_tendsto_slope.mp (dp 0)).mono_left (nhdsGT_le_nhdsNE _)
    rw [show (fun s => p s / s) = slope p 0 by ext s; simp [slope_def_field, z]]
    exact H
  have lf : Tendsto F (𝓝[>] 0) (𝓝 (q 0)) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [F] using lim.sub (ht.const_mul a)
  have h : F 1 ≤ q 0 := by
    apply ge_of_tendsto lf
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with s hs h1 using anti hs (show (0 : ℝ) < 1 by norm_num) (le_of_lt h1)
  simp [F] at h
  linarith

private lemma diffBound {f : E n → ℝ} {b : ℝ≥0} (lip : LipschitzWith b f)
    (hf : ContDiff ℝ 2 f) {C : ℝ} (u : ∀ x, ‖f x‖ ≤ C)
    (dd : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C) (t : ℝ)
    (hi : t ∈ interior (integrableExpSet f (stdGaussian (E n)))) :
    let μ := stdGaussian (E n)
    t * deriv (cgf f μ) t - cgf f μ t ≤ (b : ℝ)^2 * t^2 / 2 := by
  let μ := stdGaussian (E n)
  let g := t • f
  have dg : fderiv ℝ g = t • fderiv ℝ f := by
    ext1 x
    exact fderiv_const_smul (hf.differentiable (by norm_num) x) t
  have ug (x) : ‖g x‖ ≤ ‖t‖ * C := by
    rw [show g x = t • f x from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_left (u x) (norm_nonneg _)
  have db (x) : ‖fderiv ℝ g x‖ ≤ ‖t‖ * b := by
    rw [dg, Pi.smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_le_of_lipschitz ℝ lip) (norm_nonneg _)
  have ddb (x) : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ ‖t‖ * C := by
    rw [dg, fderiv_const_smul ((hf.fderiv_right (m := 1)
      (by norm_num)).differentiable one_ne_zero x)]
    apply le_trans (scaledHessian t (fderiv ℝ (fderiv ℝ f) x))
    exact mul_le_mul_of_nonneg_left (dd x) (norm_nonneg _)
  have H := expEntropy (show ContDiff ℝ 2 g from contDiff_const.smul hf) ug db ddb
  have pos : 0 < mgf f μ t := mgf_pos (show t ∈ integrableExpSet f μ from interior_subset hi)
  change t * deriv (cgf f μ) t - cgf f μ t ≤ _
  rw [deriv_cgf hi, cgf, ← mul_div_assoc, div_sub' pos.ne', div_le_iff₀ pos,
    ← integral_const_mul]
  simp only [g, Pi.smul_apply, smul_eq_mul, mul_assoc] at H
  change (∫ x, t * (f x * Real.exp (t * f x)) ∂μ) - mgf f μ t * Real.log (mgf f μ t) ≤
    1/2 * ((‖t‖ * b)^2 * mgf f μ t) at H
  rw [Real.norm_eq_abs, mul_pow, sq_abs] at H
  linarith

theorem herbst : Specs.herbst := by
  intro n f b lip hf C u _ dd t
  let μ := stdGaussian (E n)
  have hi (r : ℝ) : Integrable (fun x => Real.exp (r * f x)) μ := by
    refine Integrable.of_bound ((continuous_const.mul hf.continuous).rexp.aestronglyMeasurable) (Real.exp (‖r‖ * C)) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (u x) (abs_nonneg _)
  have allInt (r : ℝ) : r ∈ interior (integrableExpSet f μ) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.Eventually.of_forall hi
  let p := fun s : ℝ => cgf f μ (s*t)
  let q := fun s : ℝ => deriv (cgf f μ) (s*t) * (1*t)
  have dp (s : ℝ) : HasDerivAt p (q s) s := by
    exact
      (analyticAt_cgf (allInt (s*t))).differentiableAt.hasDerivAt.comp s (h₂ := cgf f μ) (h := fun y => y * t)
        ((hasDerivAt_id' s).mul_const t)
  have bound (s : ℝ) : s * q s - p s ≤ ((b : ℝ)^2 * t^2 / 2) * s^2 := by
    unfold p q
    have H := diffBound lip hf u dd (s*t) (allInt _)
    unfold μ
    linarith
  have H := slopeBound (p := p) (by simp [p]) dp bound
  simp only [p, q, one_mul, zero_mul, deriv_cgf_zero (allInt 0),
    probReal_univ, div_one] at H
  let m := ∫ y, f y ∂μ
  have shift : (fun x => Real.exp (t * (f x - m))) =
      fun x => Real.exp (t * f x) / Real.exp (t * m) := by
    ext x
    rw [mul_sub, Real.exp_sub]
  change Real.log (∫ x, Real.exp (t * (f x - m)) ∂μ) ≤ _
  rw [shift, integral_div]
  change Real.log (mgf f μ t / Real.exp (t * m)) ≤ _
  rw [Real.log_div (mgf_pos (hi t)).ne' (Real.exp_pos _).ne',
    Real.log_exp, mul_comm t m]
  exact H

end JointAnalysis.AN08
