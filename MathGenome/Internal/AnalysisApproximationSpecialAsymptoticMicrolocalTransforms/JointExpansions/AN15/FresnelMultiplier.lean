import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.FresnelMultiplier
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C03_COMPLEX_GAUSSIAN
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.QuadraticData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale

noncomputable section
open MeasureTheory Filter Complex
open scoped Real ContDiff Topology
namespace JointExpansions.AN15
open JointExpansions.AN19
namespace Fresnel
variable {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}

lemma diag (B : OrthonormalBasis (Fin d) ℝ (E d)) (a : Fin d → ℝ)
    (ha : ∀ i, H.toEuclideanLin (B i) = a i • B i) (x : E d) :
    dot x (H.toEuclideanLin x) = ∑ i, a i * (B.repr x i)^2 := by
  conv_lhs => arg 2; arg 2; rw [← B.sum_repr x]
  simp only [dot, map_sum, map_smul, ha, inner_sum, real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm (B i), ← B.repr_apply_apply]
  ring

variable (h : H.IsHermitian) (hd : H.det ≠ 0)
include h in
lemma eig (i : Fin d) :
    H.toEuclideanLin (h.eigenvectorBasis i) = h.eigenvalues i • h.eigenvectorBasis i := by
  exact congrArg (WithLp.toLp 2) (h.mulVec_eigenvectorBasis i)

include hd in
lemma nz (i : Fin d) : h.eigenvalues i ≠ 0 := by
  rw [h.det_eq_prod_eigenvalues] at hd
  simpa using (Finset.prod_ne_zero_iff.mp hd i (Finset.mem_univ i))

include hd in
lemma invEig (i : Fin d) :
    (H⁻¹).toEuclideanLin (h.eigenvectorBasis i) =
      (h.eigenvalues i)⁻¹ • h.eigenvectorBasis i := by
  have e := congrArg (fun v => (H⁻¹).mulVec v) (h.mulVec_eigenvectorBasis i)
  dsimp at e
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec, Matrix.mulVec_smul] at e
  exact congrArg (WithLp.toLp 2) ((eq_inv_smul_iff₀ (nz h hd i)).mpr e.symm)

include h in
lemma sig : (hessianSignature H : ℂ) = ∑ i, (Real.sign (h.eigenvalues i) : ℂ) := by
  have e (x : ℝ) : (Real.sign x : ℂ) =
      (if 0 < x then 1 else 0 : ℂ) - (if x < 0 then 1 else 0) := by
    rcases lt_trichotomy x 0 with hx|hx|hx
    · simp [Real.sign_of_neg hx, hx, hx.not_gt]
    · simp [hx]
    · simp [Real.sign_of_pos hx, hx, hx.not_gt]
  simp only [hessianSignature, h.roots_charpoly_eq_eigenvalues, Multiset.countP_map,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq, Int.cast_sub, Int.cast_natCast,
    e, Finset.sum_sub_distrib, Finset.sum_boole]
  rfl


def pref (H : Matrix (Fin d) (Fin d) ℝ) (l : ℝ) : ℂ :=
  ↑((2 * π / l) ^ ((d : ℝ) / 2) : ℝ) *
      exp (I * π * ↑(hessianSignature H) / 4) / ↑(Real.sqrt |H.det|)

def roots (h : H.IsHermitian) (l ε : ℝ) : ℂ :=
  ∏ i, (Real.sqrt (2 * π) : ℂ) *
    ((ε : ℂ) - I * l * h.eigenvalues i) ^ (-(1 / 2) : ℂ)

variable {l ε : ℝ}

lemma rootLimit (hl : 0 < l) (a : ℝ) (ha : a ≠ 0) :
    Tendsto (fun ε : ℝ => (Real.sqrt (2 * π) : ℂ) *
      ((ε : ℂ) - I * l * a) ^ (-(1 / 2) : ℂ)) (𝓝[>] 0)
      (𝓝 (↑(Real.sqrt (2 * π / l)) / ↑(Real.sqrt |a|) *
        exp (I * π * Real.sign a / 4))) := by
  have t := (gaussianBoundary a ha l hl).const_mul (Real.sqrt (2 * π) : ℂ)
  rw [← mul_assoc, Real.rpow_neg (by positivity : 0 ≤ l * |a|),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul hl.le, ofReal_inv, ofReal_mul, ← div_eq_mul_inv, div_mul_eq_div_div] at t
  rw [Real.sqrt_div (by positivity : 0 ≤ 2 * π),
    ofReal_div]
  exact t

include h hd in
lemma rootsLimit (hl : 0 < l) :
    Tendsto (roots h l) (𝓝[>] 0) (𝓝 (pref H l)) := by
  unfold roots pref
  have t := tendsto_finsetProd Finset.univ (fun i _ => rootLimit hl _ (nz h hd i))
  rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← exp_sum, ← Finset.sum_div, ← Finset.mul_sum,
    ← sig h, ← ofReal_prod, ← Real.sqrt_prod _ (fun i _ => abs_nonneg (h.eigenvalues i)),
    ← Finset.abs_prod] at t
  rw [h.det_eq_prod_eigenvalues, show (d : ℝ) / 2 = 1 / 2 * (d : ℝ) by ring,
    Real.rpow_mul_natCast (by positivity), ← Real.sqrt_eq_rpow, ofReal_pow,
    mul_div_right_comm]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using t


def dual (h : H.IsHermitian) (l ε : ℝ) (ξ : E d) : ℂ :=
  exp (∑ i, -(h.eigenvectorBasis.repr ξ i : ℂ)^2 /
    (2 * ((ε : ℂ) - I * l * h.eigenvalues i)))

lemma dualBound (hε : 0 < ε) (ξ : E d) : ‖dual h l ε ξ‖ ≤ 1 := by
  rw [dual, norm_exp, Real.exp_le_one_iff, re_sum]
  apply Finset.sum_nonpos
  intro i _
  generalize h.eigenvectorBasis.repr ξ i = x
  rw [← ofReal_pow, ← ofReal_neg, div_re]
  simp only [ofReal_re, ofReal_im, zero_mul, zero_div, add_zero]
  apply div_nonpos_of_nonpos_of_nonneg _ (normSq_nonneg _)
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
  simp [hε.le]

include hd in
lemma dualLimit (hl : 0 < l) (ξ : E d) :
    Tendsto (fun ε => dual h l ε ξ) (𝓝[>] 0)
      (𝓝 (exp (-I * ↑(dot ξ ((H⁻¹).toEuclideanLin ξ)) / (2 * l)))) := by
  have c : ContinuousAt (fun ε => dual h l ε ξ) 0 := by
    unfold dual
    apply ContinuousAt.cexp
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.div
    · exact tendsto_const_nhds
    · exact (show ContinuousAt (fun ε : ℝ => 2 * ((ε : ℂ) - I * l * h.eigenvalues i)) 0 by fun_prop).tendsto
    · simp [hl.ne', nz h hd i]
  suffices dual h l 0 ξ = exp (-I * ↑(dot ξ ((H⁻¹).toEuclideanLin ξ)) / (2 * l)) by
    rw [← this]
    exact c.continuousWithinAt
  rw [dual, diag _ _ (invEig h hd), ofReal_sum, Finset.mul_sum, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hn := nz h hd i
  push_cast
  rw [zero_sub]
  field_simp
  ring_nf
  simp [I_sq]


def kernel (H : Matrix (Fin d) (Fin d) ℝ) (l ε : ℝ) (y : E d) : ℂ :=
  exp (-((ε : ℂ) / 2) * ‖y‖ ^ 2) * exp (I * l * ↑(dot y (H.toEuclideanLin y)) / 2)

include h in
lemma factor (y ξ : E d) :
    kernel H l ε y * exp (I * ↑(dot y ξ)) =
    ∏ i, exp (-((ε : ℂ) - I * l * h.eigenvalues i) *
        (h.eigenvectorBasis.repr y i : ℂ)^2 / 2) *
      exp (I * h.eigenvectorBasis.repr ξ i * h.eigenvectorBasis.repr y i) := by
  let e := h.eigenvectorBasis.repr
  have n : ‖y‖^2 = ∑ i, (e y i)^2 := by
    rw [← e.norm_map y, EuclideanSpace.norm_sq_eq]
    simp
  have p : dot y ξ = ∑ i, e ξ i * e y i := by
    rw [dot, ← e.inner_map_map y ξ, PiLp.inner_apply]
    simp [RCLike.inner_apply]
  unfold kernel
  simp_rw [← exp_add, ← exp_sum]
  congr 1
  rw [diag _ _ (eig h), p, ← ofReal_pow, n]
  simp only [ofReal_sum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [e]
  push_cast
  ring

lemma gaussian (hε : 0 < ε) (ξ : E d) :
    (∫ y, kernel H l ε y * exp (I * ↑(dot y ξ))) =
      roots h l ε * dual h l ε ξ := by
  let e := h.eigenvectorBasis.repr
  rw [← e.symm.measurePreserving.integral_comp e.symm.toHomeomorph.measurableEmbedding,
    ← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp only [factor h, show h.eigenvectorBasis.repr = e from rfl,
    LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
  rw [integral_fintype_prod_volume_eq_prod (f := fun i (x : ℝ) =>
    exp (-((ε : ℂ) - I * l * h.eigenvalues i) * (x : ℂ)^2 / 2) *
      exp (I * e ξ i * x)), roots, dual, exp_sum, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (gaussianFourier _ (by simp [hε]) _).2


lemma kernelCont : Continuous (kernel H l ε) := by
  unfold kernel dot
  fun_prop

lemma kernelInt (hε : 0 < ε) : Integrable (kernel H l ε) := by
  have g := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < ((ε : ℂ) / 2).re by simp [hε]) 0 (0 : E d)
  apply g.mono kernelCont.aestronglyMeasurable
  filter_upwards with y
  simp [kernel, Complex.norm_exp]

lemma damped (hε : 0 < ε) (b : E d → ℂ) (hb : Integrable b)
    (cb : Continuous b) (fb : Integrable (fourier b)) :
    (∫ y, kernel H l ε y * b y) =
    ((2 * (π : ℂ)) ^ d)⁻¹ *
      (roots h l ε * ∫ ξ, fourier b ξ * dual h l ε ξ) := by
  let f := fun y ξ : E d => kernel H l ε y * exp (I * ↑(dot y ξ)) * fourier b ξ
  have hc := (FourierScale.l1 b hb).1
  have fi : Integrable (Function.uncurry f) (volume.prod volume) := by
    apply ((kernelInt (H := H) (l := l) hε).mul_prod fb).mono
    · apply Continuous.aestronglyMeasurable
      have ck : Continuous (kernel H l ε) := kernelCont
      unfold Function.uncurry f dot
      fun_prop
    · filter_upwards with p
      simp [Function.uncurry, f, Complex.norm_exp]
  have left (y : E d) : kernel H l ε y * b y =
      ((2 * (π : ℂ)) ^ d)⁻¹ * ∫ ξ, f y ξ := by
    rw [((FourierScale.l1 b hb).2.2.2 fb).2 y cb.continuousAt, inverseFourier]
    simp only [euclideanVolume, f, mul_assoc, integral_const_mul]
    ring
  have right (ξ : E d) : (∫ y, f y ξ) = roots h l ε * (fourier b ξ * dual h l ε ξ) := by
    unfold f
    rw [integral_mul_const, gaussian h hε]
    ring
  simp_rw [left, integral_const_mul, integral_integral_swap fi, right, integral_const_mul]

lemma originalLimit (b : E d → ℂ) (hb : Integrable b) :
    Tendsto (fun ε => ∫ y, kernel H l ε y * b y) (𝓝[>] 0)
      (𝓝 (∫ y, exp (I * l * ↑(dot y (H.toEuclideanLin y)) / 2) * b y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖b y‖) _
    _ hb.norm
  · filter_upwards with y
    have c : Continuous (fun ε => kernel H l ε y * b y) := by unfold kernel; fun_prop
    simpa [kernel] using (c.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  · filter_upwards with ε
    exact kernelCont.aestronglyMeasurable.mul hb.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    filter_upwards with y
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    simp [kernel, Complex.norm_exp, ← ofReal_pow]
    positivity


include hd in
lemma transformedLimit (hl : 0 < l) (g : E d → ℂ) (hg : Integrable g) :
    Tendsto (fun ε => ∫ ξ, g ξ * dual h l ε ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, g ξ * exp (-I * ↑(dot ξ ((H⁻¹).toEuclideanLin ξ)) / (2 * l)))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖g ξ‖) _ _ hg.norm
  · filter_upwards with ξ
    exact (dualLimit h hd hl ξ).const_mul _
  · filter_upwards with ε
    have c : Continuous (dual h l ε) := by unfold dual; fun_prop
    exact hg.aestronglyMeasurable.mul c.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards with ξ
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (dualBound h hε ξ)

end Fresnel
open Fresnel

theorem fresnelMultiplier : Expected.fresnelMultiplier := by
  intro d H h hd b cb sb l hl
  have hb : Integrable b := cb.continuous.integrable_of_hasCompactSupport sb
  have fb : Integrable (fourier b) := by
    obtain ⟨g, hg⟩ := (FourierScale.schwartz (sb.toSchwartzMap cb)).1
    change ⇑g = fourier b at hg
    rw [← hg]
    exact g.integrable
  have t := ((rootsLimit h hd hl).mul (transformedLimit h hd hl _ fb)).const_mul
    (((2 * (π : ℂ)) ^ d)⁻¹)
  rw [mul_left_comm _ (pref H l)] at t
  apply tendsto_nhds_unique (originalLimit (H := H) (l := l) b hb)
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (damped h hε b hb cb.continuous fb).symm

end JointExpansions.AN15

