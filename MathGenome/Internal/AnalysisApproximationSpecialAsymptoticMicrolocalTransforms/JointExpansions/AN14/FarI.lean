import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarI
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.FarK
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C05_BESSEL_POISSON
import Batteries.Tactic.OpenPrivate

open Complex MeasureTheory Set Filter
open scoped Real
noncomputable section
namespace JointExpansions.AN14
open private vanish from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.CylinderRemoval
namespace FarI
open Far

def lead (x : ℝ) : ℂ := ↑(Real.exp x / Real.sqrt (2*π*x))
def q (x s : ℝ) := (s:ℂ) * argW (-↑x)
def folded (b x s : ℝ) : ℂ :=
  (1 + ↑(Real.exp (2*(s-x)))) * (1+q x s)^(b:ℂ)
def kernel (b x : ℝ) := (Iic x).indicator (fun s => W b s * folded b x s)

lemma qeq {x : ℝ} (hx : 0 < x) (s : ℝ) : q x s = ↑(-(s/(2*x))) := by
  unfold q argW
  push_cast
  have : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  field_simp

lemma fold (f : ℝ → ℂ) (h : IntervalIntegrable f volume (-1) 1) :
    (∫ t in (-1:ℝ)..1, f t) = ∫ t in (0:ℝ)..1, f t + f (-t) := by
  have l : IntervalIntegrable f volume (-1) 0 := h.mono_set (by
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0), uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc le_rfl zero_le_one)
  have r : IntervalIntegrable f volume 0 1 := h.mono_set (by
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1), uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have l' : IntervalIntegrable (fun t => f (-t)) volume 0 1 := by
    simpa using ((IntervalIntegrable.iff_comp_neg (by simp)).mp l).symm
  rw [intervalIntegral.integral_add r l', intervalIntegral.integral_comp_neg, neg_zero,
    add_comm, intervalIntegral.integral_add_adjacent_intervals l r]

lemma powers (μ : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (h : s ≤ x) :
    ((x:ℂ)/2)^(μ:ℂ) * (1 - (↑(1-s/x : ℝ):ℂ)^2)^((μ:ℂ)-1/2) =
      ↑(Real.sqrt (x/2)) * ((s:ℂ)^(↑(μ-1/2:ℝ):ℂ) * (1+q x s)^(↑(μ-1/2:ℝ):ℂ)) := by
  have ha : 0 < 1-s/(2*x) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  have he : x/2 * (1-(1-s/x)^2) = s * (1-s/(2*x)) := by field_simp; ring
  have hb : 0 < 1-(1-s/x)^2 := pos_of_mul_pos_right (he.symm ▸ mul_pos hs ha : 0 < x/2 * (1-(1-s/x)^2)) (by positivity)
  rw [qeq hx, ← ofReal_one, ← ofReal_add, ← ofReal_pow, ← ofReal_sub, sub_eq_add_neg 1 (s/(2*x)) |>.symm,
    ← mul_cpow_ofReal_nonneg hs.le ha.le, ← ofReal_mul, ← he, ofReal_mul,
    mul_cpow_ofReal_nonneg (by positivity) hb.le, Real.sqrt_eq_rpow, ofReal_cpow (by positivity),
    ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr (by positivity))]
  push_cast
  rw [show (1:ℂ)/2+(μ-1/2) = μ by ring]

def P (μ x t : ℝ) := exp ((x:ℂ)*t) * (1-(t:ℂ)^2)^((μ:ℂ)-1/2)

lemma point (μ : ℝ) {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (h : s ≤ x) :
    ((x:ℂ)/2)^(μ:ℂ) * (P μ x (1-s/x) + P μ x (-(1-s/x))) =
      ↑(Real.sqrt (x/2)) * ↑(Real.exp x) * (W (μ-1/2) s * folded (μ-1/2) x s) := by
  have hn : (x:ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have e : (x:ℂ) * ↑(1-s/x:ℝ) = x + -(s:ℂ) := by push_cast; field_simp; ring
  have e' : (x:ℂ) * ↑(-(1-s/x):ℝ) = x + -(s:ℂ) + ↑(2*(s-x):ℝ) := by
    push_cast; field_simp; ring
  unfold P
  rw [e, e', exp_add _ (↑(2*(s-x):ℝ)), exp_add, ofReal_neg (1-s/x), neg_sq,
    ← add_mul, mul_left_comm, powers μ hx hs h]
  unfold W folded
  simp only [ofReal_exp, ofReal_neg]
  ring

lemma scalar {x : ℝ} (hx : 0 < x) :
    (↑x:ℂ)⁻¹ * ↑(Real.sqrt (x/2)) * ↑(Real.exp x) / ↑(Real.sqrt π) = lead x := by
  unfold lead
  norm_cast
  rw [Real.sqrt_div hx.le, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
  field_simp
  nlinarith [Real.sq_sqrt hx.le]

set_option maxHeartbeats 600000 in
lemma formula (μ : ℝ) (hm : 0 ≤ μ) {x : ℝ} (hx : 0 < x) :
    besselI μ x = lead x * ((∫ s in Ioi (0:ℝ), kernel (μ-1/2) x s) / Gamma (↑μ+1/2)) := by
  obtain ⟨_,hp,_,he⟩ := bessel_poisson μ x (by simp; linarith) (ofReal_mem_slitPlane.mpr hx)
  erw [he, fold (P μ x) hp]
  have hi := intervalIntegral.inv_smul_integral_comp_sub_div
    (a := 0) (b := x) (fun t => P μ x t + P μ x (-t)) x 1
  rw [div_self hx.ne', sub_self, zero_div, sub_zero, real_smul] at hi
  rw [← hi, intervalIntegral.integral_of_le hx.le, kernel, integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
  have H := setIntegral_congr_fun (μ := volume) (measurableSet_Ioc (a := 0) (b := x))
    (fun s hs => point μ hx hs.1 hs.2)
  simp only [integral_const_mul] at H
  rw [← scalar hx]
  generalize Gamma (↑μ+1/2) = g
  simp only [div_eq_mul_inv, ofReal_inv, mul_inv] at H ⊢
  linear_combination (↑x : ℂ)⁻¹ * (↑(Real.sqrt π):ℂ)⁻¹ * g⁻¹ * H

lemma power_le {u b : ℝ} (hu : 1/2 ≤ u) (hu' : u ≤ 1)
    {m : ℕ} (hb : -(m:ℝ) ≤ b) : ‖(u:ℂ)^(b:ℂ)‖ ≤ 2^m := by
  have hp : 0 < u := by linarith
  rw [norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg hp.le]
  apply (Real.rpow_le_rpow_of_exponent_ge hp hu' hb).trans
  apply (Real.rpow_le_rpow_of_nonpos (by norm_num) hu (by simp)).trans
  simp

lemma taylorI {b x s : ℝ} (n : ℕ) (hb : -1/2 ≤ b) (hx : 0 < x)
    (hs : 0 < s) (h : s ≤ x) :
    ‖(1+q x s)^(b:ℂ) - ∑ j ∈ Finset.range (n+1), bin b j * q x s ^ j‖ ≤
     ‖bin b n * ((b:ℂ)-n)‖ * 2^(n+2) * ((s+2)^(n+1) / x^(n+1)) := by
  rw [qeq hx]
  have hd : s/(2*x) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  apply (taylor b n _ (2^(n+2)) ?_).trans
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), ← div_pow]
    gcongr
    all_goals linarith
  intro t ht
  rw [segment_eq_image] at ht
  obtain ⟨r,hr,rfl⟩ := ht
  simp only [smul_zero, zero_add, real_smul, ← ofReal_mul, ← ofReal_one, ← ofReal_add]
  have hh := mul_le_of_le_one_left (by positivity : 0 ≤ s/(2*x)) hr.2
  have hu : 1/2 ≤ 1+r * -(s/(2*x)) := by linarith
  refine ⟨ofReal_mem_slitPlane.mpr (by linarith), ?_⟩
  have H := power_le (m := n+2) (b := b-n-1) hu
    (by linarith [mul_nonneg hr.1 (by positivity : 0 ≤ s/(2*x))]) (by push_cast; linarith)
  push_cast at H ⊢
  exact H

lemma decay {x : ℝ} (hx : 0 < x) (N : ℕ) :
    Real.exp (-x) ≤ N.factorial / x^N := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(div_le_iff₀ (by positivity : (0:ℝ) < N.factorial)).mp
    (Real.pow_div_factorial_le_exp x hx.le N)]

lemma reflected {x s : ℝ} (hx : 0 < x) (hs : 0 < s) (h : s ≤ x) (N : ℕ) :
    Real.exp (2*(s-x)) ≤ (N.factorial + (2:ℝ)^N) * ((s+2)^N / x^N) := by
  rw [← mul_div_assoc]
  rcases le_total (2*s) x with l|l
  · apply (Real.exp_le_exp.mpr (show 2*(s-x) ≤ -x by linarith)).trans
    apply (decay hx N).trans
    gcongr
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)) |>.trans'
      (le_add_of_nonneg_right (by positivity))
  · apply (Real.exp_le_one_iff.mpr (by linarith : 2*(s-x) ≤ 0)).trans
    rw [le_div_iff₀ (by positivity), one_mul, add_mul, ← mul_pow]
    exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ hx.le (by linarith) _)

def cost (n : ℕ) (b : ℝ) : ℝ :=
  (‖bin b n * ((b:ℂ)-n)‖ * 2^(n+2) + ((n+1).factorial + (2:ℝ)^(n+1))*2) +
    ∑ j ∈ Finset.range (n+1), ‖bin b j‖

lemma cost_pos (n : ℕ) (b : ℝ) : 0 ≤ cost n b := by unfold cost; positivity

lemma inner {b x s : ℝ} (n : ℕ) (hb : -1/2 ≤ b) (hx : 0 < x)
    (hs : 0 < s) (h : s ≤ x) :
    ‖folded b x s - ∑ j ∈ Finset.range (n+1), bin b j * q x s ^ j‖ ≤
      cost n b * ((s+2)^(n+1) / x^(n+1)) := by
  have hp : ‖(1+q x s)^(b:ℂ)‖ ≤ 2 := by
    have hd : s/(2*x) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [qeq hx, ← ofReal_one, ← ofReal_add]
    simpa using power_le (u := 1 + -(s/(2*x))) (m := 1) (b := b)
      (by linarith) (by linarith [show 0 < s/(2*x) by positivity]) (by norm_num; linarith)
  unfold folded cost
  rw [add_mul 1, one_mul, add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (add_le_add (taylorI n hb hx hs h) (mul_le_mul (reflected hx hs h (n+1))
    hp (norm_nonneg _) (by positivity))).trans
  rw [add_mul _ (∑ j ∈ Finset.range (n+1), ‖bin b j‖)]
  exact le_add_of_le_of_nonneg (by apply le_of_eq; ring) (by positivity)

lemma outer {b x s : ℝ} (n : ℕ) (hx : 0 < x) (h : x ≤ s) :
    ‖∑ j ∈ Finset.range (n+1), bin b j * q x s ^ j‖ ≤
      cost n b * ((s+2)^(n+1) / x^(n+1)) := by
  have hs := hx.trans_le h
  unfold cost
  rw [add_mul _ (∑ j ∈ Finset.range (n+1), ‖bin b j‖), Finset.sum_mul]
  apply le_add_of_nonneg_of_le (by positivity)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  rw [norm_mul, norm_pow, qeq hx, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    abs_of_pos (by positivity), ← div_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (pow_le_pow_right₀ (show 1 ≤ (s+2)/x from (le_div_iff₀ hx).mpr (by linarith))
    (Finset.mem_range.mp hj).le).trans'
  gcongr <;> linarith

lemma major {b x s : ℝ} {k : ℕ} (n : ℕ) (hb : -1/2 ≤ b) (hk : b ≤ k) (hx : 0 < x)
    (hs : 0 < s) :
    ‖kernel b x s - poly b (argW (-↑x)) (n+1) s‖ ≤
      env k (n+1) s * (cost n b / x^(n+1)) := by
  apply (mul_le_mul_of_nonneg_right (env_bound _ hb hk hs)
    (div_nonneg (cost_pos n b) (pow_nonneg hx.le (n+1)))).trans'
  rw [show ‖W b s‖ * (s+2)^(n+1) * (cost n b / x^(n+1)) =
    ‖W b s‖ * (cost n b * ((s+2)^(n+1)/x^(n+1))) by ring, kernel, poly]
  by_cases h : s ≤ x
  · rw [indicator_of_mem (mem_Iic.mpr h), ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (inner n hb hx hs h) (norm_nonneg _)
  rw [indicator_of_notMem (show s ∉ Iic x from h), zero_sub, norm_neg, norm_mul]
  exact mul_le_mul_of_nonneg_left (outer n hx (le_of_not_ge h)) (norm_nonneg _)

lemma meas (b x : ℝ) : Measurable (kernel b x) := by
  unfold kernel W folded q
  apply Measurable.indicator _ measurableSet_Iic
  fun_prop

def ratio (n : ℕ) (ν : ℝ) :=
  cost n (|ν|-1/2) / ‖Gamma (↑|ν|+1/2)‖

lemma cont_ratio (n : ℕ) : Continuous (ratio n) := by
  have hb (j : ℕ) : Continuous (fun ν : ℝ => bin (|ν|-1/2) j) := by
    induction j with
    | zero => simp [bin, continuous_const]
    | succ j ih =>
      simp only [bin]
      exact (ih.mul (by fun_prop)).div_const _
  have hg : Continuous (fun ν : ℝ => Gamma (↑|ν|+1/2)) := by
    refine continuous_iff_continuousAt.mpr fun ν => ?_
    exact ((Gamma_halfPlane (↑|ν|+1/2) (by simp; linarith [abs_nonneg ν])).2.1.continuousAt.comp
      (f := fun x : ℝ => (↑|x|:ℂ)+1/2) (by fun_prop))
  apply Continuous.div _ hg.norm (fun ν => norm_ne_zero_iff.mpr
    (Gamma_ne_zero_of_re_pos (by simp; linarith [abs_nonneg ν])))
  unfold cost
  fun_prop

def series (ν x : ℝ) (N : ℕ) :=
  ∑ j ∈ Finset.range N, (-1 : ℂ)^j * farA ν j / (x:ℂ)^j

lemma positive (ν : ℝ) {x : ℝ} {k : ℕ} (n : ℕ) (hk : |ν|-1/2 ≤ k) (hx : 0 < x) :
    ∃ r : ℂ, ‖r‖ ≤ (∫ s in Ioi (0:ℝ), env k (n+1) s) * ratio n ν / x^(n+1) ∧
      besselI ↑|ν| x = lead x * (series ν x (n+1) + r) := by
  let b := |ν|-1/2
  let g := Gamma (↑|ν|+1/2)
  let p := poly b (argW (-↑x)) (n+1)
  have hg : g ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith [abs_nonneg ν])
  have hb : -1/2 ≤ b := by unfold b; linarith [abs_nonneg ν]
  obtain ⟨hp,he⟩ := poly_int ν (-↑x) (n+1)
  have e : (∫ s in Ioi (0:ℝ), p s) = series ν x (n+1) * g := by
    apply he.trans
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [neg_pow, div_mul_eq_div_div, div_eq_mul_inv _ ((-1:ℂ)^j), ← inv_pow, inv_neg, inv_one]
    ring
  have hi := (env_int k (n+1)).mul_const (cost n b / x^(n+1))
  have H : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)),
      ‖kernel b x s - p s‖ ≤ env k (n+1) s * (cost n b / x^(n+1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using major n hb hk hx hs
  have hd : IntegrableOn (fun s => kernel b x s - p s) (Ioi 0) :=
    hi.mono' ((meas b x).aestronglyMeasurable.sub hp.aestronglyMeasurable) H
  have hf : IntegrableOn (kernel b x) (Ioi 0) := by
    change IntegrableOn (kernel b x - p) (Ioi 0) at hd
    exact sub_add_cancel (kernel b x) p ▸ hd.add (show IntegrableOn p (Ioi 0) from hp)
  refine ⟨(∫ s in Ioi (0:ℝ), kernel b x s - p s) / g, ?_, ?_⟩
  · rw [norm_div]
    apply (div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hi H) (norm_nonneg g)).trans
    rw [integral_mul_const, ratio]
    unfold b g
    exact le_of_eq (by ring)
  rw [formula _ (abs_nonneg ν) hx, integral_sub hf hp, e]
  change lead x * (_ / g) = _
  unfold b
  congr 1
  field_simp
  ring

lemma connection (μ : ℝ) {x : ℝ} (hx : 0 < x) :
    besselI (-↑μ) x = besselI μ x + (2/(π:ℂ))*orderSin μ*besselK μ x := by
  have h : kNum μ x = orderSin μ * besselK μ x := by
    by_cases e : orderSin μ = 0
    · rw [e, zero_mul]
      exact (vanish _ _ e (ofReal_mem_slitPlane.mpr hx)).2
    simp [besselK, orderQuot, e, mul_div_cancel₀ _ e]
  unfold kNum at h
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  linear_combination 2*h

lemma kscale {x : ℝ} (hx : 0 < x) :
    ((π:ℂ)/(2*↑x))^(1/2:ℂ) * exp (-↑x) =
      lead x * ↑π * ↑(Real.exp (-x))^2 := by
  have hsq : Real.sqrt (π/(2*x)) * Real.sqrt (2*π*x) = π := by
    rw [← Real.sqrt_mul (by positivity), show π/(2*x)*(2*π*x) = π^2 by field_simp,
      Real.sqrt_sq Real.pi_pos.le]
  have e : (↑(Real.sqrt (π/(2*x))):ℂ) = ((π:ℂ)/(2*↑x))^(1/2:ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by positivity)]
    push_cast
    rfl
  rw [← e, ← ofReal_neg, ← ofReal_exp, lead]
  norm_cast
  rw [Real.exp_neg]
  field_simp
  simpa only [mul_comm 2 π] using hsq

lemma correction (μ : ℝ) {x C : ℝ} (hx : 1 ≤ x) (hc : 0 < C) (N : ℕ)
    (h : ∃ r : ℂ, ‖r‖ ≤ C / ‖(x:ℂ)‖^1 ∧
      besselK μ x = ((π : ℂ) / (2*↑x)) ^ (1/2 : ℂ) * exp (-↑x) *
        ((∑ k ∈ Finset.range 1, (farA μ k : ℂ) / (x:ℂ)^k) + r)) :
    ∃ d : ℂ, ‖d‖ ≤ 2 * N.factorial * (1+C) / x^N ∧
      besselI (-↑μ) x = besselI μ x + lead x * d := by
  have hx' : 0 < x := by linarith
  obtain ⟨r,hr,he⟩ := h
  rw [Complex.norm_real, Real.norm_of_nonneg hx'.le, pow_one] at hr
  have hr' : ‖1+r‖ ≤ 1+C := (norm_add_le _ _).trans (by
    rw [norm_one]
    exact add_le_add le_rfl (hr.trans (div_le_self hc.le hx)))
  have hs : ‖orderSin μ‖ ≤ 1 := by
    rw [orderSin, ← ofReal_mul, ← ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  refine ⟨2 * orderSin μ * ↑(Real.exp (-x))^2 * (1+r), ?_, ?_⟩
  · have hd : Real.exp (-x)^2 ≤ N.factorial / x^N := by
      rw [sq]
      exact (mul_le_of_le_one_right (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by linarith))).trans (decay hx' N)
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_two]
    calc
      _ ≤ 2 * 1 * (N.factorial / x^N) * (1+C) := by gcongr
      _ = _ := by ring
  · rw [connection _ hx', he, kscale hx']
    simp [farA]
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp

end FarI

open FarI Far

theorem besselI_far : Specs.besselI_far := by
  intro a b N hN
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨k,hk⟩ := exists_nat_gt (|a|+|b|)
    obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      (cont_ratio n).continuousOn
    obtain ⟨C,R,hC,hR,hK⟩ := besselK_far 0 (|a|+|b|) (π/2) (by positivity)
      (by linarith [Real.pi_pos]) 1 le_rfl
    let E := ∫ s in Ioi (0:ℝ), env k (n+1) s
    let D : ℝ := 2 * (n+1).factorial * (1+C)
    have hD : 0 < D := by unfold D; positivity
    refine ⟨|E| * |B| + D, max 1 R, by positivity, by positivity, ?_⟩
    intro ν hν x hx
    have hx1 := (le_max_left _ _).trans hx
    have hxp : 0 < x := by linarith
    have hv : |ν| ≤ |a|+|b| := abs_le.mpr
      ⟨by linarith [hν.1, neg_le_abs a, abs_nonneg b],
       by linarith [hν.2, le_abs_self b, abs_nonneg a]⟩
    obtain ⟨r,hr,he⟩ := FarI.positive ν (k := k) n (by linarith) hxp
    have hr' : ‖r‖ ≤ |E| * |B| / x^(n+1) := by
      apply hr.trans
      apply div_le_div_of_nonneg_right _ (by positivity)
      have ht : |ratio n ν| ≤ |B| := (hB ν hν).trans (le_abs_self B)
      exact (le_abs_self (E * ratio n ν)).trans (by rw [abs_mul]; gcongr)
    rw [add_div]
    rcases le_total 0 ν with hv'|hv'
    · rw [abs_of_nonneg hv'] at he
      exact ⟨r, le_add_of_le_of_nonneg hr' (by positivity), he⟩
    have hh := hK |ν| ⟨abs_nonneg ν,hv⟩ x
      (by rw [Complex.norm_real, Real.norm_of_nonneg hxp.le]; exact (le_max_right _ _).trans hx)
      (by rw [arg_ofReal_of_nonneg hxp.le, abs_zero]; linarith [Real.pi_pos])
    obtain ⟨d,hd,hd'⟩ := correction _ hx1 hC (n+1) hh
    refine ⟨r+d, (norm_add_le _ _).trans (add_le_add hr' hd), ?_⟩
    rw [he, show -(↑|ν|:ℂ) = ν by rw [abs_of_nonpos hv', ofReal_neg, neg_neg]] at hd'
    exact hd'.trans (by rw [← mul_add, add_assoc]; rfl)

end JointExpansions.AN14
