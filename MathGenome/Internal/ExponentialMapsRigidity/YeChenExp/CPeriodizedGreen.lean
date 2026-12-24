import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPeriodizedGreen
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section

open Set Filter
open scoped ENNReal Topology BigOperators ComplexConjugate

namespace YeChenExp

open Specs.YeChenExp.CPeriodizedGreen

abbrev halfPlaneGreenTerm : halfPlaneGreenTerm_type :=
  Specs.YeChenExp.CPeriodizedGreen.halfPlaneGreenTerm

private theorem exp_neg_mem_disk {w : ℂ} (hw : 0 < w.re) :
    Complex.exp (-w) ∈ unitDisk := by
  change Complex.exp (-w) ∈ Metric.ball 0 1
  simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_exp, Complex.neg_re,
    Real.exp_lt_one_iff, neg_lt_zero] using hw

private theorem exp_sub_one_norm_sq (w : ℂ) :
    ‖Complex.exp w - 1‖ ^ 2 = 2 * Real.exp w.re * (Real.cosh w.re - Real.cos w.im) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one]
  simp only [map_one, mul_one, Complex.exp_re, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp [(Real.exp_pos w.re).ne']

private theorem cosh_sub_cos_pos {x θ : ℝ} (hl : -Real.pi < θ) (hr : θ ≤ Real.pi)
    (h : x ≠ 0 ∨ θ ≠ 0) : 0 < Real.cosh x - Real.cos θ := by
  rcases h with hx | hθ
  · exact sub_pos.mpr ((Real.cos_le_one θ).trans_lt (Real.one_lt_cosh.mpr hx))
  · have hc' : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) fun he =>
      hθ ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).mp he)
    exact sub_pos.mpr (hc'.trans_le (Real.one_le_cosh x))

private theorem disk_exp_norms (u t θ : ℝ) :
    let a := Complex.exp (-(u : ℂ))
    let z := Complex.exp (-(⟨t, θ⟩ : ℂ))
    ‖z - a‖ ^ 2 = 2 * Real.exp (-(t + u)) * (Real.cosh (t - u) - Real.cos θ) ∧
    ‖1 - star a * z‖ ^ 2 =
      2 * Real.exp (-(t + u)) * (Real.cosh (t + u) - Real.cos θ) := by
  dsimp only
  let w : ℂ := ⟨t, θ⟩
  change ‖Complex.exp (-w) - Complex.exp (-(u : ℂ))‖ ^ 2 = _ ∧ _
  have he : Complex.exp (-w) - Complex.exp (-(u : ℂ)) =
      Complex.exp (-(u : ℂ)) * (Complex.exp ((u : ℂ) - w) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    ring
  constructor
  · rw [he, norm_mul, mul_pow, exp_sub_one_norm_sq]
    simp only [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_im, zero_sub, Real.cos_neg, w]
    rw [show u - t = -(t - u) by ring, Real.cosh_neg]
    calc
      _ = 2 * (Real.exp (-u) * Real.exp (-u) * Real.exp (-(t - u))) *
          (Real.cosh (t - u) - Real.cos θ) := by ring
      _ = _ := by rw [← Real.exp_add, ← Real.exp_add, show -u + -u + -(t - u) = -(t + u) by ring]
  · have ha : star (Complex.exp (-(u : ℂ))) = Complex.exp (-(u : ℂ)) := by
      change conj (Complex.exp (-(u : ℂ))) = _
      rw [← Complex.exp_conj]
      simp
    rw [ha, ← Complex.exp_add, ← norm_neg, neg_sub, exp_sub_one_norm_sq]
    simp [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
      Real.cosh_neg, Real.cos_neg, ← neg_add_rev, add_comm]

theorem diskGreen_cosh : diskGreen_cosh_type := by
  intro u t θ hu ht hl hr hoff
  have hn := cosh_sub_cos_pos (x := t + u) hl hr (Or.inl (by linarith))
  have hd := cosh_sub_cos_pos (x := t - u) hl hr (hoff.imp_left sub_ne_zero.mpr)
  let a := Complex.exp (-(u : ℂ))
  let z := Complex.exp (-(⟨t, θ⟩ : ℂ))
  have ha : a ∈ unitDisk := exp_neg_mem_disk (by simpa)
  have hz : z ∈ unitDisk := exp_neg_mem_disk ht
  change Specs.YeChenExp.Green.planeGreen Specs.YeChenExp.Base.unitDisk a z = _
  rw [planeGreen_unitDisk ha hz]
  obtain ⟨h₁, h₂⟩ := disk_exp_norms u t θ
  have he : ‖(z - a) / (1 - star a * z)‖ ^ 2 =
      (Real.cosh (t - u) - Real.cos θ) / (Real.cosh (t + u) - Real.cos θ) := by
    rw [norm_div, div_pow, h₁, h₂, mul_div_mul_left _ _ (by positivity)]
  have hlog := Real.log_div hd.ne' hn.ne'
  rw [← he, Real.log_pow] at hlog
  rw [Real.log_div hn.ne' hd.ne']
  change (2 : ℝ) * Real.log ‖(z - a) / (1 - star a * z)‖ = _ at hlog
  linarith only [hlog]

theorem diskGreen_periodization_pole : diskGreen_periodization_pole_type := by
  intro u hu
  refine ⟨planeGreenExtended_pole (exp_neg_mem_disk (by simpa)), ?_⟩
  apply top_unique
  calc
    ⊤ = halfPlaneGreenTerm u u 0 0 := by
      simp [halfPlaneGreenTerm, Specs.YeChenExp.CPeriodizedGreen.halfPlaneGreenTerm]
    _ ≤ ∑' j : ℤ, halfPlaneGreenTerm u u 0 j := ENNReal.le_tsum _

private def latticeSq (x θ : ℝ) (j : ℤ) : ℝ :=
  x ^ 2 + (θ + 2 * Real.pi * (j : ℝ)) ^ 2

private theorem lattice_im_abs_le {θ : ℝ} (hl : -Real.pi < θ) (hr : θ ≤ Real.pi)
    {j : ℤ} (hj : j ≠ 0) :
    Real.pi * |(j : ℝ)| ≤ |θ + 2 * Real.pi * (j : ℝ)| := by
  have hj' : 1 ≤ |(j : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show 1 ≤ |j| by rcases le_total 0 j with h | h <;> simp [abs_of_nonneg, abs_of_nonpos, h] <;> omega)
  have hθ : |θ| ≤ Real.pi := abs_le.mpr ⟨hl.le, hr⟩
  have htri := abs_sub (θ + 2 * Real.pi * (j : ℝ)) θ
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at htri
  nlinarith [mul_le_mul_of_nonneg_left hj' Real.pi_pos.le]

private theorem latticeSq_pos {x θ : ℝ} (hl : -Real.pi < θ) (hr : θ ≤ Real.pi)
    (h : x ≠ 0 ∨ θ ≠ 0) (j : ℤ) : 0 < latticeSq x θ j := by
  by_cases hj : j = 0
  · subst j
    simp only [latticeSq, Int.cast_zero, mul_zero, add_zero]
    rcases h with hx | hθ
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hθ)
  · have hpos : 0 < Real.pi * |(j : ℝ)| :=
      mul_pos Real.pi_pos (abs_pos.mpr (by exact_mod_cast hj))
    have hab := hpos.trans_le (lattice_im_abs_le hl hr hj)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (abs_pos.mp hab))

private theorem logTerm_nonneg {u t d : ℝ} (hu : 0 < u) (ht : 0 < t) (hd : 0 ≤ d) :
    0 ≤ Real.log (1 + 4 * u * t / d) / 2 :=
  div_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by norm_num)

private theorem halfPlaneGreenTerm_toReal {u t θ : ℝ} (hu : 0 < u) (ht : 0 < t)
    {j : ℤ} (hd : 0 < latticeSq (t - u) θ j) :
    (halfPlaneGreenTerm u t θ j).toReal =
      Real.log (1 + 4 * u * t / latticeSq (t - u) θ j) / 2 := by
  change (if latticeSq (t - u) θ j = 0 then ⊤ else
    ENNReal.ofReal (Real.log (1 + 4 * u * t / latticeSq (t - u) θ j) / 2)).toReal = _
  rw [ite_eq_right hd.ne', ENNReal.toReal_ofReal (logTerm_nonneg hu ht hd.le)]

private theorem halfPlaneGreenTerm_bound {u t θ B : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hBu : u < B) (hBt : t < B) (hl : -Real.pi < θ) (hr : θ ≤ Real.pi)
    {j : ℤ} (hj : j ≠ 0) :
    ‖(halfPlaneGreenTerm u t θ j).toReal‖ ≤
      (2 * B ^ 2 / Real.pi ^ 2) * (1 / (j : ℝ) ^ 2) := by
  have hab := lattice_im_abs_le hl hr hj
  have hj' : 0 < Real.pi * |(j : ℝ)| :=
    mul_pos Real.pi_pos (abs_pos.mpr (by exact_mod_cast hj))
  have hd : Real.pi ^ 2 * (j : ℝ) ^ 2 ≤ latticeSq (t - u) θ j := by
    have hsq := pow_le_pow_left₀ hj'.le hab 2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    exact hsq.trans (le_add_of_nonneg_left (sq_nonneg _))
  have hden : 0 < Real.pi ^ 2 * (j : ℝ) ^ 2 :=
    mul_pos (sq_pos_of_ne_zero Real.pi_ne_zero) (sq_pos_of_ne_zero (by exact_mod_cast hj))
  have hd' := hden.trans_le hd
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, halfPlaneGreenTerm_toReal hu ht hd']
  have hlog := Real.log_le_sub_one_of_pos (x := 1 + 4 * u * t / latticeSq (t - u) θ j)
    (by positivity)
  calc
    _ ≤ 2 * u * t / latticeSq (t - u) θ j := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      convert hlog using 1
      ring
    _ ≤ (2 * B ^ 2) / (Real.pi ^ 2 * (j : ℝ) ^ 2) := by
      exact (div_le_div_of_nonneg_left (by positivity) hden hd).trans
        (div_le_div_of_nonneg_right
          (by nlinarith [mul_le_mul hBu.le hBt.le ht.le (hu.trans hBu).le]) hden.le)
    _ = _ := by ring

private def boundedStrip (B : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2.1 ∧ -Real.pi < p.2.2 ∧ p.2.2 ≤ Real.pi ∧
    p.1 < B ∧ p.2.1 < B}

private theorem halfPlaneGreenTerm_uniform (B : ℝ) :
    HasSumUniformlyOn
      (fun (j : ℤ) (p : ℝ × ℝ × ℝ) => ‖(halfPlaneGreenTerm p.1 p.2.1 p.2.2 j).toReal‖)
      (fun p => ∑' j : ℤ, ‖(halfPlaneGreenTerm p.1 p.2.1 p.2.2 j).toReal‖)
      (boundedStrip B) := by
  apply hasSumUniformlyOn_iff_tendstoUniformlyOn.mpr
  apply tendstoUniformlyOn_tsum_of_cofinite_eventually
    ((Real.summable_one_div_int_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left
      (2 * B ^ 2 / Real.pi ^ 2))
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with j hj p hp
  rcases hp with ⟨hu, ht, hl, hr, hBu, hBt⟩
  simpa only [norm_norm] using halfPlaneGreenTerm_bound hu ht hBu hBt hl hr hj

private theorem halfPlaneGreenTerm_summable {u t θ : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hl : -Real.pi < θ) (hr : θ ≤ Real.pi) :
    Summable fun j : ℤ => (halfPlaneGreenTerm u t θ j).toReal := by
  have h : (u, t, θ) ∈ boundedStrip (max u t + 1) :=
    ⟨hu, ht, hl, hr, by linarith [le_max_left u t], by linarith [le_max_right u t]⟩
  simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using
    ((halfPlaneGreenTerm_uniform (max u t + 1)).hasSum h).summable

private def eulerStep (k : ℕ) : ℝ := 2 * Real.pi * ((k : ℝ) + 1)

private theorem eulerStep_pos (k : ℕ) : 0 < eulerStep k := by
  unfold eulerStep
  positivity

private def sinhFactor (s : ℂ) (k : ℕ) : ℂ :=
  1 + s ^ 2 / (eulerStep k : ℂ) ^ 2

private def sinhPartial (s : ℂ) (n : ℕ) : ℂ :=
  s * ∏ k ∈ Finset.range n, sinhFactor s k

-- The hyperbolic Euler product (DLMF 4.36.1), scaled to the period 2π.
private theorem tendsto_sinhPartial (s : ℂ) :
    Tendsto (sinhPartial s) atTop (𝓝 (2 * Complex.sinh (s / 2))) := by
  let z := (s / (2 * (Real.pi : ℂ))) * Complex.I
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hz : (Real.pi : ℂ) * z = (s / 2) * Complex.I := by
    dsimp [z]
    field_simp
  have hf (k : ℕ) : 1 - z ^ 2 / ((k : ℂ) + 1) ^ 2 = sinhFactor s k := by
    unfold sinhFactor eulerStep
    simp only [z, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, mul_pow, Complex.I_sq, mul_neg, mul_one]
    have hk : (k : ℂ) + 1 ≠ 0 := by
      exact_mod_cast (show (k : ℝ) + 1 ≠ 0 by positivity)
    field_simp
    ring
  have he := (Complex.tendsto_euler_sin_prod z).const_mul (-2 * Complex.I)
  rw [hz, Complex.sin_mul_I] at he
  simp_rw [hf] at he
  convert he using 1
  · ext n
    unfold sinhPartial
    calc
      _ = (-2 * Complex.I * (s / 2 * Complex.I)) *
          ∏ k ∈ Finset.range n, sinhFactor s k := by
        rw [show -2 * Complex.I * (s / 2 * Complex.I) = s by
          calc
            _ = -s * Complex.I ^ 2 := by ring
            _ = _ := by rw [Complex.I_sq]; ring]
      _ = _ := by ring
  · congr 1
    calc
      _ = -(2 * Complex.sinh (s / 2)) * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
      _ = _ := by ring

private theorem sinh_norm_sq (w : ℂ) :
    ‖2 * Complex.sinh (w / 2)‖ ^ 2 = 2 * (Real.cosh w.re - Real.cos w.im) := by
  have h : 2 * Complex.sinh (w / 2) = Complex.exp (-(w / 2)) * (Complex.exp w - 1) := by
    rw [Complex.two_sinh, mul_sub, mul_one, ← Complex.exp_add, show -(w / 2) + w = w / 2 by ring]
  rw [h, norm_mul, mul_pow, Complex.norm_exp, exp_sub_one_norm_sq]
  simp only [Complex.neg_re, Complex.div_ofNat_re]
  rw [show Real.exp (-(w.re / 2)) ^ 2 = Real.exp (-w.re) by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring, Real.exp_neg]
  field_simp

private theorem sinhFactor_norm_sq (x θ : ℝ) (k : ℕ) :
    ‖sinhFactor ⟨x, θ⟩ k‖ ^ 2 =
      latticeSq x θ ((k : ℤ) + 1) * latticeSq x θ (-((k : ℤ) + 1)) /
        eulerStep k ^ 4 := by
  let s : ℂ := ⟨x, θ⟩
  let a : ℂ := (eulerStep k : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (eulerStep_pos k).ne'
  have h : sinhFactor s k = (s + a * Complex.I) * (s - a * Complex.I) / a ^ 2 := by
    unfold sinhFactor
    change 1 + s ^ 2 / a ^ 2 = _
    field_simp
    linear_combination a ^ 2 * Complex.I_sq
  change ‖sinhFactor s k‖ ^ 2 = _
  rw [h, norm_div, norm_mul, div_pow, mul_pow, norm_pow, ← pow_mul,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  rw [show ‖a‖ = eulerStep k by
    exact (Complex.norm_real _).trans (Real.norm_of_nonneg (eulerStep_pos k).le)]
  congr 1
  simp [s, a, latticeSq, eulerStep, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  ring

private theorem sinhPartial_log (x θ : ℝ) (h : ∀ j, 0 < latticeSq x θ j) (n : ℕ) :
    Real.log (‖sinhPartial ⟨x, θ⟩ n‖ ^ 2) =
      Real.log (latticeSq x θ 0) +
        ∑ k ∈ Finset.range n,
          (Real.log (latticeSq x θ ((k : ℤ) + 1)) +
            Real.log (latticeSq x θ (-((k : ℤ) + 1))) - Real.log (eulerStep k ^ 4)) := by
  have hz : ‖(⟨x, θ⟩ : ℂ)‖ ^ 2 = latticeSq x θ 0 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, latticeSq, pow_two]
  have hpos (k : ℕ) : 0 < ‖sinhFactor ⟨x, θ⟩ k‖ ^ 2 := by
    rw [sinhFactor_norm_sq]
    positivity [h ((k : ℤ) + 1), h (-((k : ℤ) + 1)), eulerStep_pos k]
  rw [sinhPartial, norm_mul, norm_prod, mul_pow, hz, ← Finset.prod_pow,
    Real.log_mul (h 0).ne' (Finset.prod_ne_zero_iff.mpr fun k _ => (hpos k).ne'),
    Real.log_prod (fun k _ => (hpos k).ne')]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [sinhFactor_norm_sq,
      Real.log_div (mul_pos (h _) (h _)).ne' (pow_pos (eulerStep_pos k) _).ne',
      Real.log_mul (h _).ne' (h _).ne']

private theorem halfPlaneGreenTerm_log_sub {u t θ : ℝ} (hu : 0 < u) (ht : 0 < t)
    {j : ℤ} (hp : 0 < latticeSq (t + u) θ j) (hm : 0 < latticeSq (t - u) θ j) :
    (halfPlaneGreenTerm u t θ j).toReal =
      (Real.log (latticeSq (t + u) θ j) - Real.log (latticeSq (t - u) θ j)) / 2 := by
  rw [halfPlaneGreenTerm_toReal hu ht hm, ← Real.log_div hp.ne' hm.ne']
  congr 2
  field_simp [hm.ne']
  unfold latticeSq
  ring

private theorem tendsto_sinhPartial_log (x θ : ℝ) (h : 0 < Real.cosh x - Real.cos θ) :
    Tendsto (fun n => Real.log (‖sinhPartial ⟨x, θ⟩ n‖ ^ 2)) atTop
      (𝓝 (Real.log (2 * (Real.cosh x - Real.cos θ)))) := by
  have ht := ((tendsto_sinhPartial ⟨x, θ⟩).norm).pow 2
  rw [sinh_norm_sq] at ht
  exact (Real.continuousAt_log (by positivity : (2 * (Real.cosh x - Real.cos θ)) ≠ 0)).tendsto.comp ht

private theorem diskGreen_tsum {u t θ : ℝ} (hu : 0 < u) (ht : 0 < t)
    (hl : -Real.pi < θ) (hr : θ ≤ Real.pi) (hoff : t ≠ u ∨ θ ≠ 0) :
    (∑' j : ℤ, (halfPlaneGreenTerm u t θ j).toReal) =
      Specs.YeChenExp.Green.planeGreen Specs.YeChenExp.Base.unitDisk (Complex.exp (-(u : ℂ)))
        (Complex.exp (-(⟨t, θ⟩ : ℂ))) := by
  let f : ℤ → ℝ := fun j => (halfPlaneGreenTerm u t θ j).toReal
  have hp' : t + u ≠ 0 := by linarith
  have hp := latticeSq_pos hl hr (Or.inl hp')
  have hm := latticeSq_pos hl hr (hoff.imp_left sub_ne_zero.mpr)
  have hpos := cosh_sub_cos_pos hl hr (Or.inl hp')
  have hneg := cosh_sub_cos_pos hl hr (hoff.imp_left sub_ne_zero.mpr)
  have h := halfPlaneGreenTerm_summable hu ht hl hr (θ := θ)
  have hs₁ : Summable (fun k : ℕ => f ((k : ℤ) + 1)) :=
    h.comp_injective ((add_left_injective 1).comp Nat.cast_injective)
  have hs₂ : Summable (fun k : ℕ => f (-((k : ℤ) + 1))) :=
    h.comp_injective (neg_injective.comp ((add_left_injective 1).comp Nat.cast_injective))
  have hs := (hs₁.hasSum.tendsto_sum_nat.const_add (f 0)).add hs₂.hasSum.tendsto_sum_nat
  rw [show f 0 + (∑' k : ℕ, f ((k : ℤ) + 1)) + (∑' k : ℕ, f (-((k : ℤ) + 1))) =
      ∑' j, f j by rw [tsum_of_add_one_of_neg_add_one hs₁ hs₂, add_comm (f 0)]] at hs
  have he := ((tendsto_sinhPartial_log (t + u) θ hpos).sub
    (tendsto_sinhPartial_log (t - u) θ hneg)).div_const 2
  rw [diskGreen_cosh hu ht hl hr hoff]
  apply tendsto_nhds_unique hs
  have hlimit :
      (Real.log (2 * (Real.cosh (t + u) - Real.cos θ)) -
        Real.log (2 * (Real.cosh (t - u) - Real.cos θ))) / 2 =
      Real.log ((Real.cosh (t + u) - Real.cos θ) /
        (Real.cosh (t - u) - Real.cos θ)) / 2 := by
    rw [Real.log_div hpos.ne' hneg.ne', Real.log_mul two_ne_zero hpos.ne',
      Real.log_mul two_ne_zero hneg.ne']
    ring
  rw [← hlimit]
  refine he.congr fun n => ?_
  rw [sinhPartial_log (t + u) θ hp, sinhPartial_log (t - u) θ hm]
  simp only [f, fun j => halfPlaneGreenTerm_log_sub hu ht (hp j) (hm j)]
  have halg (a b c d : ℝ) : (a + b - (c + d)) / 2 = (a - c) / 2 + (b - d) / 2 := by ring
  rw [halg, ← Finset.sum_sub_distrib, add_assoc, ← Finset.sum_add_distrib]
  have heq :
      (∑ k ∈ Finset.range n,
        ((Real.log (latticeSq (t + u) θ ((k : ℤ) + 1)) -
          Real.log (latticeSq (t - u) θ ((k : ℤ) + 1))) / 2 +
        (Real.log (latticeSq (t + u) θ (-((k : ℤ) + 1))) -
          Real.log (latticeSq (t - u) θ (-((k : ℤ) + 1)))) / 2)) =
      (∑ k ∈ Finset.range n,
        ((Real.log (latticeSq (t + u) θ ((k : ℤ) + 1)) +
          Real.log (latticeSq (t + u) θ (-((k : ℤ) + 1))) - Real.log (eulerStep k ^ 4)) -
        (Real.log (latticeSq (t - u) θ ((k : ℤ) + 1)) +
          Real.log (latticeSq (t - u) θ (-((k : ℤ) + 1))) - Real.log (eulerStep k ^ 4)))) / 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [heq]

theorem diskGreen_periodization : diskGreen_periodization_type := by
  intro u t θ hu ht hl hr
  by_cases hoff : t ≠ u ∨ θ ≠ 0
  · have hd := cosh_sub_cos_pos hl hr (hoff.imp_left sub_ne_zero.mpr)
    have hz : Complex.exp (-(⟨t, θ⟩ : ℂ)) ≠ Complex.exp (-(u : ℂ)) := by
      intro he
      have h := (disk_exp_norms u t θ).1
      rw [he, sub_self, norm_zero, zero_pow (by decide)] at h
      exact (show 0 < 2 * Real.exp (-(t + u)) *
        (Real.cosh (t - u) - Real.cos θ) by positivity).ne h
    rw [planeGreenExtended_of_ne hz, ← diskGreen_tsum hu ht hl hr hoff,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg)
        (halfPlaneGreenTerm_summable hu ht hl hr)]
    apply tsum_congr
    intro j
    apply ENNReal.ofReal_toReal
    change (if latticeSq (t - u) θ j = 0 then ⊤ else ENNReal.ofReal _) ≠ ⊤
    rw [ite_eq_right (latticeSq_pos hl hr (hoff.imp_left sub_ne_zero.mpr) j).ne']
    exact ENNReal.ofReal_ne_top
  · push Not at hoff
    obtain ⟨ht', hθ'⟩ := hoff
    subst t
    subst θ
    change Specs.YeChenExp.Green.planeGreenExtended Specs.YeChenExp.Base.unitDisk
      (Complex.exp (-(u : ℂ))) (Complex.exp (-(u : ℂ))) = _
    exact (diskGreen_periodization_pole hu).1.trans (diskGreen_periodization_pole hu).2.symm

theorem diskGreen_periodization_locally_absolute : diskGreen_periodization_locally_absolute_type := by
  intro entourage he p hp
  rcases hp with ⟨hu, ht, hl, hr, hoff⟩
  let B := max p.1 p.2.1 + 1
  have h₁ : IsOpen {q : ℝ × ℝ × ℝ | q.1 < B ∧ q.2.1 < B} :=
    (isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)
  have h₂ : p ∈ {q : ℝ × ℝ × ℝ | q.1 < B ∧ q.2.1 < B} :=
    ⟨by dsimp [B]; linarith [le_max_left p.1 p.2.1],
     by dsimp [B]; linarith [le_max_right p.1 p.2.1]⟩
  refine ⟨_, inter_mem_nhdsWithin _ (h₁.mem_nhds h₂), ?_⟩
  filter_upwards [(halfPlaneGreenTerm_uniform B).tendstoUniformlyOn entourage he] with n hn q hq
  rcases hq with ⟨⟨hqu, hqt, hql, hqr, hqoff⟩, hqB₁, hqB₂⟩
  have hqstrip : q ∈ boundedStrip B := ⟨hqu, hqt, hql, hqr, hqB₁, hqB₂⟩
  simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg,
    diskGreen_tsum hqu hqt hql hqr hqoff] using hn q hqstrip

open private halfPlane_affine_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private pair_symm from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk

theorem halfPlaneGreenTerm_eq_green : halfPlaneGreenTerm_eq_green_type := by
  intro u t θ hu ht j
  let H : Set ℂ := {w | 0 < w.re}
  let w : ℂ := ⟨t, θ + 2 * Real.pi * (j : ℝ)⟩
  have hU : (u : ℂ) ∈ H := by simpa [H]
  have hw : w ∈ H := ht
  have ho : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hv : Convex ℝ H := convex_halfSpace_re_gt 0
  have hc := hv.isPreconnected.connectedComponentIn hU
  have hs : IsSimplyConnected H := by
    let : ContractibleSpace H := hv.contractibleSpace ⟨(u : ℂ), hU⟩
    exact inferInstanceAs (SimplyConnectedSpace H)
  have hp : H ≠ univ := fun he => (show (0 : ℂ) ∉ H by simp [H]) (he.symm ▸ mem_univ _)
  change halfPlaneGreenTerm u t θ j = Specs.YeChenExp.Green.planeGreenExtended H (u : ℂ) w
  let d := latticeSq (t - u) θ j
  have hd : ‖w - (u : ℂ)‖ ^ 2 = d := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, latticeSq, pow_two, w, d]
  by_cases he : w = (u : ℂ)
  · have hd0 : d = 0 := by simpa [he] using hd.symm
    rw [he]
    change (if d = 0 then ⊤ else ENNReal.ofReal _) = _
    rw [ite_eq_left hd0, planeGreenExtended_pole hU]
  · have hd' : 0 < d := hd ▸ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr he)) 2
    let A : ℂ → ℂ := fun z => (z - (⟨0, 0⟩ : ℂ)) * Complex.I / (u : ℂ)
    let F : ℂ → ℂ := fun z => (⟨0, 0⟩ : ℂ) - (u : ℂ) * Complex.I * z
    have hA : D12Complex.BiholomorphicPair D12Complex.upperHalfPlane H F A := by
      have hset : {z : ℂ | 0 < (z.re - 0) / u} = H := by
        ext z
        exact (show 0 < (z.re - 0) / u ↔ 0 < z.re by
          rw [div_pos_iff_of_pos_right hu, sub_zero])
      rw [← hset]
      exact halfPlane_affine_pair (h := 0) (b := 0) hu.ne'
    have hC : D12Complex.BiholomorphicPair unitDisk D12Complex.upperHalfPlane
        D12Complex.cayleyInverse D12Complex.cayley := by
      change D12Complex.BiholomorphicPair (Metric.ball (0 : ℂ) 1) D12Complex.upperHalfPlane
        D12Complex.cayleyInverse D12Complex.cayley
      simpa only [D12Complex.HalfplaneAutomorphisms.unitDisk_eq_ball] using
        pair_symm D12Complex.ElementaryMaps.cayley_biholomorphicPair
    have hP := D12Complex.HalfplaneAutomorphisms.pair_comp hC hA
    have hzero : (F ∘ D12Complex.cayleyInverse) 0 = (u : ℂ) := by
      simp [F, D12Complex.cayleyInverse, show (⟨0, 0⟩ : ℂ) = 0 by rfl,
        mul_assoc, Complex.I_mul_I]
    have hgreen :=
      planeGreenExtended_eq_riemann (isRiemannComponent_of_domain ho hs hp hU)
        (by rwa [hc]) hzero (hc.symm ▸ hw) he
    change _ = Specs.YeChenExp.Geometry.green H (u : ℂ) w
    rw [hgreen]
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hratio : (D12Complex.cayley ∘ A) w = (w - (u : ℂ)) / (w + (u : ℂ)) := by
      simp only [Function.comp_apply, D12Complex.cayley, A,
        show (⟨0, 0⟩ : ℂ) = 0 by rfl, sub_zero]
      have huI : Complex.I / (u : ℂ) ≠ 0 := div_ne_zero Complex.I_ne_zero hu'
      have h₁ : w * Complex.I / (u : ℂ) - Complex.I = (w - (u : ℂ)) * (Complex.I / (u : ℂ)) := by
        field_simp
      have h₂ : w * Complex.I / (u : ℂ) + Complex.I = (w + (u : ℂ)) * (Complex.I / (u : ℂ)) := by
        field_simp
      rw [h₁, h₂, mul_div_mul_right _ _ huI]
    have hplus : ‖w + (u : ℂ)‖ ^ 2 = d + 4 * u * t := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, Complex.add_re, Complex.add_im, latticeSq, w, d]
      ring
    have hq : ‖(w - (u : ℂ)) / (w + (u : ℂ))‖ ^ 2 = (1 + 4 * u * t / d)⁻¹ := by
      rw [norm_div, div_pow, hd, hplus]
      field_simp
    have hlog : Real.log (1 + 4 * u * t / d) / 2 =
        -Real.log ‖(w - (u : ℂ)) / (w + (u : ℂ))‖ := by
      have hh := congrArg Real.log hq
      rw [Real.log_pow, Real.log_inv] at hh
      change (2 : ℝ) * Real.log ‖(w - (u : ℂ)) / (w + (u : ℂ))‖ = _ at hh
      linarith only [hh]
    rw [hratio]
    change (if d = 0 then ⊤ else ENNReal.ofReal (Real.log (1 + 4 * u * t / d) / 2)) = _
    rw [ite_eq_right hd'.ne', hlog]

end YeChenExp
