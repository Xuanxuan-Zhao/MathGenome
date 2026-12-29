import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.AiryLocation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C03_AIRY
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate Real
namespace JointExpansions.AN14
open JointExpansions.AN15.Airy
open private ray_properties from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryIntegral

private lemma rays :
    uPlus.re = 1/2 ∧ uMinus.re = 1/2 ∧
    uPlus.im = Real.sqrt 3 / 2 ∧ uMinus.im = -(Real.sqrt 3 / 2) := by
  unfold uPlus uMinus
  rw [show I * (π : ℂ) / 3 = ((π / 3 : ℝ) : ℂ) * I by push_cast; ring,
      show -I * (π : ℂ) / 3 = ((-(π / 3) : ℝ) : ℂ) * I by push_cast; ring]
  simp only [Real.cos_neg, Real.sin_neg, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, Real.cos_pi_div_three, Real.sin_pi_div_three]
  trivial

private lemma ray_decay (u : ℂ) (hu : u = uPlus ∨ u = uMinus) (k : ℕ) (z : ℂ) :
    Tendsto (fun t : ℝ => ∫ r in Ioi (0 : ℝ), rayMoment u k (z+t) r) atTop (𝓝 0) := by
  have ur : u.re = 1/2 := hu.elim (fun h => h ▸ rays.1) (fun h => h ▸ rays.2.1)
  have eq (t r : ℝ) :
      ‖rayMoment u k (z+t) r‖ = ‖rayMoment u k z r‖ * Real.exp (-(t*(r/2))) := by
    unfold rayMoment kernel
    rw [show ((r : ℂ) * u)^3 / 3 - (z+t)*(r*u) =
      ((r : ℂ)*u)^3 / 3 - z*(r*u) + -(↑t*(↑r*u)) by ring, exp_add, ← mul_assoc,
      norm_mul, norm_exp]
    simp [ur, div_eq_mul_inv]
  simpa using (tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ))) (l := (atTop : Filter ℝ))
    (F := fun t => rayMoment u k (z+t)) (f := fun _ => (0 : ℂ))
    (fun r => ‖rayMoment u k z r‖)
    (Eventually.of_forall fun t => (rayMoment_integrable u hu k (z+t)).aestronglyMeasurable)
    (by
      filter_upwards [eventually_ge_atTop 0] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      change 0 < r at hr
      rw [eq]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
        exact neg_nonpos.mpr (by positivity))))
    (rayMoment_integrable u hu k z).norm
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      change 0 < r at hr
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simp only [eq]
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const (show 0 < r/2 by positivity)))).const_mul
          ‖rayMoment u k z r‖))

private lemma decay (k : ℕ) (z : ℂ) :
    Tendsto (fun t : ℝ => iteratedDeriv k Ai (z+t)) atTop (𝓝 0) := by
  simp only [iteratedDeriv_Ai, contourMoment, integral_sub
    (rayMoment_integrable uPlus (.inl rfl) k _) (rayMoment_integrable uMinus (.inr rfl) k _)]
  simpa using ((ray_decay uPlus (.inl rfl) k z).sub
    (ray_decay uMinus (.inr rfl) k z)).div_const (2 * π * I)

private lemma separate (z : ℂ) :
    (Ai z = 0 → deriv Ai z ≠ 0) ∧ (Bi z = 0 → deriv Bi z ≠ 0) := by
  have h := asymptotics.2.2 z
  have hn : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  constructor <;> intro h₁ h₂ <;> simp [h₁, h₂] at h <;> exact hn h.symm

private def energy (f : ℂ → ℂ) (z : ℂ) (c t : ℝ) :=
  (reCLM + c • imCLM) (deriv f (z+t) * conj (f (z+t)))

private lemma increasing (f : ℂ → ℂ) (hf : Differentiable ℂ f)
    (ode : ∀ w, deriv (deriv f) w = w * f w)
    (hn : ∀ w, f w = 0 → deriv f w ≠ 0)
    (z : ℂ) (c : ℝ) (hc : 0 ≤ z.re + c*z.im) :
    StrictMonoOn (energy f z c) (Ici 0) := by
  have shift (g : ℂ → ℂ) (hg : Differentiable ℂ g) (t : ℝ) :
      HasDerivAt (fun s : ℝ => g (z+s)) (deriv g (z+t)) t := by
    have a := (hg (z+t)).hasDerivAt.comp (t : ℂ) ((hasDerivAt_id' (t : ℂ)).const_add z)
    simpa using a.comp_ofReal
  have d (t : ℝ) : HasDerivAt (energy f z c)
      ((z.re + c*z.im + t) * normSq (f (z+t)) + normSq (deriv f (z+t))) t := by
    have a : HasDerivAt (fun s : ℝ => conj (f (z+s))) (conj (deriv f (z+t))) t :=
      conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (shift f hf t)
    have b := (shift (deriv f) hf.deriv t).mul a
    rw [ode, mul_assoc, mul_conj, mul_conj] at b
    have q := (reCLM + c • imCLM).hasFDerivAt.comp_hasDerivAt t b
    convert q using 1
    · rfl
    simp
    ring
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (fun t _ => (d t).continuousAt.continuousWithinAt)
  intro t ht
  rw [interior_Ici, mem_Ioi] at ht
  rw [(d t).deriv]
  by_cases h : f (z+t) = 0
  · simpa [h] using normSq_pos.mpr (hn _ h)
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (normSq_pos.mpr h)) (normSq_nonneg _)

private lemma location (z : ℂ) (hz : Ai z = 0 ∨ deriv Ai z = 0) :
    z.im = 0 ∧ z.re < 0 := by
  have neg (c : ℝ) : z.re + c*z.im < 0 := by
    by_contra! hc
    have h := increasing Ai differentiable_Ai Ai_ode (fun w => (separate w).1) z c hc
    have a : Tendsto (fun t : ℝ => Ai (z+t)) atTop (𝓝 0) := by simpa using decay 0 z
    have b : Tendsto (fun t : ℝ => deriv Ai (z+t)) atTop (𝓝 0) := by simpa using decay 1 z
    have l : Tendsto (energy Ai z c) atTop (𝓝 0) := by
      have p := (reCLM + c • imCLM).continuous.continuousAt.tendsto.comp
        (b.mul (conjCLE.continuous.continuousAt.tendsto.comp a))
      unfold energy
      simpa [Function.comp_def] using p
    have e : energy Ai z c 0 = 0 := by rcases hz with hz | hz <;> simp [energy, hz]
    have hp := h (show (0 : ℝ) ∈ Ici 0 by simp) (show (1 : ℝ) ∈ Ici 0 by simp) zero_lt_one
    rw [e] at hp
    exact hp.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds l (by
      filter_upwards [eventually_ge_atTop 1] with t ht
      exact h.monotoneOn (by simp) (by exact zero_le_one.trans ht) ht))
  refine ⟨?_, by simpa using neg 0⟩
  by_contra hi
  have a := neg (-z.re / z.im)
  rw [div_mul_cancel₀ _ hi] at a
  linarith

open private rotations om_exp P M₀ from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS

private lemma initial :
    Bi 0 = (Real.sqrt 3 : ℂ) * Ai 0 ∧
    deriv Bi 0 = -(Real.sqrt 3 : ℂ) * deriv Ai 0 := by
  have s : M₀ + P = (Real.sqrt 3 : ℂ) := by
    unfold M₀ P
    rw [show -I * (π : ℂ) / 6 = ((-(π / 6) : ℝ) : ℂ) * I by push_cast; ring,
        show I * (π : ℂ) / 6 = ((π / 6 : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext <;> simp only [add_re, add_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, ofReal_re, ofReal_im] <;> ring
  have p : P * omega = -M₀ := by
    unfold P omega M₀
    rw [← exp_add, show I * (π : ℂ) / 6 + 2 * π * I / 3 =
      π * I + -I * π / 6 by ring, exp_add, exp_pi_mul_I, neg_one_mul]
  have m : M₀ * omega^2 = -P := by
    rw [om_exp]
    unfold M₀ P
    rw [← exp_add, show -I * (π : ℂ) / 6 + -(2 * π * I / 3) =
      -(π * I) + I * π / 6 by ring, exp_add, exp_neg, exp_pi_mul_I]
    simp
  constructor
  · rw [Bi, mul_zero, mul_zero, ← s, add_mul]
  rw [(rotations 0).2.2, mul_zero, mul_zero, ← s]
  linear_combination deriv Ai 0 * m + deriv Ai 0 * p

private lemma ai_nonneg : 0 ≤ AiReal 0 := by
  let F := fun r : ℝ => uPlus * kernel (r * uPlus) 0 - uMinus * kernel (r * uMinus) 0
  have hi : IntegrableOn F (Ioi 0) :=
    (airyNormalization.1 0).1.sub (airyNormalization.1 0).2.1
  have pos : 0 ≤ (∫ r in Ioi (0 : ℝ), F r).im := by
    rw [show (∫ r in Ioi (0 : ℝ), F r).im =
      ∫ r in Ioi (0 : ℝ), (F r).im from (integral_im hi).symm]
    apply integral_nonneg
    intro r
    have k (u : ℂ) (h : u = uPlus ∨ u = uMinus) :
        kernel (r*u) 0 = (Real.exp (-(r^3/3)) : ℂ) := by
      unfold kernel
      rw [mul_pow, (ray_properties h).1, ofReal_exp]
      congr 1
      push_cast
      ring
    change 0 ≤ (F r).im
    unfold F
    rw [k _ (.inl rfl), k _ (.inr rfl)]
    simp only [sub_im, mul_im, ofReal_im, ofReal_re, rays.2.2.1, rays.2.2.2]
    nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (Real.exp_pos (-(r^3/3))).le]
  unfold AiReal Ai
  rw [ofReal_zero, ← div_div, div_I]
  simp only [mul_re, neg_re, I_re, I_im, mul_zero, mul_one, zero_sub, neg_neg]
  rw [show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl, div_ofReal_im]
  exact div_nonneg pos (by positivity)

private lemma b0 : (BiReal 0 : ℂ) = Bi 0 := by simpa using (Bi_real_derivs 0 0).1
private lemma b1 : (↑(deriv BiReal 0) : ℂ) = deriv Bi 0 := by simpa using (Bi_real_derivs 1 0).1

private lemma signs :
    0 < AiReal 0 ∧ deriv AiReal 0 < 0 ∧ 0 < BiReal 0 ∧ 0 < deriv BiReal 0 := by
  have a0 : (AiReal 0 : ℂ) = Ai 0 := by simpa using (Ai_real_derivs 0 0).1
  have a1 : (↑(deriv AiReal 0) : ℂ) = deriv Ai 0 := by simpa using (Ai_real_derivs 1 0).1
  have b : BiReal 0 = Real.sqrt 3 * AiReal 0 := by
    apply ofReal_injective
    rw [ofReal_mul, b0, a0, initial.1]
  have d : deriv BiReal 0 = -Real.sqrt 3 * deriv AiReal 0 := by
    apply ofReal_injective
    rw [ofReal_mul, ofReal_neg, b1, a1, initial.2]
  have w : AiReal 0 * deriv BiReal 0 - deriv AiReal 0 * BiReal 0 = 1 / π := by
    apply ofReal_injective
    push_cast
    rw [a0, a1, b0, b1, asymptotics.2.2]
  have p : 0 < AiReal 0 := by
    refine ai_nonneg.lt_of_ne ?_
    intro h
    rw [b, ← h] at w
    have : 0 < 1 / π := by positivity
    nlinarith
  have q : deriv AiReal 0 < 0 := by
    by_contra! h
    rw [b, d] at w
    have : 0 < 1 / π := by positivity
    nlinarith [mul_nonneg h (show 0 ≤ Real.sqrt 3 * AiReal 0 by positivity)]
  refine ⟨p, q, ?_, ?_⟩
  · rw [b]
    positivity
  rw [d]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity)) q

private lemma bi_location (x : ℝ) (hx : Bi x = 0 ∨ deriv Bi x = 0) : x < 0 := by
  by_contra! h
  have m := increasing Bi canonicalBi.1 canonicalBi.2 (fun w => (separate w).2) 0 0 (by simp)
  have p : 0 < energy Bi 0 0 0 := by
    unfold energy
    rw [ofReal_zero, add_zero, ← b0, ← b1]
    simpa using mul_pos signs.2.2.2 signs.2.2.1
  have e : energy Bi 0 0 x = 0 := by rcases hx with hx | hx <;> simp [energy, hx]
  exact (p.trans_le (m.monotoneOn (by simp) (mem_Ici.mpr h) h)).ne e.symm

theorem airyLocation : Expected.airyLocation := by
  refine ⟨?_, ?_, ?_, ?_, signs.1, signs.2.1, initial.1, initial.2, signs.2.2⟩
  · intro z hz
    obtain ⟨a,b⟩ := location z (.inl hz)
    exact ⟨a,b,(separate z).1 hz⟩
  · intro z hz
    obtain ⟨a,b⟩ := location z (.inr hz)
    refine ⟨a,b,?_⟩
    rw [Ai_ode]
    exact mul_ne_zero (fun h => b.ne (by rw [h, zero_re])) (fun h => (separate z).1 h hz)
  · intro x hx
    exact ⟨bi_location x (.inl hx), (separate x).2 hx⟩
  · intro x hx
    have h := bi_location x (.inr hx)
    refine ⟨h,?_⟩
    rw [canonicalBi.2]
    exact mul_ne_zero (ofReal_ne_zero.mpr h.ne) (fun e => (separate x).2 e hx)

end JointExpansions.AN14
