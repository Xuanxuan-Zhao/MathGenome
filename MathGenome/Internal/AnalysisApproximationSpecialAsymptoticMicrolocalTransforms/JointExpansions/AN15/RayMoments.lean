import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.RayMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicData
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Complex Set
namespace JointExpansions.AN15.Rays
open Airy
open private ray_properties from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.AiryIntegral

private def diff (L ζ : ℝ) (k : ℕ) (r : ℝ) :=
  radial L ζ k uPlus r - radial L ζ k uMinus r

private lemma scale {L : ℝ} (hL : 0 < L) (ζ : ℝ) (k : ℕ) :
    let a := L ^ (1 / 3 : ℝ)
    let z : ℂ := ↑(L ^ (2 / 3 : ℝ) * ζ)
    (∫ r in Ioi 0, diff L ζ k r) =
      (- (a : ℂ)⁻¹)^k * (a : ℂ)⁻¹ * (2 * Real.pi * I) * contourMoment k z := by
  intro a z
  have ha : 0 < a := Real.rpow_pos_of_pos hL _
  have hn : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hc : (a : ℂ)^3 = L := by
    norm_cast
    unfold a
    rw [← Real.rpow_mul_natCast hL.le]
    norm_num
  have hz : z = (a : ℂ)^2 * ζ := by
    have h : a ^ 2 = L ^ (2 / 3 : ℝ) := by
      unfold a
      rw [← Real.rpow_mul_natCast hL.le]
      norm_num
    rw [← ofReal_pow, h, ← ofReal_mul]
  have hr (u : ℂ) (r : ℝ) :
      radial L ζ k u r = (-(a : ℂ)⁻¹)^k * rayMoment u k z (a*r) := by
    unfold radial factor Specs.JointExpansions.AN15.cubicPhase rayMoment kernel
    rw [ofReal_mul, hz, ← hc]
    rw [show ((a : ℂ) * r * u)^3 / 3 - (a : ℂ)^2 * ζ * (a * r * u) =
        (a : ℂ)^3 * (((r : ℂ)*u)^3 / 3 - ζ * (r*u)) by ring]
    have e : (r : ℂ) * u = -(a : ℂ)⁻¹ * -(a * r * u) := by field_simp
    rw [congrArg (fun x : ℂ => x ^ k) e, mul_pow]
    ring
  let g := fun r => rayMoment uPlus k z r - rayMoment uMinus k z r
  have he : diff L ζ k = fun r => (-(a : ℂ)⁻¹)^k * g (a*r) := by
    funext r
    simp only [diff, hr, g, mul_sub]
  have hd : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [he, integral_const_mul, integral_comp_mul_left_Ioi g 0 ha, mul_zero,
    real_smul, ofReal_inv, contourMoment]
  change _ = _ * ((∫ r in Ioi 0, g r) / _)
  rw [mul_assoc _ (2 * _ * I), mul_div_cancel₀ _ hd]
  ring

private def budget (ρ L ζ : ℝ) :=
  weight L ζ * Real.exp (-(ρ^3 / 16) * L)

private lemma decay {ρ L ζ r : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L)
    (hz : |ζ| ≤ ρ^2 / 100) (hr : ρ ≤ r) {u : ℂ} (hu : u = uPlus ∨ u = uMinus) :
    ‖factor L ζ (r * u)‖ ≤ budget ρ L ζ * Real.exp (-(1/16) * r^3) := by
  obtain ⟨hc, hn⟩ := ray_properties hu
  have hp := hρ.le.trans hr
  have ht : ‖(r : ℂ) * u‖ = r := by simp [hn, abs_of_nonneg hp]
  have he : (((r : ℂ) * u)^3 / 3).re = -(r^3 / 3) := by
    rw [mul_pow, hc, show (r : ℂ)^3 * (-1) / 3 = ((-(r^3 / 3) : ℝ) : ℂ) by
      push_cast; ring, ofReal_re]
  have hzr : |ζ| ≤ r^2 / 100 :=
    hz.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ.le hr 2) (by norm_num))
  have hs : Real.sqrt (max ζ 0) ≤ r / 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, max_le ?_ (sq_nonneg _)⟩
    nlinarith [le_abs_self ζ]
  have hw : max ζ 0 ^ (3 / 2 : ℝ) ≤ (r / 2)^3 := by
    rw [Real.rpow_div_two_eq_sqrt _ (le_max_right _ _)]
    norm_cast
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 3
  have hb : -((ζ : ℂ) * (r * u)).re ≤ r^2 / 100 * r := by
    refine (neg_le_abs _).trans ((abs_re_le_norm _).trans ?_)
    rw [norm_mul, ht, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hzr hp
  unfold factor Specs.JointExpansions.AN15.cubicPhase budget weight
  rw [norm_exp, re_ofReal_mul, sub_re, he, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : -(r^3 / 3) - ((ζ : ℂ) * (r * u)).re ≤
      -2 * max ζ 0 ^ (3 / 2 : ℝ) / 3 - ρ^3 / 16 - r^3 / 16 := by
    linarith [pow_le_pow_left₀ hρ.le hr 3, pow_nonneg hp 3]
  linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ L by linarith),
    mul_le_mul_of_nonneg_right hL (pow_nonneg hp 3)]

private def envelope (k : ℕ) (r : ℝ) := r^k * Real.exp (-(1/16) * r^3)

private lemma envelope_int (k : ℕ) : IntegrableOn (envelope k) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (k : ℝ)) (p := ↑(3 : ℕ))
    (b := 1/16) (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num) (by norm_num)
  simp only [Real.rpow_natCast] at h
  exact h

private def cost (ρ : ℝ) (k : ℕ) := 2 * ∫ r in Ioi ρ, envelope k r

private lemma tail {ρ L ζ : ℝ} (hρ : 0 < ρ) (hL : 1 ≤ L)
    (hz : |ζ| ≤ ρ^2 / 100) (k : ℕ) :
    ‖truncated ρ L ζ k - ∫ r in Ioi 0, diff L ζ k r‖ ≤ cost ρ k * budget ρ L ζ := by
  have hc : Continuous (diff L ζ k) := by
    unfold diff radial factor Specs.JointExpansions.AN15.cubicPhase
    fun_prop
  have hi : IntegrableOn (diff L ζ k) (Ioc 0 ρ) :=
    (hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hg := ((envelope_int k).mono_set (Ioi_subset_Ioi hρ.le)).const_mul
    (2 * budget ρ L ζ)
  have hb : ∀ᵐ r ∂volume.restrict (Ioi ρ),
      ‖diff L ζ k r‖ ≤ 2 * budget ρ L ζ * envelope k r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hp : 0 ≤ r := hρ.le.trans (le_of_lt hr)
    have h (u : ℂ) (hu : u = uPlus ∨ u = uMinus) :
        ‖radial L ζ k u r‖ ≤ budget ρ L ζ * envelope k r := by
      simp only [radial, norm_mul, norm_pow, (ray_properties hu).2, norm_real,
        Real.norm_eq_abs, abs_of_nonneg hp, one_mul, mul_one]
      apply (mul_le_mul_of_nonneg_left (decay hρ hL hz (le_of_lt hr) hu)
        (pow_nonneg hp k)).trans
      unfold envelope
      exact le_of_eq (by ring)
    unfold diff
    refine (norm_sub_le _ _).trans ?_
    linarith [h uPlus (.inl rfl), h uMinus (.inr rfl)]
  have ht : IntegrableOn (diff L ζ k) (Ioi ρ) :=
    hg.mono' hc.aestronglyMeasurable hb
  have he := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hi ht
  rw [Ioc_union_Ioi_eq_Ioi hρ.le] at he
  change ‖(∫ r in Ioc 0 ρ, diff L ζ k r) - _‖ ≤ _
  rw [he, sub_add_cancel_left, norm_neg]
  apply (norm_integral_le_of_norm_le hg hb).trans
  rw [integral_const_mul, cost]
  exact le_of_eq (by ring)

theorem rayMoments : Expected := by
  intro ρ ζ₀ hρ _ hsmall
  let C := max 1 (max (cost ρ 0) (cost ρ 1))
  have hC : 1 ≤ C := le_max_left _ _
  refine ⟨C, ρ^3 / 16, zero_lt_one.trans_le hC, by positivity, ?_⟩
  intro L ζ hL hz B z
  have hp : 0 < L := zero_lt_one.trans_le hL
  have hz' := hz.trans hsmall.le
  have hb : 0 ≤ budget ρ L ζ := by unfold budget weight; positivity
  have hm (k : ℕ) (hk : cost ρ k ≤ C) :
      ‖truncated ρ L ζ k - ∫ r in Ioi 0, diff L ζ k r‖ ≤ B :=
    (tail hρ hL hz' k).trans (mul_le_mul_of_nonneg_right hk hb)
  let a := L ^ (1 / 3 : ℝ)
  have h1 : L ^ (-1 / 3 : ℝ) = a⁻¹ := by
    rw [neg_div, Real.rpow_neg hp.le]
  have h2 : L ^ (-2 / 3 : ℝ) = (a⁻¹)^2 := by
    unfold a
    rw [neg_div, Real.rpow_neg hp.le, inv_pow, ← Real.rpow_mul_natCast hp.le]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h := hm 0 ((le_max_left _ _).trans (le_max_right _ _))
    rw [scale hp ζ 0, contourMoment_zero] at h
    rw [h1, ofReal_inv]
    unfold a z
    convert h using 3
    <;> ring
  · have h := hm 1 ((le_max_right _ _).trans (le_max_right _ _))
    have hd : deriv Ai z = contourMoment 1 z := by
      rw [← contourMoment_zero]
      exact (contourMoment_deriv 0 z).deriv
    rw [scale hp ζ 1] at h
    rw [h2, ofReal_pow, ofReal_inv, hd]
    unfold a z
    convert h using 3
    <;> ring
  · intro u hu
    refine (decay hρ hL hz' le_rfl hu).trans ?_
    have he : Real.exp (-(1/16) * ρ^3) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
    change _ ≤ C * budget ρ L ζ
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (he.trans hC) hb

end JointExpansions.AN15.Rays
