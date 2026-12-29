import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedScalar
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FastRemainder
import Batteries.Tactic.OpenPrivate

namespace FourVolumes.EQ01
open private roots heatError from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.DampedScalar
open Real

private lemma moment (s : ℝ) : s * exp (-s) ≤ 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith [add_one_le_exp s]

private lemma moment₂ {s : ℝ} (hs : 0 ≤ s) : s^2 * exp (-s) ≤ 4 := by
  have h := moment (s/2)
  have hn : 0 ≤ s/2 * exp (-(s/2)) := by positivity
  calc
    _ = 4 * (s/2 * exp (-(s/2)))^2 := by
      rw [mul_pow, sq (exp _), ← exp_add, show -(s/2) + -(s/2) = -s by ring]
      ring
    _ ≤ 4 := by nlinarith

private lemma expRem {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ exp (-u) - 1 + u ∧ exp (-u) - 1 + u ≤ u^2 := by
  have h := add_one_le_exp (-u)
  have k := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at k
  exact ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_left h hu]⟩

private lemma slowError {a z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r)
    (ha : z = a - a^2) (ha0 : 0 ≤ a) (ha2 : a ≤ 2*z) :
    |exp (-a*r) - exp (-z*r) + r*z^2*exp (-z*r)| ≤ 64*z^2 := by
  have hsq : a^2 ≤ 4*z^2 := by nlinarith
  have hd : 0 ≤ a^2 - z^2 := by nlinarith [show z ≤ a by nlinarith]
  have hc : a^2 - z^2 ≤ 12*z^3 := by
    calc
      _ = a^2*(a+z) := by linear_combination -(a+z)*ha
      _ ≤ 4*z^2*(3*z) := mul_le_mul hsq (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hm := moment (z*r)
  have hm2 := moment₂ (mul_nonneg hz hr)
  rw [← neg_mul] at hm hm2
  have h1 : (a^2-z^2)*r*exp (-z*r) ≤ 12*z^2 := by
    linarith only [mul_le_mul_of_nonneg_right hc
      (show 0 ≤ r*exp (-z*r) by positivity),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ 12*z^2 by positivity)]
  have h2 : (a^2*r)^2*exp (-z*r) ≤ 64*z^2 := by
    have h4 := mul_self_le_mul_self (sq_nonneg a) hsq
    linarith only [mul_le_mul_of_nonneg_right h4
      (show 0 ≤ r^2*exp (-z*r) by positivity),
      mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 16*z^2 by positivity)]
  have he : exp (-a*r) = exp (-(a^2*r))*exp (-z*r) := by
    rw [← exp_add]
    congr 1
    linear_combination r*ha
  rw [he]
  obtain ⟨hl,hu⟩ := expRem (show 0 ≤ a^2*r by positivity)
  have hp := (exp_pos (-z*r)).le
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hl hp, h1, sq_nonneg z]
  · linarith only [mul_le_mul_of_nonneg_right hu hp, h2, mul_nonneg (mul_nonneg hd hr) hp]

private lemma fastExp {a z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r)
    (ha0 : 0 ≤ a) (ha2 : a ≤ 2*z) (hu : z ≤ 1/8) :
    0 ≤ exp (-(1-a)*r) - exp (-r) ∧ exp (-(1-a)*r) - exp (-r) ≤ 4*z := by
  have hh : exp (-(1-a)*r) ≤ exp (-(r/2)) :=
    exp_le_exp.mpr (by nlinarith)
  have he : exp (-r) = exp (-(1-a)*r) * exp (-(a*r)) := by
    rw [← exp_add]
    congr 1
    ring
  constructor
  · exact sub_nonneg.mpr (exp_le_exp.mpr (by nlinarith))
  · calc
      _ ≤ exp (-(1-a)*r) * (a*r) := by
        rw [he]
        linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp (-(a*r)))
          (exp_pos (-(1-a)*r)).le]
      _ ≤ exp (-(r/2)) * (2*z*r) :=
        mul_le_mul hh (mul_le_mul_of_nonneg_right ha2 hr) (by positivity) (by positivity)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left (moment (r/2)) hz]

private lemma smallErrors {z r : ℝ} (hz : 0 ≤ z) (hr : 0 ≤ r) (hu : z ≤ 1/8) :
    |F₁ z r - exp (-z*r) + exp (-r)| ≤ 72*z ∧
    |F₀ z r - exp (-z*r) - z*(exp (-z*r)-exp (-r)) + r*z^2*exp (-z*r)| ≤ 200*z^2 := by
  let a := (1 - sqrt (1 - 4*z))/2
  obtain ⟨ha, ha0, ha2, hg⟩ := roots hz hu
  change z = a - a^2 at ha
  change 0 ≤ a at ha0
  change a ≤ 2*z at ha2
  change 1/2 ≤ (1-a)-a at hg
  obtain ⟨e1,e0⟩ := dampedFormulas z r hz hu hr
  change F₁ z r = (exp (-a*r) - exp (-(1-a)*r))/((1-a)-a) at e1
  change F₀ z r = exp (-a*r) + a*F₁ z r at e0
  rw [eq_div_iff (by linarith : (1-a)-a ≠ 0)] at e1
  have hf := (dampedBounds z r hz hr).2.1
  have hmul : |a*F₁ z r| ≤ 32*z := by
    rw [abs_mul, abs_of_nonneg ha0]
    linarith [mul_le_mul_of_nonneg_left hf ha0]
  have hle : exp (-a*r) ≤ exp (-z*r) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by nlinarith) hr)
  obtain ⟨hb,hb'⟩ := fastExp hz hr ha0 ha2 hu
  have he := heatError hz hr ha ha0 ha2
  have h1 : |F₁ z r - exp (-z*r) + exp (-r)| ≤ 72*z := by
    obtain ⟨hl,hh⟩ := abs_le.mp hmul
    exact abs_le.mpr ⟨by linarith only [hl, e1, hb', he],
      by linarith only [hh, e1, hb, hle, hz]⟩
  refine ⟨h1, ?_⟩
  have hd : |(a-z)*F₁ z r| ≤ 64*z^2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ a-z by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left hf (show 0 ≤ a-z by nlinarith)]
  obtain ⟨d1,d2⟩ := abs_le.mp hd
  obtain ⟨s1,s2⟩ := abs_le.mp (slowError hz hr ha ha0 ha2)
  obtain ⟨f1',f2'⟩ := abs_le.mp h1
  rw [e0]
  exact abs_le.mpr ⟨by linarith only [d1,s1,mul_le_mul_of_nonneg_left f1' hz],
    by linarith only [d2,s2,mul_le_mul_of_nonneg_left f2' hz]⟩

/-- Scalar remainder estimates uniform over all frequencies and times. -/
theorem fastRemainder (z r : ℝ) (hz : 0 ≤ z) (hr : 0 ≤ r) :
    let E := exp (-z*r)
    let L := exp (-r)
    |F₁ z r - E + L| ≤ 256 * sqrt z ∧
    |F₀ z r - E - z*(E-L) + r*z^2*E| ≤ 256 * (z * sqrt z) := by
  intro E L
  have hs := sq_sqrt hz
  have hn := sqrt_nonneg z
  rcases le_total z (1/8) with hu | hu
  · have h : z ≤ sqrt z := by nlinarith
    obtain ⟨h1,h0⟩ := smallErrors hz hr hu
    exact ⟨h1.trans (by linarith), h0.trans (by nlinarith)⟩
  have h : 1/4 ≤ sqrt z := by nlinarith
  have he : 0 ≤ E := (exp_pos _).le
  have he' : E ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have hl : 0 ≤ L := (exp_pos _).le
  have hl' : L ≤ 1 := exp_le_one_iff.mpr (by linarith)
  obtain ⟨h0,h1,_⟩ := dampedBounds z r hz hr
  obtain ⟨f,g⟩ := abs_le.mp h1
  constructor
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd : |F₀ z r - E| ≤ 16*z := h0.trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  obtain ⟨d1,d2⟩ := abs_le.mp hd
  have hm : z*r*E ≤ 1 := by simpa only [E, neg_mul] using moment (z*r)
  have hp : 0 ≤ r*z^2*E := by positivity
  have hz' := mul_le_mul_of_nonneg_left h hz
  apply abs_le.mpr
  constructor
  · linarith only [d1,hp,hz',hz,mul_le_mul_of_nonneg_left he' hz,mul_nonneg hz hl]
  · linarith only [d2,hz',hz,mul_le_mul_of_nonneg_left hm hz,
      mul_le_mul_of_nonneg_left hl' hz,mul_nonneg hz he]

end FourVolumes.EQ01
