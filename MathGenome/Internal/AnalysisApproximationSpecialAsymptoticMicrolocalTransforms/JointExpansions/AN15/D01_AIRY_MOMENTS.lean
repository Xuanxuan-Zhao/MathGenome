import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_AIRY_MOMENTS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.BendRays
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.CubicData

noncomputable section
open MeasureTheory Complex Set Filter
open scoped Topology
namespace JointExpansions.AN15.Airy

private lemma scaleTail (f g : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (c v : ℂ)
    (hc : c ≠ 0) (he : ∀ t, g (a * t) = c * f t)
    (hg : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, g t) atTop (𝓝 v)) :
    Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, f t) atTop (𝓝 (v / (a * c))) := by
  have ht : Tendsto (fun R : ℝ => a * R) atTop atTop :=
    Tendsto.const_mul_atTop ha tendsto_id
  apply ((hg.comp ht).div_const (a * c)).congr
  intro R
  simp only [Function.comp_apply]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := R) g a
  simp only [mul_zero, he, intervalIntegral.integral_const_mul, real_smul] at h
  rw [← h, div_eq_iff (mul_ne_zero (ofReal_ne_zero.mpr ha.ne') hc)]
  ring

private def density (ζ l : ℝ) (k : ℕ) (t : ℝ) : ℂ :=
  (t : ℂ)^k * exp (I * l * realCubicPhase ζ t)

private lemma reflected (a ζ t : ℝ) (k : ℕ) :
    rayMoment I k ((-(a^2 * ζ) : ℝ) : ℂ) (a * t) =
      I * (a * I)^k * density ζ (a^3) k (-t) ∧
    rayMoment (-I) k ((-(a^2 * ζ) : ℝ) : ℂ) (a * t) =
      -(I * (a * I)^k) * density ζ (a^3) k t := by
  unfold rayMoment kernel density
  simp only [ofReal_realCubicPhase, cubicPhase, Specs.JointExpansions.AN15.cubicPhase]
  push_cast
  have hi : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  constructor
  · rw [show -(↑a * ↑t * I) = (a * I) * (-t : ℂ) by ring, mul_pow,
      mul_pow _ I 3, hi]
    ring_nf
  · rw [show -(↑a * ↑t * -I) = (a * I) * (t : ℂ) by ring, mul_pow,
      mul_pow _ (-I) 3, neg_pow, hi]
    ring_nf

private lemma scaledMoment (a ζ : ℝ) (ha : 0 < a) (k : ℕ) (hk : k ≤ 1) :
    HasTwoTailIntegral (density ζ (a^3) k)
      (2 * Real.pi * I * iteratedDeriv k Ai ((-(a^2 * ζ) : ℝ) : ℂ) /
        (a * (I * (a * I)^k))) := by
  let x := -(a^2 * ζ)
  have hp := bend_limit 1 uPlus (.inl ⟨rfl,rfl⟩) x k hk
  have hm := bend_limit (-1) uMinus (.inr ⟨rfl,rfl⟩) x k hk
  simp only [ofReal_neg, ofReal_one, one_mul, neg_mul] at hp hm
  have hc : I * (a * I)^k ≠ 0 :=
    mul_ne_zero I_ne_zero (pow_ne_zero _ (mul_ne_zero (ofReal_ne_zero.mpr ha.ne') I_ne_zero))
  have hl := scaleTail (fun t => density ζ (a^3) k (-t)) _ a ha _ _ hc
    (fun t => (reflected a ζ t k).1) hp
  have hr := scaleTail (density ζ (a^3) k) _ a ha _ _ (neg_ne_zero.mpr hc)
    (fun t => (reflected a ζ t k).2) hm
  simp only [intervalIntegral.integral_comp_neg, neg_zero] at hl
  refine ⟨_, _, hl, hr, ?_⟩
  rw [iteratedDeriv_Ai, contourMoment, integral_sub
    (rayMoment_integrable uPlus (.inl rfl) k x) (rayMoment_integrable uMinus (.inr rfl) k x)]
  have hπ : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rw [mul_div_cancel₀ _ hπ, mul_neg, div_neg, ← sub_eq_add_neg, ← sub_div]

theorem realCubicMoments : Expected.realCubicMoments := by
  intro ζ l hl
  let a := l ^ (1/3 : ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos hl _
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have h3 : a^3 = l := by
    unfold a
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have h2 : l ^ (2/3 : ℝ) = a^2 := by
    unfold a
    rw [← Real.rpow_mul_natCast hl.le]
    norm_num
  have h := scaledMoment a ζ ha 0 (by decide)
  have h' := scaledMoment a ζ ha 1 (by decide)
  simp only [h3, pow_zero, mul_one, pow_one, iteratedDeriv_zero,
    iteratedDeriv_one, ofReal_neg] at h h'
  rw [Real.rpow_neg hl.le, Real.rpow_neg hl.le, h2, ofReal_inv, ofReal_inv, ofReal_pow]
  constructor
  · convert h using 1
    · funext t; simp [density]
    change 2 * (Real.pi : ℂ) * (a : ℂ)⁻¹ * _ = _
    field_simp [I_ne_zero] <;> ring
  · convert h' using 1
    · funext t; simp [density]
    rw [← mul_assoc I (a : ℂ) I, mul_comm I (a : ℂ), mul_assoc (a : ℂ) I I, I_mul_I]
    field_simp
    <;> ring

end JointExpansions.AN15.Airy
