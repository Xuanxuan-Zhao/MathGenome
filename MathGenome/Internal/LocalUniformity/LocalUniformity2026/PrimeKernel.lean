import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeKernel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Ginv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Dirichlet

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.StripDeriv
open MeasureTheory Set Filter Complex
open scoped ContDiff Classical Topology

namespace LocalUniformity.PrimeKernel

noncomputable section

open PrimeKernelSpec

noncomputable def primeSum_conditional : primeSumType := PrimeKernelSpec.primeSum

private theorem isMellinTest {Φ : ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hc : HasCompactSupport Φ) (hs : tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3) :
    GinvSpec.IsMellinTest Φ :=
  ⟨hΦ, hc, fun _ hx => lt_trans (by norm_num) (hs hx).1⟩

theorem poleDecay_conditional : poleDecayStatement := by
  intro Φ hΦ hc hs j
  obtain ⟨C, hC, hb⟩ := Ginv.mellinRapidDecay Φ (isMellinTest hΦ hc hs) 1 1 j
  refine ⟨C, hC, ?_⟩
  intro q _ χ P w hP
  have hp : 0 < P := by linarith
  let z : ℂ := 1 + (w : ℂ) * I
  have hz : z.re = 1 := by simp [z]
  have hi : z.im = w := by simp [z]
  have hm : ‖GinvSpec.mellinTransform Φ z‖ ≤ C / (1 + |w|) ^ j := by
    simpa only [hi] using hb z hz.ge hz.le
  unfold poleTerm
  change ‖(if χ = 1 then (1 : ℂ) else 0) * (P : ℂ) ^ z *
    GinvSpec.mellinTransform Φ z‖ ≤ _
  split_ifs
  · rw [one_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hp, hz, Real.rpow_one]
    calc
      _ ≤ P * (C / (1 + |w|) ^ j) := mul_le_mul_of_nonneg_left hm hp.le
      _ = _ := by ring
  · simp only [zero_mul, norm_zero]
    positivity

private theorem mellin_differentiable {Φ : ℝ → ℂ}
    (hΦ : GinvSpec.IsMellinTest Φ) (hs : tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3) : Differentiable ℂ (GinvSpec.mellinTransform Φ) := by
  intro s
  change DifferentiableAt ℂ (mellin Φ) s
  refine mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    ((hΦ.1.continuous.locallyIntegrable (μ := volume)).locallyIntegrableOn _) ?_ (by linarith)
    ?_ (by linarith)
  · obtain ⟨b, hb⟩ := hΦ.2.1.bddAbove
    have hzero : Φ =ᶠ[atTop] 0 := by
      filter_upwards [eventually_gt_atTop b] with x hx
      exact image_eq_zero_of_notMem_tsupport (fun hmem => (not_lt_of_ge (hb hmem)) hx)
    exact (Asymptotics.isBigO_congr hzero EventuallyEq.rfl).2 (Asymptotics.isBigO_zero _ _)
  · have hzero : Φ =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with x hx
      exact image_eq_zero_of_notMem_tsupport (fun hmem => (not_lt_of_ge (hs hmem).1.le) hx)
    exact (Asymptotics.isBigO_congr hzero EventuallyEq.rfl).2 (Asymptotics.isBigO_zero _ _)

/-- Shift an absolutely convergent vertical integral across a holomorphic strip. -/
private theorem vertical_shift {F : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → DifferentiableAt ℂ F z)
    {D : ℝ} (hD : ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖F z‖ ≤ D / (1 + |z.im|) ^ 2) :
    (∫ t : ℝ, F (a + (t : ℂ) * I)) = ∫ t : ℝ, F (b + (t : ℂ) * I) := by
  have hinter : Integrable (fun t : ℝ => D / (1 + |t|) ^ 2) := by
    simpa [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |(_ : ℝ)|),
      Real.rpow_ofNat, div_eq_mul_inv] using
      (integrable_one_add_norm (E := ℝ) (r := 2) (by simp)).const_mul D
  have hvert (x : ℝ) (ha : a ≤ x) (hb : x ≤ b) :
      Integrable (fun t : ℝ => F ((x : ℂ) + (t : ℂ) * I)) := by
    apply hinter.mono'
    · apply Continuous.aestronglyMeasurable
      exact continuous_iff_continuousAt.mpr fun t =>
        (hF _ (by simpa) (by simpa)).continuousAt.comp (by fun_prop)
    · exact Eventually.of_forall fun t => by
        simpa using (hD ((x : ℂ) + (t : ℂ) * I) (by simpa) (by simpa))
  have hhor (e : ℝ) (he : |e| = 1) : Tendsto (fun T : ℝ =>
      ∫ x : ℝ in a..b, F ((x : ℂ) + ((e * T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun T : ℝ => D / (1 + T) ^ 2 * (b - a))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a) (b := b) (C := D / (1 + T) ^ 2)
        (f := fun x : ℝ => F ((x : ℂ) + ((e * T : ℝ) : ℂ) * I))
      rw [uIoc_of_le hab] at h
      rw [show |b - a| = b - a by exact abs_of_nonneg (sub_nonneg.mpr hab)] at h
      exact h (fun x hx => by
        simpa [abs_mul, he, abs_of_nonneg hT] using
          hD ((x : ℂ) + ((e * T : ℝ) : ℂ) * I) (by simpa using hx.1.le) (by simpa using hx.2))
    · have hpow : Tendsto (fun T : ℝ => (1 + T) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_atTop_add_const_left _ 1 tendsto_id)
      simpa only [div_eq_mul_inv, mul_zero, zero_mul, Function.comp_def] using
        (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hpow)).mul_const (b - a)
  have hbot := hhor (-1) (by norm_num)
  have htop := hhor 1 (by norm_num)
  have hav := intervalIntegral_tendsto_integral (hvert a le_rfl hab) tendsto_neg_atTop_atBot tendsto_id
  have hbv := intervalIntegral_tendsto_integral (hvert b hab le_rfl) tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.sub htop).add (hbv.const_smul I)).sub (hav.const_smul I)
  simp only [neg_mul, one_mul, sub_zero, zero_add] at hlim
  have heq : ∀ᶠ T : ℝ in atTop,
      (∫ x : ℝ in a..b, F ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in a..b, F ((x : ℂ) + (T : ℂ) * I)) +
      I • (∫ t : ℝ in -T..T, F ((b : ℂ) + (t : ℂ) * I)) -
      I • (∫ t : ℝ in -T..T, F ((a : ℂ) + (t : ℂ) * I)) = 0 := by
    filter_upwards with T
    let z : ℂ := ⟨a, -T⟩
    let w : ℂ := ⟨b, T⟩
    apply integral_boundary_rect_eq_zero_of_differentiableOn F z w
    intro x hx
    have hx' : x.re ∈ Icc a b := by
      have hxre : x.re ∈ uIcc a b := hx.1
      simpa only [uIcc_of_le hab] using hxre
    exact (hF x hx'.1 hx'.2).differentiableWithinAt
  have hh := tendsto_nhds_unique_of_eventuallyEq hlim tendsto_const_nhds heq
  have hh' := sub_eq_zero.mp hh
  simpa using (mul_left_cancel₀ I_ne_zero hh').symm

open scoped ArithmeticFunction.vonMangoldt

private def line (c t : ℝ) : ℂ := (c : ℂ) + (t : ℂ) * I

@[simp] private theorem line_re (c t : ℝ) : (line c t).re = c := by simp [line]
@[simp] private theorem line_im (c t : ℝ) : (line c t).im = t := by simp [line]

private def normalizer : ℝ := 1 / (2 * Real.pi)

private def mangoldtSum (Φ : ℝ → ℂ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (P w : ℝ) : ℂ :=
  ∑' n : ℕ, Φ ((n : ℝ) / P) * (Λ n : ℂ) * χ n * (n : ℂ) ^ ((w : ℂ) * I)

/-- Invert the absolutely convergent twisted von Mangoldt series on real part two. -/
private theorem mangoldt_inversion {Φ : ℝ → ℂ} (hΦ : GinvSpec.IsMellinTest Φ)
    (hs : tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {P : ℝ} (hP : 0 < P) (w : ℝ) :
    normalizer • (∫ t : ℝ, ((P : ℂ) ^ line 2 t * GinvSpec.mellinTransform Φ (line 2 t)) *
      (-deriv χ.LFunction (line 2 t - (w : ℂ) * I) /
        χ.LFunction (line 2 t - (w : ℂ) * I))) = mangoldtSum Φ χ P w := by
  let M := GinvSpec.mellinTransform Φ
  let A : ℕ → ℂ := fun n => χ n * (Λ n : ℂ)
  let Z := line 2
  let K : ℕ → ℝ → ℂ := fun n t =>
    (P : ℂ) ^ Z t * M (Z t) * LSeries.term A (Z t - (w : ℂ) * I) n
  have hM : Integrable (fun t => M (Z t)) := (Ginv.mellinInversion Φ hΦ 2).1
  have hZ (t : ℝ) : 1 < (Z t - (w : ℂ) * I).re := by simp [Z]
  have hK_norm (n : ℕ) (t : ℝ) :
      ‖K n t‖ = (P ^ (2 : ℝ) * ‖LSeries.term A 2 n‖) * ‖M (Z t)‖ := by
    simp only [K, norm_mul, norm_cpow_eq_rpow_re_of_pos hP, Z, line_re]
    have hnorm : ‖LSeries.term A (line 2 t - (w : ℂ) * I) n‖ =
        ‖LSeries.term A 2 n‖ := by simp [LSeries.norm_term_eq]
    rw [hnorm]
    ring
  have hK (n : ℕ) : Integrable (K n) := by
    apply (hM.norm.const_mul (P ^ (2 : ℝ) * ‖LSeries.term A 2 n‖)).mono'
    · apply Continuous.aestronglyMeasurable
      have hcp (r : ℝ) (hr : r ≠ 0) (f : ℝ → ℂ) (hf : Continuous f) :
          Continuous (fun t => (r : ℂ) ^ f t) :=
        (continuous_const_cpow' (ofReal_ne_zero.mpr hr)).comp hf
      have hz : Continuous Z := by unfold Z line; fun_prop
      have hMcont : Continuous (fun t => M (Z t)) := (mellin_differentiable hΦ hs).continuous.comp hz
      by_cases hn : n = 0
      · subst n
        simpa only [K, LSeries.term_zero, mul_zero] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))
      · simp only [K, LSeries.term_of_ne_zero hn]
        exact ((hcp P hP.ne' Z hz).mul hMcont).mul
          (continuous_const.div (hcp n (by exact_mod_cast hn) _ (hz.sub continuous_const))
            (fun t => cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn))))
    · exact Eventually.of_forall fun t => (hK_norm n t).le
  have hKS : Summable fun n => ∫ t : ℝ, ‖K n t‖ := by
    simp_rw [hK_norm, integral_const_mul]
    apply Summable.mul_right
    apply Summable.mul_left
    exact (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := 2)
      (by norm_num)).norm
  have hsum := (integral_tsum_of_summable_integral_norm hK hKS).symm
  have hKint (n : ℕ) : normalizer • (∫ t : ℝ, K n t) =
      Φ ((n : ℝ) / P) * (Λ n : ℂ) * χ n * (n : ℂ) ^ ((w : ℂ) * I) := by
    by_cases hn : n = 0
    · subst n
      simp [K]
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have heq (t : ℝ) : K n t = (A n * (n : ℂ) ^ ((w : ℂ) * I)) *
      (((((n : ℝ) / P : ℝ) : ℂ) ^ (-Z t)) * M (Z t)) := by
      unfold K
      rw [LSeries.term_of_ne_zero hn, cpow_sub _ _ hnC, ofReal_div,
        div_cpow_ofReal_nonneg hnR.le hP.le, ofReal_natCast, cpow_neg (n : ℂ), cpow_neg (P : ℂ)]
      field_simp [cpow_ne_zero_iff.mpr (Or.inl hnC), cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hP.ne'))]
    simp_rw [heq, integral_const_mul]
    rw [← mul_smul_comm]
    have hm := (Ginv.mellinInversion Φ hΦ 2).2 _ (div_pos hnR hP)
    change normalizer • (∫ t : ℝ, (((n : ℝ) / P : ℝ) : ℂ) ^ (-Z t) * M (Z t)) = _ at hm
    rw [hm]
    dsimp [A]
    ring
  have hfun (t : ℝ) :
      (P : ℂ) ^ Z t * M (Z t) *
        (-deriv χ.LFunction (Z t - (w : ℂ) * I) / χ.LFunction (Z t - (w : ℂ) * I)) =
      ∑' n, K n t := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries (hZ t), χ.LFunction_eq_LSeries (hZ t),
      ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ (hZ t)]
    exact (tsum_mul_left).symm
  change normalizer • (∫ t : ℝ, (P : ℂ) ^ Z t * M (Z t) *
    (-deriv χ.LFunction (Z t - (w : ℂ) * I) / χ.LFunction (Z t - (w : ℂ) * I))) = _
  simp_rw [hfun]
  rw [hsum, ← tsum_const_smul'']
  exact tsum_congr hKint

/-- Evaluate the pole contribution by Mellin inversion of the integral for the reciprocal. -/
private theorem pole_inversion {Φ : ℝ → ℂ} (hΦ : GinvSpec.IsMellinTest Φ)
    (hs : tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3) {P : ℝ} (hP : 2 ≤ P) (w : ℝ) :
    normalizer • (∫ t : ℝ, ((P : ℂ) ^ line 2 t * GinvSpec.mellinTransform Φ (line 2 t)) *
        (1 / (line 2 t - line 1 w))) =
      (P : ℂ) ^ line 1 w * GinvSpec.mellinTransform Φ (line 1 w) := by
  let M := GinvSpec.mellinTransform Φ
  let a := line 1 w
  let ν := volume.restrict (Ioi (1 / P))
  have hp : 0 < P := by linarith
  have hc : 0 < 1 / P := by positivity
  let F : ℝ → ℝ → ℂ := fun t x => M (line 2 t) * (x : ℂ) ^ (a - line 2 t - 1)
  have hM := (Ginv.mellinInversion Φ hΦ 2).1
  have hF : Integrable (Function.uncurry F) (volume.prod ν) := by
    have hprod := hM.norm.mul_prod (integrableOn_Ioi_rpow_of_lt (c := 1 / P)
      (a := (-2 : ℝ)) (by norm_num) hc)
    have hev : ∀ᵐ p : ℝ × ℝ ∂volume.prod ν, p.2 ∈ Ioi (1 / P) :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_restrict_mem measurableSet_Ioi)
    refine hprod.mono' ?_ ?_
    · let G : ℝ × ℝ → ℂ := fun p =>
        M (line 2 p.1) * ((max p.2 (1 / P) : ℝ) : ℂ) ^ (a - line 2 p.1 - 1)
      have hG : Continuous G := by
        unfold G
        refine ((mellin_differentiable hΦ hs).continuous.comp (by unfold line; fun_prop)).mul ?_
        refine continuous_iff_continuousAt.mpr fun p => ?_
        apply ContinuousAt.cpow (by fun_prop) (by unfold line; fun_prop)
        exact ofReal_mem_slitPlane.mpr (hc.trans_le (le_max_right _ _))
      apply hG.aestronglyMeasurable.congr
      filter_upwards [hev] with p hx
      simp only [G, F, Function.uncurry, max_eq_left (show 1 / P ≤ p.2 from hx.le)]
    · filter_upwards [hev] with p hx
      have hxpos : 0 < p.2 := hc.trans hx
      have hre : (a - line 2 p.1 - 1).re = -2 := by simp [a]
      simp only [F, Function.uncurry, norm_mul, norm_cpow_eq_rpow_re_of_pos hxpos, hre]
      exact le_rfl
  have hinner (t : ℝ) :
      (∫ x, F t x ∂ν) = (P : ℂ) ^ (-a) *
        ((P : ℂ) ^ line 2 t * M (line 2 t) * (1 / (line 2 t - a))) := by
    have hre : (a - line 2 t - 1).re < -1 := by simp [a]
    simp only [F, integral_const_mul, ν]
    rw [integral_Ioi_cpow_of_lt hre hc]
    rw [sub_add_cancel, ofReal_div, ofReal_one, one_div, inv_cpow_ofReal_nonneg hp.le, ← cpow_neg, neg_sub,
      cpow_sub _ _ (ofReal_ne_zero.mpr hp.ne'), cpow_neg]
    rw [show a - line 2 t = -(line 2 t - a) by ring, div_neg, neg_div, neg_neg]
    ring
  have houter (x : ℝ) (hx : x ∈ Ioi (1 / P)) :
      normalizer • (∫ t : ℝ, F t x) = (x : ℂ) ^ (a - 1) * Φ x := by
    have hxpos : 0 < x := hc.trans hx
    have heq (t : ℝ) : F t x =
        (x : ℂ) ^ (a - 1) * ((x : ℂ) ^ (-line 2 t) * M (line 2 t)) := by
      unfold F
      rw [show a - line 2 t - 1 = (a - 1) + -line 2 t by ring,
        cpow_add _ _ (ofReal_ne_zero.mpr hxpos.ne')]
      ring
    simp_rw [heq, integral_const_mul]
    rw [← mul_smul_comm]
    congr 1
    exact (Ginv.mellinInversion Φ hΦ 2).2 x hxpos
  have hcut : (∫ x, (x : ℂ) ^ (a - 1) * Φ x ∂ν) = M a := by
    change (∫ x in Ioi (1 / P), (x : ℂ) ^ (a - 1) * Φ x) =
      ∫ x : ℝ in Ioi 0, (x : ℂ) ^ (a - 1) * Φ x
    symm
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (Ioi_subset_Ioi hc.le)
    intro x hx
    have hx' : x ≤ 1 / P := le_of_not_gt hx.2
    have hsmall : 1 / P ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hP
    rw [image_eq_zero_of_notMem_tsupport (fun hmem => (not_lt_of_ge (hx'.trans hsmall)) (hs hmem).1),
      mul_zero]
  have hswap := congrArg (fun z : ℂ => normalizer • z) (integral_integral_swap hF)
  simp_rw [hinner, integral_const_mul] at hswap
  have hswap' : (P : ℂ) ^ (-a) *
      (normalizer • ∫ t : ℝ, (P : ℂ) ^ line 2 t * M (line 2 t) *
        (1 / (line 2 t - a))) = ∫ x, normalizer • (∫ t : ℝ, F t x) ∂ν := by
    simpa only [integral_smul, mul_smul_comm] using hswap
  clear hswap

  rw [integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono houter), hcut] at hswap'
  have hpz : (P : ℂ) ^ a ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hp.ne'))
  rw [cpow_neg, inv_mul_eq_iff_eq_mul₀ hpz] at hswap'
  exact hswap'

private theorem log_height (q : ℕ) [NeZero q] (t w : ℝ) :
    Real.log (2 * q * (3 + |t - w|)) ≤ Real.log (2 * q * (3 + |w|)) * (1 + |t|) := by
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  let X : ℝ := 2 * q * (3 + |w|)
  have hX : 4 ≤ X := by dsimp [X]; nlinarith [abs_nonneg w]
  have hXpos : 0 < X := by linarith
  have hlo : 1 ≤ Real.log X := by
    have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have hc := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hX
    have hfour : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [hfour] at hc
    norm_num at hl
    linarith
  have harg : 2 * (q : ℝ) * (3 + |t - w|) ≤ X * (1 + |t|) := by
    have htri := abs_sub t w
    dsimp [X]
    rw [mul_assoc (2 * (q : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [mul_nonneg (abs_nonneg t) (abs_nonneg w), abs_nonneg t]
  calc
    _ ≤ Real.log (X * (1 + |t|)) := Real.log_le_log (by positivity) harg
    _ = Real.log X + Real.log (1 + |t|) := Real.log_mul hXpos.ne' (by positivity)
    _ ≤ Real.log X * (1 + |t|) := by
      have hm := Real.log_le_sub_one_of_pos (show 0 < 1 + |t| by positivity)
      nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (abs_nonneg t)]

private theorem mangoldt_estimate (hStrip : StripDerivSpec.stripBoundStatement)
    (Δ : ℝ) (hΔ : 0 < Δ) (hΔmax : Δ ≤ WidthSpec.delta) {Φ : ℝ → ℂ}
    (hΦ : GinvSpec.IsMellinTest Φ) (hs : tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (P w : ℝ), 2 ≤ P →
      ‖mangoldtSum Φ χ P w - poleTerm Φ χ P w‖ ≤
        C * (P ^ (1 - WidthSpec.rho0 Δ) * Real.log (2 * q * (3 + |w|))) := by
  let b := 1 - WidthSpec.rho0 Δ
  have hWidth : 0 < WidthSpec.rho0 Δ ∧ WidthSpec.rho0 Δ < Δ := by
    unfold WidthSpec.rho0
    exact ⟨lt_min (by linarith) (by norm_num), (min_le_left _ _).trans_lt (by linarith)⟩
  have hb : b ≤ 2 := by dsimp [b]; linarith [hWidth.1]
  have hbΔ : 1 - Δ < b := by dsimp [b]; linarith [hWidth.2]
  obtain ⟨A, hA, hStrip⟩ := hStrip Δ hΔ hΔmax
  obtain ⟨B, hB, hM⟩ := Ginv.mellinRapidDecay Φ hΦ b 2 3
  let J : ℝ → ℝ := fun t => 1 / (1 + |t|) ^ 2
  have hJ : Integrable J := by
    simpa [J, Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |(_ : ℝ)|),
      Real.rpow_ofNat] using (integrable_one_add_norm (E := ℝ) (r := 2) (by simp))
  have hn : 0 ≤ normalizer := by unfold normalizer; positivity
  refine ⟨normalizer * A * B * (∫ t : ℝ, J t), by positivity, ?_⟩
  intro q _ χ P w hP
  have hp : 0 < P := by linarith
  let L := Real.log (2 * q * (3 + |w|))
  have hL : 0 ≤ L := by
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    exact Real.log_nonneg (by nlinarith [abs_nonneg w])
  obtain ⟨hR, hId, hBound⟩ := hStrip q χ
  let G : ℂ → ℂ := fun z => (P : ℂ) ^ z * GinvSpec.mellinTransform Φ z
  let F : ℂ → ℂ := fun z => G z * StripDerivSpec.regularizedDerivative χ (z - (w : ℂ) * I)
  have hPdiff : Differentiable ℂ (fun z : ℂ => (P : ℂ) ^ z) := by
    let : NeZero (P : ℂ) := ⟨ofReal_ne_zero.mpr hp.ne'⟩
    exact differentiable_const_cpow_of_neZero _
  have hG : Differentiable ℂ G := hPdiff.mul (mellin_differentiable hΦ hs)
  have hF (z : ℂ) (hz : b ≤ z.re) : DifferentiableAt ℂ F z := by
    apply hG.differentiableAt.mul
    apply DifferentiableAt.comp z (hR _ ?_) (by fun_prop)
    simpa using hbΔ.trans_le hz
  have hMajor (z : ℂ) (ha : b ≤ z.re) (hb' : z.re ≤ 2) :
      ‖F z‖ ≤ (A * B * P ^ z.re * L) * J z.im := by
    have hlog : Real.log (2 * q * (3 + |(z - (w : ℂ) * I).im|)) ≤ L * (1 + |z.im|) := by
      simpa [L] using log_height q z.im w
    have hreg : ‖StripDerivSpec.regularizedDerivative χ (z - (w : ℂ) * I)‖ ≤
        A * (L * (1 + |z.im|)) :=
      (hBound _ (by rwa [sub_re, mul_I_re, ofReal_im, neg_zero, sub_zero]) (by simpa using hb')).trans
        (mul_le_mul_of_nonneg_left hlog hA.le)
    simp only [F, G, norm_mul, norm_cpow_eq_rpow_re_of_pos hp]
    calc
      _ ≤ P ^ z.re * (B / (1 + |z.im|) ^ 3) * (A * (L * (1 + |z.im|))) := by
        gcongr
        exact hM z ha hb'
      _ = _ := by dsimp [J]; field_simp
  have hV (x : ℝ) (ha : b ≤ x) (hb' : x ≤ 2) : Integrable (fun t : ℝ => F (line x t)) := by
    refine (hJ.const_mul (A * B * P ^ x * L)).mono' ?_ ?_
    · apply Continuous.aestronglyMeasurable
      exact continuous_iff_continuousAt.mpr fun t =>
        (hF _ (by simpa using ha)).continuousAt.comp (by unfold line; fun_prop)
    · exact Eventually.of_forall fun t => by simpa using (hMajor (line x t) (by simpa) (by simpa))
  have hShift : (∫ t : ℝ, F (line b t)) = ∫ t : ℝ, F (line 2 t) := by
    refine vertical_shift hb (fun z ha _ => hF z ha) (D := A * B * P ^ (2 : ℝ) * L) ?_
    intro z ha hb'
    apply (hMajor z ha hb').trans
    have hPow : P ^ z.re ≤ P ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hb'
    simp only [J, div_eq_mul_inv, one_mul]
    gcongr
  let d : ℂ := if χ = 1 then 1 else 0
  have hPoleInt : Integrable (fun t : ℝ => G (line 2 t) * (d / (line 2 t - line 1 w))) := by
    have hM2 := (Ginv.mellinInversion Φ hΦ 2).1
    refine (hM2.norm.const_mul (P ^ (2 : ℝ) * ‖d‖)).mono' ?_ ?_
    · have hline : Continuous (line 2) := by unfold line; fun_prop
      exact ((hG.continuous.comp hline).mul (continuous_const.div (hline.sub continuous_const)
        (fun t => by
          intro ht
          have hre := congrArg Complex.re ht
          norm_num at hre))).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      have hden : 1 ≤ ‖line 2 t - line 1 w‖ := by
        simpa only [sub_re, line_re, show (2 : ℝ) - 1 = 1 by norm_num] using
          re_le_norm (line 2 t - line 1 w)
      simp only [G, norm_mul, norm_div, norm_cpow_eq_rpow_re_of_pos hp, line_re]
      calc
        _ ≤ (P ^ (2 : ℝ) * ‖GinvSpec.mellinTransform Φ (line 2 t)‖) * ‖d‖ := by
          gcongr
          exact div_le_self (norm_nonneg _) hden
        _ = _ := by unfold line; ring
  have hPole :
      normalizer • (∫ t : ℝ, G (line 2 t) * (d / (line 2 t - line 1 w))) =
        poleTerm Φ χ P w := by
    simp_rw [show ∀ t : ℝ, G (line 2 t) * (d / (line 2 t - line 1 w)) =
        d * (G (line 2 t) * (1 / (line 2 t - line 1 w))) by
          intro t; ring]
    rw [integral_const_mul, ← mul_smul_comm, pole_inversion hΦ hs hP]
    unfold poleTerm
    dsimp [line, d]
    ring
  have hsum := mangoldt_inversion hΦ hs χ hp w
  have hEq (t : ℝ) :
      G (line 2 t) * (-deriv χ.LFunction (line 2 t - (w : ℂ) * I) /
        χ.LFunction (line 2 t - (w : ℂ) * I)) =
      F (line 2 t) + G (line 2 t) * (d / (line 2 t - line 1 w)) := by
    have hne : line 2 t - (w : ℂ) * I ≠ 1 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    have hd := hId (line 2 t - (w : ℂ) * I) (by simpa using hbΔ.trans_le hb) (Or.inr hne)
    unfold F
    rw [hd, show line 2 t - (w : ℂ) * I - 1 = line 2 t - line 1 w by unfold line; simp only [ofReal_one]; ring]
    change _ = G _ * (_ - d / _) + G _ * (d / _)
    ring
  change normalizer • (∫ t : ℝ, G (line 2 t) *
    (-deriv χ.LFunction (line 2 t - (w : ℂ) * I) /
      χ.LFunction (line 2 t - (w : ℂ) * I))) = _ at hsum
  simp_rw [hEq] at hsum
  rw [integral_add (hV 2 hb le_rfl) hPoleInt, smul_add, hPole, ← hShift] at hsum
  rw [← hsum, add_sub_cancel_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
  have hInt : ‖∫ t : ℝ, F (line b t)‖ ≤ (A * B * P ^ b * L) * ∫ t : ℝ, J t := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    exact integral_mono (hV b le_rfl hb).norm (hJ.const_mul _) (fun t => by
      simpa using (hMajor (line b t) (by simp) (by simpa)))
  unfold b at hInt
  convert mul_le_mul_of_nonneg_left hInt hn using 1
  ring

/-- Count nonprime prime powers by their prime base and exponent. -/
private theorem prime_power_error {Φ : ℝ → ℂ} (hΦ : GinvSpec.IsMellinTest Φ)
    (hs : tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
      (P w : ℝ), 2 ≤ P →
      ‖PrimeKernelSpec.primeSum Φ χ P w - mangoldtSum Φ χ P w‖ ≤
        C * (Real.sqrt P * Real.log (2 * P) ^ 2) := by
  obtain ⟨B, hB⟩ := hΦ.2.1.exists_bound_of_continuous hΦ.1.continuous
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨18 * B / Real.log 2, by positivity, ?_⟩
  intro q _ χ P w hP
  have hp : 0 < P := by linarith
  let N := ⌊3 * P⌋₊
  let R := Finset.range (N + 1)
  let S := R.filter (fun n => IsPrimePow n ∧ ¬ n.Prime)
  let A (n : ℕ) : ℂ :=
    Φ ((n : ℝ) / P) * (Λ n : ℂ) * χ n * (n : ℂ) ^ ((w : ℂ) * I)
  let U (n : ℕ) : ℂ := if n.Prime then
    Φ ((n : ℝ) / P) * (Real.log n : ℂ) * χ n * (n : ℂ) ^ ((w : ℂ) * I)
    else 0
  have hvanish (n : ℕ) (hn : n ∉ R) : Φ ((n : ℝ) / P) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hn' : ¬ n ≤ N := by simpa [R, Nat.lt_succ_iff] using hn
    have : (n : ℝ) < 3 * P := (div_lt_iff₀ hp).mp (hs hmem).2
    exact hn' ((Nat.le_floor_iff (by positivity)).2 this.le)
  have hsum : mangoldtSum Φ χ P w - PrimeKernelSpec.primeSum Φ χ P w = ∑ n ∈ S, A n := by
    change (∑' n, A n) - (∑' n, U n) = _
    rw [tsum_eq_sum (s := R) (fun n hn => by simp [A, hvanish n hn]),
      tsum_eq_sum (s := R) (fun n hn => by simp [U, hvanish n hn]),
      ← Finset.sum_sub_distrib, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hp' : n.Prime
    · simp [A, U, hp', ArithmeticFunction.vonMangoldt_apply_prime hp']
    · by_cases hpow : IsPrimePow n
      · simp [U, hp', hpow]
      · simp [U, A, hp', hpow, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]
  have hN : (0 : ℕ) < N := by
    have h₁ : (1 : ℕ) ≤ N := (Nat.le_floor_iff (by positivity)).2 (by simp; linarith)
    omega
  let H := (Finset.range (⌊Real.sqrt (3 * P)⌋₊ + 1)).product
    (Finset.range (Nat.log 2 N + 1))
  have hcard : S.card ≤ H.card := by
    refine (Finset.card_le_card (t := H.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)) ?_).trans
      Finset.card_image_le
    intro n hn
    obtain ⟨hnR, hnp, hnprime⟩ := Finset.mem_filter.mp hn
    obtain ⟨k, hk, hkpos, p, _, rfl, hpprime⟩ := (isPrimePow_nat_iff_bounded_log n).mp hnp
    have hk2 : 2 ≤ k := by
      by_contra! hh
      have heq : k = 1 := by omega
      subst k
      exact hnprime (by simpa using hpprime)
    have hnle : p ^ k ≤ N := Finset.mem_range_succ_iff.mp hnR
    have hple : (p : ℝ) ≤ Real.sqrt (3 * P) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      have hpp : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hpprime.one_lt.le hk2
      exact (by exact_mod_cast hpp.trans hnle : (p : ℝ) ^ 2 ≤ (N : ℝ)).trans
        (Nat.floor_le (by positivity))
    exact Finset.mem_image.mpr ⟨(p, k), Finset.mem_product.mpr
      ⟨Finset.mem_range_succ_iff.mpr ((Nat.le_floor_iff (by positivity)).2 hple),
        Finset.mem_range_succ_iff.mpr (hk.trans (Nat.log_mono Nat.one_lt_two (by decide) hnle))⟩,
      rfl⟩
  have hln : Real.log (3 * P) ≤ 2 * Real.log (2 * P) := by
    rw [← show Real.log ((2 * P) ^ 2) = 2 * Real.log (2 * P) by rw [Real.log_pow]; norm_num]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hlog2P : Real.log 2 ≤ Real.log (2 * P) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hroot : (⌊Real.sqrt (3 * P)⌋₊ : ℝ) + 1 ≤ 3 * Real.sqrt P := by
    have hfl := Nat.floor_le (Real.sqrt_nonneg (3 * P))
    have h₁ : 1 ≤ Real.sqrt P := (Real.le_sqrt (by norm_num) hp.le).2 (by norm_num; linarith)
    have h₂ : Real.sqrt (3 * P) ≤ 2 * Real.sqrt P := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      gcongr
      exact (Real.sqrt_le_iff).2 (by norm_num)
    linarith
  have hexp : (Nat.log 2 N : ℝ) + 1 ≤ 3 * Real.log (2 * P) / Real.log 2 := by
    apply (le_div_iff₀ hlog2).2
    have hpows : (2 : ℝ) ^ Nat.log 2 N ≤ 3 * P :=
      (by exact_mod_cast Nat.pow_log_le_self 2 hN.ne' : (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ)).trans
        (Nat.floor_le (by positivity))
    have hl := Real.log_le_log (by positivity) hpows
    rw [Real.log_pow] at hl
    nlinarith
  have hCard : (S.card : ℝ) ≤ (3 * Real.sqrt P) * (3 * Real.log (2 * P) / Real.log 2) := by
    have hh : (S.card : ℝ) ≤ H.card := by exact_mod_cast hcard
    apply hh.trans
    have hr : H.card = (⌊Real.sqrt (3 * P)⌋₊ + 1) * (Nat.log 2 N + 1) :=
      (Finset.card_product _ _).trans (by simp)
    rw [hr, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul hroot hexp (by positivity) (by positivity)
  have hterm (n : ℕ) (hn : n ∈ S) : ‖A n‖ ≤ B * (2 * Real.log (2 * P)) := by
    obtain ⟨hnR, hpow, _⟩ := Finset.mem_filter.mp hn
    have hn0 : n ≠ 0 := fun heq => not_isPrimePow_zero (heq ▸ hpow)
    have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hnle : (n : ℝ) ≤ 3 * P :=
      (by exact_mod_cast Finset.mem_range_succ_iff.mp hnR : (n : ℝ) ≤ (N : ℝ)).trans
        (Nat.floor_le (by positivity))
    simp only [A, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ← Complex.ofReal_natCast,
      norm_cpow_eq_rpow_re_of_pos hnr, mul_I_re, ofReal_im, neg_zero, Real.rpow_zero, mul_one]
    have hΛ : Λ n ≤ 2 * Real.log (2 * P) :=
      ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log hnr hnle).trans hln)
    have hln0 : 0 ≤ Real.log (2 * P) := hlog2.le.trans hlog2P
    calc
      _ ≤ B * (2 * Real.log (2 * P)) * 1 := by
        gcongr <;> first | exact hB _ | exact χ.norm_le_one n
      _ = _ := mul_one _
  have hln0 : 0 ≤ Real.log (2 * P) := hlog2.le.trans hlog2P
  rw [← norm_sub_rev, hsum]
  calc
    _ ≤ ∑ n ∈ S, ‖A n‖ := norm_sum_le _ _
    _ ≤ (S.card : ℝ) * (B * (2 * Real.log (2 * P))) := by
      simpa using Finset.sum_le_sum hterm
    _ ≤ ((3 * Real.sqrt P) * (3 * Real.log (2 * P) / Real.log 2)) *
        (B * (2 * Real.log (2 * P))) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by ring

theorem smoothedEstimate_conditional
    (hStrip : StripDerivSpec.stripBoundStatement) : smoothedEstimateStatement := by
  intro Δ hΔ hΔmax Φ hΦ hc hs
  have hm := isMellinTest hΦ hc hs
  obtain ⟨A, hA, hMangoldt⟩ := mangoldt_estimate hStrip Δ hΔ hΔmax hm hs
  obtain ⟨B, hB, hPrime⟩ := prime_power_error hm hs
  refine ⟨max A B, hA.trans (le_max_left _ _), ?_⟩
  intro q _ χ P w hP
  calc
    _ ≤ ‖PrimeKernelSpec.primeSum Φ χ P w - mangoldtSum Φ χ P w‖ +
        ‖mangoldtSum Φ χ P w - poleTerm Φ χ P w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ B * (Real.sqrt P * Real.log (2 * P) ^ 2) +
        A * (P ^ (1 - WidthSpec.rho0 Δ) * Real.log (2 * q * (3 + |w|))) :=
      add_le_add (hPrime q χ P w hP) (hMangoldt q χ P w hP)
    _ ≤ _ := by
      rw [add_comm (B * _), mul_add (max A B)]
      have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
      have hlog : 0 ≤ Real.log (2 * q * (3 + |w|)) :=
        Real.log_nonneg (by nlinarith [abs_nonneg w])
      gcongr <;> first | exact le_max_left _ _ | exact le_max_right _ _

end

end LocalUniformity.PrimeKernel

theorem _root_.«LocalUniformity».«PrimeKernel».«poleDecay» : _root_.«LocalUniformity».«PrimeKernelSpec».«poleDecayStatement» :=
  @_root_.«LocalUniformity».«PrimeKernel».«poleDecay_conditional»
noncomputable def _root_.«LocalUniformity».«PrimeKernel».«primeSum» : _root_.«LocalUniformity».«PrimeKernelSpec».«primeSumType» :=
  @_root_.«LocalUniformity».«PrimeKernel».«primeSum_conditional»
theorem _root_.«LocalUniformity».«PrimeKernel».«smoothedEstimate» : _root_.«LocalUniformity».«PrimeKernelSpec».«smoothedEstimateStatement» :=
  @_root_.«LocalUniformity».«PrimeKernel».«smoothedEstimate_conditional» (@_root_.«LocalUniformity».«StripDeriv».«stripBound»)
