import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.HigherDifferencesToBesov
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.HigherDifferenceNorm
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Young
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! A finite sum of squared difference factors is positive on the annulus.
Dividing by this sum expresses each positive-scale block as a finite sum
of convolutions of higher differences with uniformly integrable kernels. -/

open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace ContDiff

namespace FourierAN06.Scales.HigherDifference

open Specs.AN06.Fourier (Schwartz)
open AN06.Fourier (dot schwartzFourier schwartzFourier_apply schwartzFourierInv_apply
  integralFourier_apply integralFourierInv_apply)
open AN06.Fourier.Tempered (regularLp regularLp_apply fourier_apply)
open private positivePhase positivePhase_smooth from MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
open private eLpNorm_count_le_head_add_tail from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.HigherDifferenceNorm

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {d : ℕ}

local notation "dilate" => Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate

private def symbolSchwartz (a : CompactSymbol d) : Schwartz d :=
  a.compactSupport.toSchwartzMap a.smooth

private def symbolKernel (a : CompactSymbol d) : Schwartz d :=
  (schwartzFourier d).symm (symbolSchwartz a)

private theorem fourier_frequencyTest (a : CompactSymbol d) (x y : Euclidean d) :
    schwartzFourier d (frequencyTest a x) y = symbolKernel a (x - y) := by
  unfold symbolKernel
  rw [schwartzFourier_apply, schwartzFourierInv_apply, integralFourier_apply, integralFourierInv_apply]
  apply integral_congr_ae
  filter_upwards with ξ
  rw [frequencyTest_apply]
  change (positivePhase x ξ * a ξ) * _ = a ξ * _
  rw [mul_comm (positivePhase x ξ), mul_assoc]
  unfold positivePhase
  rw [← Complex.exp_add]
  congr 2
  rw [show dot ξ y = dot y ξ from real_inner_comm _ _]
  simp only [dot, Specs.AN06.Fourier.dot, inner_sub_left, Complex.ofReal_sub]
  ring

private theorem symbolKernel_dilate (a : CompactSymbol d) (j : ℕ) (x : Euclidean d) :
    symbolKernel (dilate a (j : ℤ)) x =
      (((2 : ℝ) ^ j) ^ d) • symbolKernel a ((2 : ℝ) ^ j • x) := by
  let b : ℝ := (2 : ℝ) ^ j
  have hb : 0 < b := by dsimp [b]; positivity
  change symbolKernel (dilate a (j : ℤ)) x = b ^ d • symbolKernel a (b • x)
  have hs (ξ : Euclidean d) : (dilate a (j : ℤ)) (b • ξ) = a ξ := by
    change a ((2 : ℝ) ^ (-(j : ℤ)) • (b • ξ)) = a ξ
    rw [zpow_neg, zpow_natCast, smul_smul, inv_mul_cancel₀ hb.ne', one_smul]
  have hphase (ξ : Euclidean d) : dot x (b • ξ) = dot (b • x) ξ := by
    simp [dot, Specs.AN06.Fourier.dot, inner_smul_left, inner_smul_right]
  simp only [symbolKernel, schwartzFourierInv_apply, integralFourierInv_apply]
  let g : Euclidean d → ℂ := fun ξ => dilate a (j : ℤ) ξ * positivePhase x ξ
  change (∫ ξ, g ξ ∂volume) = b ^ d • ∫ ξ, a ξ * positivePhase (b • x) ξ ∂volume
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclidean d)) g b
    (hR := hb.le)
  have hdim : Module.finrank ℝ (Euclidean d) = d := by
    simp [Euclidean, Specs.FourierAN06.Scales.HigherDifference.Euclidean]
  rw [hdim] at hscale
  have hg (ξ : Euclidean d) : g (b • ξ) = a ξ * positivePhase (b • x) ξ := by
    simp [g, hs, positivePhase, hphase]
  simp only [hg] at hscale
  rw [hscale, smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_smul]

private theorem symbolKernel_dilate_norm (a : CompactSymbol d) (j : ℕ) :
    eLpNorm (symbolKernel (dilate a (j : ℤ)) : Euclidean d → ℂ) 1 volume =
      eLpNorm (symbolKernel a : Euclidean d → ℂ) 1 volume := by
  let b : ℝ := (2 : ℝ) ^ j
  have hb : 0 < b := by dsimp [b]; positivity
  rw [eLpNorm_one_eq_lintegral_enorm (symbolKernel _).continuous.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm (symbolKernel _).continuous.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm (symbolKernel _).integrable,
    ← ofReal_integral_norm_eq_lintegral_enorm (symbolKernel _).integrable]
  congr 1
  have he (x : Euclidean d) :
      ‖symbolKernel (dilate a (j : ℤ)) x‖ = b ^ d * ‖symbolKernel a (b • x)‖ := by
    rw [symbolKernel_dilate]
    change ‖b ^ d • symbolKernel a (b • x)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hb.le d)]
  have hi :
      (∫ x, ‖symbolKernel (dilate a (j : ℤ)) x‖ ∂volume) =
        ∫ x, b ^ d * ‖symbolKernel a (b • x)‖ ∂volume :=
    integral_congr_ae (Eventually.of_forall he)
  rw [hi, integral_const_mul]
  let g : Euclidean d → ℝ := fun x => ‖symbolKernel a x‖
  change b ^ d * (∫ x, g (b • x) ∂volume) = ∫ x, g x ∂volume
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure (Euclidean d)) g b
    (hR := hb.le)
  have hdim : Module.finrank ℝ (Euclidean d) = d := by
    simp [Euclidean, Specs.FourierAN06.Scales.HigherDifference.Euclidean]
  rw [hdim] at hscale
  rw [hscale, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_mul]

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

private theorem blockFun_integral (a : CompactSymbol d) (f : EuclideanLp d p)
    (x : Euclidean d) :
    blockFun a (regularLp f) x = ∫ y, symbolKernel a (x - y) * f y ∂volume := by
  change AN06.Fourier.Tempered.fourier d (regularLp f) (frequencyTest a x) = _
  rw [AN06.Fourier.Tempered.fourier_apply, regularLp_apply]
  simp_rw [fourier_frequencyTest]

private theorem blockFun_eLpNorm_le (hd : 0 < d) (a : CompactSymbol d) (f : EuclideanLp d p) :
    eLpNorm (blockFun a (regularLp f)) p volume ≤
      eLpNorm (symbolKernel a : Euclidean d → ℂ) 1 volume * ‖f‖ₑ := by
  have he : blockFun a (regularLp f) =
      AN06.Convolution.convolution (symbolKernel a : Euclidean d → ℂ) (f : Euclidean d → ℂ) := by
    funext x
    rw [blockFun_integral]
    change (∫ y, symbolKernel a (x - y) * f y ∂volume) =
      ∫ y, symbolKernel a y * f (x - y) ∂volume
    have hsub (y : Euclidean d) : x - (x - y) = y := by abel
    simpa only [Function.comp_apply, hsub] using
      (integral_sub_left_eq_self (fun y => symbolKernel a (x - y) * f y) volume x).symm
  rw [he, Lp.enorm_def]
  exact (AN06.Convolution.young hd 1 p p le_rfl Fact.out Fact.out (by simp)
    _ _ ((symbolKernel a).memLp 1) (Lp.memLp f)).2.2
private theorem blockFun_translate (a : CompactSymbol d) (h : Euclidean d)
    (f : EuclideanLp d p) (x : Euclidean d) :
    blockFun a (regularLp (translate h f)) x = blockFun a (regularLp f) (x + h) := by
  rw [blockFun_integral, blockFun_integral]
  calc
    _ = ∫ y, symbolKernel a (x - y) * f (y + h) ∂volume := by
      apply integral_congr_ae
      filter_upwards [translate_ae h f] with y hy
      rw [hy]
    _ = _ := by
      have hadd (y : Euclidean d) : x + h - (y + h) = x - y := by abel
      simpa only [hadd] using
        (integral_add_right_eq_self (fun y => symbolKernel a (x + h - y) * f y) h)

private def mulSymbol (a : CompactSymbol d) (b : Euclidean d → ℂ)
    (hb : ContDiff ℝ (↑(⊤ : ℕ∞)) b) : CompactSymbol d where
  toFun ξ := a ξ * b ξ
  smooth := a.smooth.mul hb
  compactSupport := a.compactSupport.mul_right

private theorem blockFun_mul_translate_sub (a : CompactSymbol d) (h : Euclidean d)
    (f : EuclideanLp d p) (x : Euclidean d) :
    blockFun (mulSymbol a (fun ξ => positivePhase h ξ - 1)
      ((positivePhase_smooth h).sub contDiff_const)) (regularLp f) x =
      blockFun a (regularLp ((translate (p := p) h - 1) f)) x := by
  have ht : frequencyTest (mulSymbol a (fun ξ => positivePhase h ξ - 1)
      ((positivePhase_smooth h).sub contDiff_const)) x =
      frequencyTest a (x + h) - frequencyTest a x := by
    ext ξ
    simp only [sub_apply]
    change positivePhase x ξ * (a ξ * (positivePhase h ξ - 1)) =
      positivePhase (x + h) ξ * a ξ - positivePhase x ξ * a ξ
    have hphase : positivePhase (x + h) ξ = positivePhase x ξ * positivePhase h ξ := by
      unfold positivePhase
      rw [← Complex.exp_add]
      congr 1
      simp only [Specs.AN06.Fourier.dot, inner_add_left, Complex.ofReal_add]
      ring
    rw [hphase]
    ring
  let F := AN06.Fourier.Tempered.fourier d
  let u := regularLp (translate h f)
  let v := regularLp f
  let w := frequencyTest a x
  have hreg : regularLp ((translate (p := p) h - 1) f) = u - v :=
    map_sub regularLp (translate h f) f
  calc
    _ = F v (frequencyTest a (x + h) - w) :=
      congrArg (fun g : Schwartz d => F v g) ht
    _ = F v (frequencyTest a (x + h)) - F v w :=
      map_sub (F v) _ _
    _ = F u w - F v w :=
      congrArg (fun z : ℂ => z - F v w) (blockFun_translate a h f x).symm
    _ = F (u - v) w := by
      exact (congrArg (fun T : AN06.Fourier.Tempered.Distribution d => T w)
        (map_sub F u v)).symm
    _ = _ := congrArg (fun T : AN06.Fourier.Tempered.Distribution d => F T w) hreg.symm

private def differenceFactor (m : ℕ) (h : Euclidean d) (ξ : Euclidean d) : ℂ :=
  (positivePhase h ξ - 1) ^ m

private theorem differenceFactor_smooth (m : ℕ) (h : Euclidean d) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (differenceFactor m h) :=
  ((positivePhase_smooth h).sub contDiff_const).pow m

private theorem blockFun_mul_difference (a : CompactSymbol d) (m : ℕ) (h : Euclidean d)
    (f : EuclideanLp d p) (x : Euclidean d) :
    blockFun (mulSymbol a (differenceFactor m h) (differenceFactor_smooth m h))
      (regularLp f) x = blockFun a (regularLp (difference m h f)) x := by
  induction m generalizing a with
  | zero =>
    have ht : frequencyTest (mulSymbol a (differenceFactor 0 h)
        (differenceFactor_smooth 0 h)) x = frequencyTest a x := by
      ext ξ
      change positivePhase x ξ * (a ξ * (positivePhase h ξ - 1) ^ 0) = _
      rw [pow_zero, mul_one]
      rfl
    have hz : difference 0 h f = f := by
      have hzero : difference (p := p) 0 h = 1 := pow_zero _
      rw [hzero]
      rfl
    rw [hz]
    exact congrArg (fun v : Schwartz d =>
      AN06.Fourier.Tempered.fourier d (regularLp f) v) ht
  | succ m ih =>
    let b := mulSymbol a (fun ξ => positivePhase h ξ - 1)
      ((positivePhase_smooth h).sub contDiff_const)
    have ht : frequencyTest (mulSymbol a (differenceFactor (m + 1) h)
        (differenceFactor_smooth (m + 1) h)) x =
        frequencyTest (mulSymbol b (differenceFactor m h) (differenceFactor_smooth m h)) x := by
      ext ξ
      change positivePhase x ξ * (a ξ * (positivePhase h ξ - 1) ^ (m + 1)) =
        positivePhase x ξ * (a ξ * (positivePhase h ξ - 1) * (positivePhase h ξ - 1) ^ m)
      rw [pow_succ']
      ring
    calc
      _ = blockFun (mulSymbol b (differenceFactor m h) (differenceFactor_smooth m h))
          (regularLp f) x :=
        congrArg (fun v : Schwartz d =>
          AN06.Fourier.Tempered.fourier d (regularLp f) v) ht
      _ = blockFun b (regularLp (difference m h f)) x := ih b
      _ = blockFun a (regularLp ((translate (p := p) h - 1) (difference m h f))) x :=
        blockFun_mul_translate_sub a h (difference m h f) x
      _ = _ := by
        have hsucc : difference (m + 1) h f = (translate (p := p) h - 1) (difference m h f) := by
          change ((translate (p := p) h - 1) ^ (m + 1)) f = (translate (p := p) h - 1) (((translate (p := p) h - 1) ^ m) f)
          rw [pow_succ']
          rfl
        rw [hsucc]
/-- A coordinate step small enough that no nonzero coordinate on the annulus
can complete a full period. -/
private def coordinateStep (a : AnnularSymbol d) (i : Fin d) : Euclidean d :=
  (a.outerRadius + 1)⁻¹ • AN06.Fourier.coordinateBasis d i

private theorem norm_coordinateStep_le_one (a : AnnularSymbol d) (i : Fin d) :
    ‖coordinateStep a i‖ ≤ 1 := by
  have hR : 0 < a.outerRadius := a.innerRadius_pos.trans_le a.innerRadius_le_outerRadius
  rw [coordinateStep, norm_smul, OrthonormalBasis.norm_eq_one, mul_one,
    Real.norm_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

private theorem phase_ne_one (h ξ : Euclidean d) (hne : dot h ξ ≠ 0)
    (hsmall : |dot h ξ| < 1) : positivePhase h ξ ≠ 1 := by
  intro he
  unfold positivePhase at he
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp he
  have hcancel : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hc : ((dot h ξ : ℝ) : ℂ) = (n : ℂ) :=
    mul_left_cancel₀ hcancel (hn.trans (mul_comm _ _))
  have hr : dot h ξ = (n : ℝ) := by exact_mod_cast hc
  rw [hr, abs_lt] at hsmall
  have hn₁ : (-1 : ℤ) < n := by exact_mod_cast hsmall.1
  have hn₂ : n < (1 : ℤ) := by exact_mod_cast hsmall.2
  have hn₀ : n = 0 := by omega
  exact hne (by simp [hr, hn₀])

private def annularDivisor (a : AnnularSymbol d) (m : ℕ) (ξ : Euclidean d) : ℂ :=
  ∑ i : Fin d, differenceFactor m (coordinateStep a i) ξ *
    starRingEnd ℂ (differenceFactor m (coordinateStep a i) ξ)

private theorem annularDivisor_smooth (a : AnnularSymbol d) (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (annularDivisor a m) := by
  apply ContDiff.sum
  intro i _
  have hd := differenceFactor_smooth m (coordinateStep a i)
  exact hd.mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hd)

private theorem annularDivisor_ne_zero (a : AnnularSymbol d) (m : ℕ)
    {ξ : Euclidean d} (hξ : ξ ∈ tsupport a.toCompactSymbol.toFun) :
    annularDivisor a m ξ ≠ 0 := by
  obtain ⟨hinner, houter⟩ := a.support_subset hξ
  have hnorm : 0 < ‖ξ‖ := a.innerRadius_pos.trans_le hinner
  have hex : ∃ i : Fin d, ξ i ≠ 0 := by
    by_contra! h
    have hz : ξ = 0 := by
      ext i
      exact h i
    simp [hz] at hnorm
  obtain ⟨i, hi⟩ := hex
  have hR : 0 < a.outerRadius := hnorm.trans_le houter
  have hdot : dot (coordinateStep a i) ξ = (a.outerRadius + 1)⁻¹ * ξ i := by
    rw [show dot (coordinateStep a i) ξ = dot ξ (coordinateStep a i) from real_inner_comm _ _]
    change inner ℝ ξ ((a.outerRadius + 1)⁻¹ • AN06.Fourier.coordinateBasis d i) = _
    rw [real_inner_smul_right]
    congr 1
    exact AN06.Fourier.dot_coordinateBasis ξ i
  have ht : |dot (coordinateStep a i) ξ| < 1 := by
    rw [hdot, abs_mul, abs_of_nonneg (by positivity)]
    have hcoord : |ξ i| ≤ ‖ξ‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i
    calc
      _ ≤ (a.outerRadius + 1)⁻¹ * a.outerRadius :=
        mul_le_mul_of_nonneg_left (hcoord.trans houter) (by positivity)
      _ < 1 := by
        rw [← div_eq_inv_mul, div_lt_one (by positivity)]
        linarith
  have hfactor : differenceFactor m (coordinateStep a i) ξ ≠ 0 :=
    pow_ne_zero _ (sub_ne_zero.mpr (phase_ne_one _ _
      (hdot ▸ mul_ne_zero (by positivity) hi) ht))
  have hterm (k : Fin d) : differenceFactor m (coordinateStep a k) ξ *
      starRingEnd ℂ (differenceFactor m (coordinateStep a k) ξ) =
        ((‖differenceFactor m (coordinateStep a k) ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  simp only [annularDivisor, hterm, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
  have hpos : 0 < ‖differenceFactor m (coordinateStep a i) ξ‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr hfactor) _
  exact (hpos.trans_le (Finset.single_le_sum
    (fun k (_ : k ∈ Finset.univ) => sq_nonneg ‖differenceFactor m (coordinateStep a k) ξ‖)
    (Finset.mem_univ i))).ne'

/-- The quotient is smooth even at zeros of the divisor because the
annular symbol vanishes in a neighborhood of every such zero. -/
private def divideAnnular (a : AnnularSymbol d) (m : ℕ) : CompactSymbol d where
  toFun ξ := a ξ / annularDivisor a m ξ
  smooth := by
    rw [contDiff_iff_contDiffAt]
    intro ξ
    by_cases hξ : ξ ∈ tsupport a.toCompactSymbol.toFun
    · simp only [div_eq_mul_inv]
      exact a.smooth.contDiffAt.mul ((annularDivisor_smooth a m).contDiffAt.fun_inv
        (annularDivisor_ne_zero a m hξ))
    · apply (contDiffAt_const : ContDiffAt ℝ (↑(⊤ : ℕ∞)) (fun _ : Euclidean d => (0 : ℂ)) ξ)
        |>.congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport a.toCompactSymbol.toFun).isOpen_compl.mem_nhds hξ] with η hη
      have ha : a η = 0 := by
        by_contra h
        exact hη (subset_tsupport (f := a.toCompactSymbol.toFun) h)
      simp [ha]
  compactSupport := a.compactSupport.mono (by
    intro ξ hξ ha
    exact hξ (by change a ξ / annularDivisor a m ξ = 0; simp [show a ξ = 0 from ha]))

private def quotientSymbol (a : AnnularSymbol d) (m : ℕ) (i : Fin d) : CompactSymbol d :=
  mulSymbol (divideAnnular a m)
    (fun ξ => starRingEnd ℂ (differenceFactor m (coordinateStep a i) ξ))
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (differenceFactor_smooth m (coordinateStep a i)))

private theorem annular_factorization (a : AnnularSymbol d) (m : ℕ) (ξ : Euclidean d) :
    a ξ = ∑ i : Fin d, quotientSymbol a m i ξ * differenceFactor m (coordinateStep a i) ξ := by
  have hsum (i : Fin d) :
      quotientSymbol a m i ξ * differenceFactor m (coordinateStep a i) ξ =
        (a ξ / annularDivisor a m ξ) * (differenceFactor m (coordinateStep a i) ξ *
          starRingEnd ℂ (differenceFactor m (coordinateStep a i) ξ)) := by
    change ((a ξ / annularDivisor a m ξ) *
      starRingEnd ℂ (differenceFactor m (coordinateStep a i) ξ)) *
        differenceFactor m (coordinateStep a i) ξ = _
    ring
  simp only [hsum]
  rw [← Finset.mul_sum]
  change a ξ = (a ξ / annularDivisor a m ξ) * annularDivisor a m ξ
  by_cases hξ : a ξ = 0
  · simp [hξ]
  · exact (div_mul_cancel₀ _ (annularDivisor_ne_zero a m
      (subset_tsupport (f := a.toCompactSymbol.toFun) hξ))).symm

private theorem dyadicRadius_zpow (j : ℕ) :
    dyadicRadius j = (2 : ℝ) ^ (-(j : ℤ)) := by
  change (2 : ℝ)⁻¹ ^ j = _
  rw [zpow_neg, zpow_natCast, inv_pow]

private theorem factor_scaled (m : ℕ) (h ξ : Euclidean d) (t : ℝ) :
    differenceFactor m h (t • ξ) = differenceFactor m (t • h) ξ := by
  have he : dot h (t • ξ) = dot (t • h) ξ := by
    simp [dot, Specs.AN06.Fourier.dot, inner_smul_left, inner_smul_right]
  simp [differenceFactor, positivePhase, he]

private theorem annular_blockFun_eq_sum (a : AnnularSymbol d) (m j : ℕ)
    (f : EuclideanLp d p) :
    blockFun (dilate a.toCompactSymbol (j : ℤ)) (regularLp f) =
      ∑ i : Fin d, blockFun (dilate (quotientSymbol a m i) (j : ℤ))
        (regularLp (difference m (dyadicRadius j • coordinateStep a i) f)) := by
  let b (i : Fin d) := dilate (quotientSymbol a m i) (j : ℤ)
  let h (i : Fin d) := dyadicRadius j • coordinateStep a i
  have hs (ξ : Euclidean d) :
      dilate a.toCompactSymbol (j : ℤ) ξ =
        ∑ i : Fin d, b i ξ * differenceFactor m (h i) ξ := by
    simpa only [b, h, Specs.FourierAN06.Scales.CompactSymbol.dyadicDilate,
      ← dyadicRadius_zpow, factor_scaled] using
      annular_factorization a m (dyadicRadius j • ξ)
  have hEval (x : Euclidean d) :
      (∑ i : Fin d, blockFun (b i) (regularLp (difference m (h i) f))) x =
        ∑ i : Fin d, blockFun (b i) (regularLp (difference m (h i) f)) x :=
    Finset.sum_apply _ _ _
  funext x
  refine Eq.trans ?_ (hEval x).symm
  simp_rw [← blockFun_mul_difference]
  have ht :
      frequencyTest (dilate a.toCompactSymbol (j : ℤ)) x =
        ∑ i : Fin d, frequencyTest
          (mulSymbol (b i) (differenceFactor m (h i)) (differenceFactor_smooth m (h i))) x := by
    ext ξ
    rw [sum_apply]
    change positivePhase x ξ * dilate a.toCompactSymbol (j : ℤ) ξ =
      ∑ i : Fin d, positivePhase x ξ * (b i ξ * differenceFactor m (h i) ξ)
    rw [hs, Finset.mul_sum]
  let F := AN06.Fourier.Tempered.fourier d (regularLp f)
  change F (frequencyTest (dilate a.toCompactSymbol (j : ℤ)) x) =
    ∑ i : Fin d, F (frequencyTest
      (mulSymbol (b i) (differenceFactor m (h i)) (differenceFactor_smooth m (h i))) x)
  rw [ht, map_sum]

private def annularBound (a : AnnularSymbol d) (m : ℕ) : ℝ≥0∞ :=
  ∑ i : Fin d, eLpNorm (symbolKernel (quotientSymbol a m i) : Euclidean d → ℂ) 1 volume

private theorem annularBound_lt_top (a : AnnularSymbol d) (m : ℕ) : annularBound a m < (⊤ : ℝ≥0∞) := by
  exact ENNReal.sum_lt_top.mpr (fun i _ => ((symbolKernel (quotientSymbol a m i)).memLp 1).eLpNorm_lt_top)

private theorem annular_blockFun_eLpNorm_le (hd : 0 < d) (a : AnnularSymbol d)
    (m j : ℕ) (f : EuclideanLp d p) :
    eLpNorm (blockFun (dilate a.toCompactSymbol (j : ℤ)) (regularLp f)) p volume ≤
      annularBound a m * modulus m f (dyadicRadius j) := by
  have hr : 0 ≤ dyadicRadius j := by
    change 0 ≤ (2 : ℝ)⁻¹ ^ j
    positivity
  rw [annular_blockFun_eq_sum a m j f, annularBound, Finset.sum_mul]
  refine (eLpNorm_sum_le Fact.out).trans (Finset.sum_le_sum fun i _ => ?_)
  have hl : ‖dyadicRadius j • coordinateStep a i‖ ≤ dyadicRadius j := by
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact mul_le_of_le_one_right hr (norm_coordinateStep_le_one a i)
  have hm : ‖difference m (dyadicRadius j • coordinateStep a i) f‖ₑ ≤
      modulus m f (dyadicRadius j) :=
    le_iSup_of_le _ (le_iSup (fun _ : ‖dyadicRadius j • coordinateStep a i‖ ≤ dyadicRadius j =>
      ‖difference m (dyadicRadius j • coordinateStep a i) f‖ₑ) hl)
  exact (blockFun_eLpNorm_le hd _ _).trans (by
    rw [symbolKernel_dilate_norm]
    exact mul_le_mul_right hm _)

/-- Higher differences at scales at most one bound the Besov norm, including
the spatial and sequence supremum exponents. -/
theorem besovNorm_le_continuousNorm :
    Specs.FourierAN06.Scales.HigherDifference.besovNormLeContinuousNormType := by
  intro d hd r m s p q hp _hm hs _hsm hq
  obtain ⟨D, _, hDtop, hcomparison⟩ := seminorm_comparison s q hs.le hq
  let L := eLpNorm (symbolKernel r.low : Euclidean d → ℂ) 1 volume
  let H := annularBound r.annular m
  let C := 1 + L + H * D
  have hLtop : L < ⊤ := ((symbolKernel r.low).memLp 1).eLpNorm_lt_top
  have hHtop : H < ⊤ := annularBound_lt_top _ _
  refine ⟨C, le_self_add.trans le_self_add,
    ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hLtop⟩,
      ENNReal.mul_lt_top hHtop hDtop⟩, ?_⟩
  intro f
  let A (j : ℕ) := dyadicWeight s (j : ℤ) *
    eLpNorm (inhomogeneousBlockFun r j (regularLp f)) p volume
  let B (j : ℕ) := dyadicSample m s f (j + 1)
  let W := eLpNorm (weightedModulus m s f) q scaleMeasure
  have hhead : A 0 ≤ L * ‖f‖ₑ := by
    have hw : dyadicWeight s (0 : ℤ) = 1 := by simp [dyadicWeight, Specs.FourierAN06.Scales.dyadicWeight]
    change dyadicWeight s (0 : ℤ) * eLpNorm (blockFun r.low (regularLp f)) p volume ≤ _
    rw [hw, one_mul]
    exact blockFun_eLpNorm_le hd r.low f
  have htail (j : ℕ) : A (j + 1) ≤ H * B j := by
    have hcast : ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
    have hw : dyadicWeight s ((j : ℤ) + 1) =
        ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s)) := by
      dsimp [dyadicWeight, Specs.FourierAN06.Scales.dyadicWeight]
      rw [hcast, Int.cast_natCast]
    change dyadicWeight s ((j : ℤ) + 1) *
        eLpNorm (blockFun (dilate r.annular.toCompactSymbol ((j : ℤ) + 1)) (regularLp f))
          p volume ≤
      H * (ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s)) *
        modulus m f (dyadicRadius (j + 1)))
    rw [hw, hcast, mul_left_comm H]
    exact mul_le_mul_right (annular_blockFun_eLpNorm_le hd r.annular m (j + 1) f) _
  change eLpNorm A q Measure.count ≤ C * (‖f‖ₑ + W)
  calc
    _ ≤ A 0 + eLpNorm (fun j => A (j + 1)) q Measure.count :=
      eLpNorm_count_le_head_add_tail A hq
    _ ≤ L * ‖f‖ₑ + H * eLpNorm B q Measure.count := by
      apply add_le_add hhead
      refine (eLpNorm_mono_enorm (measurable_of_countable (fun j => A (j + 1))).aestronglyMeasurable
        (fun j => ?_)).trans_eq
        (eLpNorm_const_mul_ennreal (measurable_of_countable B).aestronglyMeasurable)
      simpa only [enorm_eq_self] using htail j
    _ ≤ L * ‖f‖ₑ + H * (D * W) :=
      add_le_add_right (mul_le_mul_right (hcomparison m f).2 H) _
    _ ≤ C * (‖f‖ₑ + W) := by
      rw [← mul_assoc H, mul_add]
      exact add_le_add (mul_le_mul_left (le_add_self.trans le_self_add) _)
        (mul_le_mul_left le_add_self _)

end

end FourierAN06.Scales.HigherDifference
