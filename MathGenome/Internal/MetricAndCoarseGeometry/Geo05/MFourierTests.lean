import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MPeriodic
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MTorusHaar
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MFourierTests
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open MeasureTheory UnitAddTorus Complex
open scoped ContDiff

namespace Geo05

private def fourierPhase (k : Fin 2 → ℤ) : E →L[ℝ] ℂ :=
  ∑ j, (2 * (Real.pi : ℂ) * I * (k j : ℂ)) •
    (ofRealCLM.comp (ContinuousLinearMap.proj j))

private theorem mFourier_proj (k : Fin 2 → ℤ) (x : E) :
    mFourier k (proj x) = exp (fourierPhase k x) := by
  simp only [mFourier, ContinuousMap.coe_mk, MTorusSpec.proj, fourier_coe_apply,
    ofReal_one, div_one, fourierPhase, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ofRealCLM_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, exp_sum]

/-- The real and imaginary parts of each integer Fourier character are valid smooth tests. -/
theorem isSmoothPeriodic_mFourier (k : Fin 2 → ℤ) :
    IsSmoothPeriodic (fun x => (mFourier k x).re) ∧
      IsSmoothPeriodic (fun x => (mFourier k x).im) := by
  have hs : ContDiff ℝ ∞ (fun x : E => mFourier k (proj x)) := by
    simp_rw [mFourier_proj]
    exact (fourierPhase k).contDiff.cexp
  exact ⟨reCLM.contDiff.comp hs, imCLM.contDiff.comp hs⟩

/-- Combine the real and imaginary periodic derivatives of the character. -/
theorem periodicPartial_mFourier (k : Fin 2 → ℤ) (i : Fin 2) (x : T) :
    ((periodicPartial (fun t => (mFourier k t).re) i x : ℝ) : ℂ) +
      ((periodicPartial (fun t => (mFourier k t).im) i x : ℝ) : ℂ) * I =
      (2 * (Real.pi : ℂ) * I * (k i : ℂ)) * mFourier k x := by
  let y := torusRepresentative x
  let D : E →L[ℝ] ℂ := mFourier k x • fourierPhase k
  have he : exp (fourierPhase k y) = mFourier k x := by
    rw [← mFourier_proj, proj_torusRepresentative]
  have hd : HasFDerivAt (fun z : E => mFourier k (proj z)) D y := by
    simp_rw [mFourier_proj]
    simpa only [he] using (fourierPhase k).hasFDerivAt.cexp (x := y)
  have hr := (reCLM.hasFDerivAt.comp y hd).fderiv
  have hi := (imCLM.hasFDerivAt.comp y hd).fderiv
  change (↑(fderiv ℝ (reCLM ∘ (fun z : E => mFourier k (proj z))) y (Pi.single i 1)) : ℂ) +
      ↑(fderiv ℝ (imCLM ∘ (fun z : E => mFourier k (proj z))) y (Pi.single i 1)) * I = _
  rw [hr, hi]
  change (↑(D (Pi.single i 1)).re : ℂ) + ↑(D (Pi.single i 1)).im * I = _
  rw [re_add_im]
  have hphase : fourierPhase k (Pi.single i 1) = 2 * (Real.pi : ℂ) * I * (k i : ℂ) := by
    simp only [fourierPhase, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, ofRealCLM_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  change mFourier k x * fourierPhase k (Pi.single i 1) = _
  rw [hphase, mul_comm]

private theorem integrable_mFourier_mul (k : Fin 2 → ℤ) {u : T → ℝ}
    (hu : Integrable u haar) : Integrable (fun x => mFourier k x * (u x : ℂ)) haar := by
  apply hu.ofReal.bdd_mul (c := 1) (mFourier k).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x =>
    ((mFourier k).norm_coe_le_norm x).trans (mFourier_norm (n := k)).le

private theorem integral_fourier_parts (z : T → ℂ) (u : T → ℝ)
    (h : Integrable (fun x => z x * (u x : ℂ)) haar) :
    (∫ x, z x * (u x : ℂ) ∂haar) =
      (↑(∫ x, u x * (z x).re ∂haar) : ℂ) + ↑(∫ x, u x * (z x).im ∂haar) * I := by
  simpa [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.mul_re,
    Complex.mul_im, mul_comm] using (integral_re_add_im h).symm

/-- The weak partial derivative has Fourier multiplier `2π I kᵢ`. -/
theorem mFourierCoeff_distributionalGradient (f : TorusL2) (G : TorusVectorL2)
    (h : HasDistributionalGradient f G) (k : Fin 2 → ℤ) (i : Fin 2) :
    mFourierCoeff (fun x => (WithLp.ofLp (G x) i : ℂ)) k =
      (2 * (Real.pi : ℂ) * I * (k i : ℂ)) * mFourierCoeff (fun x => (f x : ℂ)) k := by
  let a : ℂ := 2 * (Real.pi : ℂ) * I * (k i : ℂ)
  let z := mFourier (-k)
  let dz : T → ℂ := fun x => -a * z x
  let g : T → ℝ := fun x => WithLp.ofLp (G x) i
  have hg : Integrable g haar :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => ℝ) i).comp_memLp G).integrable (by norm_num)
  have hf : Integrable (⇑f) haar := (Lp.memLp f).integrable (by norm_num)
  have hgz : Integrable (fun x => z x * (g x : ℂ)) haar := integrable_mFourier_mul (-k) hg
  have hfz : Integrable (fun x => z x * (f x : ℂ)) haar := integrable_mFourier_mul (-k) hf
  have hfdz : Integrable (fun x => dz x * (f x : ℂ)) haar := by
    simpa only [dz, mul_assoc] using hfz.const_mul (-a)
  have hd (x : T) :
      (↑(periodicPartial (fun t => (z t).re) i x) : ℂ) +
        ↑(periodicPartial (fun t => (z t).im) i x) * I = dz x := by
    simpa only [z, dz, a, Pi.neg_apply, Int.cast_neg, mul_neg, neg_mul] using
      periodicPartial_mFourier (-k) i x
  have hre (x : T) : periodicPartial (fun t => (z t).re) i x = (dz x).re := by
    simpa [Complex.add_re, Complex.mul_re] using congrArg Complex.re (hd x)
  have him (x : T) : periodicPartial (fun t => (z t).im) i x = (dz x).im := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im (hd x)
  have hwre : (∫ x, g x * (z x).re ∂haar) = -(∫ x, f x * (dz x).re ∂haar) := by
    calc
      _ = -(∫ x, f x * periodicPartial (fun t => (z t).re) i x ∂haar) :=
        h _ (isSmoothPeriodic_mFourier (-k)).1 i
      _ = _ := by simp_rw [hre]
  have hwim : (∫ x, g x * (z x).im ∂haar) = -(∫ x, f x * (dz x).im ∂haar) := by
    calc
      _ = -(∫ x, f x * periodicPartial (fun t => (z t).im) i x ∂haar) :=
        h _ (isSmoothPeriodic_mFourier (-k)).2 i
      _ = _ := by simp_rw [him]
  change (∫ x, z x * (g x : ℂ) ∂haar) = a * (∫ x, z x * (f x : ℂ) ∂haar)
  calc
    _ = -(∫ x, dz x * (f x : ℂ) ∂haar) := by
      rw [integral_fourier_parts z g hgz, integral_fourier_parts dz f hfdz, hwre, hwim]
      simp only [ofReal_neg, neg_mul, neg_add_rev, add_comm]
    _ = _ := by
      simp only [dz, mul_assoc]
      rw [integral_const_mul, neg_mul, neg_neg]

/-- Fourier completeness determines the distributional gradient in the real vector `L²`. -/
theorem distributionalGradient_unique (f : TorusL2) (G H : TorusVectorL2)
    (hG : HasDistributionalGradient f G) (hH : HasDistributionalGradient f H) : G = H := by
  apply Lp.ext
  have hcoord (i : Fin 2) :
      ∀ᵐ x ∂haar, WithLp.ofLp (G x) i = WithLp.ofLp (H x) i := by
    let coordinate : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i)
    let g := coordinate.compLp G
    let h := coordinate.compLp H
    have hg : g =ᵐ[haar] fun x => (WithLp.ofLp (G x) i : ℂ) := coordinate.coeFn_compLp' G
    have hh : h =ᵐ[haar] fun x => (WithLp.ofLp (H x) i : ℂ) := coordinate.coeFn_compLp' H
    have coeff_congr (u v : T → ℂ) (huv : u =ᵐ[haar] v) (k : Fin 2 → ℤ) :
        mFourierCoeff u k = mFourierCoeff v k := by
      apply integral_congr_ae
      filter_upwards [huv] with x hx
      rw [hx]
    have hcoeff (k : Fin 2 → ℤ) : mFourierCoeff (⇑g) k = mFourierCoeff (⇑h) k := by
      rw [coeff_congr _ _ hg k, coeff_congr _ _ hh k,
        mFourierCoeff_distributionalGradient f G hG, mFourierCoeff_distributionalGradient f H hH]
    have heq : g = h := by
      have hs := hasSum_mFourier_series_L2 g
      change HasSum (fun k : Fin 2 → ℤ => mFourierCoeff (⇑g) k • mFourierLp 2 k) g at hs
      simp_rw [hcoeff] at hs
      exact hs.unique (hasSum_mFourier_series_L2 h)
    filter_upwards [hg, hh] with x hxg hxh
    have hx : g x = h x := congrArg (fun u : Lp ℂ 2 haar => u x) heq
    exact Complex.ofReal_injective (hxg.symm.trans (hx.trans hxh))
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  exact WithLp.ofLp_injective 2 (funext hx)

end Geo05
