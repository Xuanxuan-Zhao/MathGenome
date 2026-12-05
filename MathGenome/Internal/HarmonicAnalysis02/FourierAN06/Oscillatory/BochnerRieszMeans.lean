import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.BochnerRieszMeans
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszShells
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszNecessity
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RieszThorin
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.FunctionSpaces.ScalarLpDuality
import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.ApproximateRecovery
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

open MeasureTheory Set Filter Metric
open scoped ContDiff Convolution ENNReal FourierTransform NNReal Pointwise SchwartzMap Topology

namespace FourierAN06.Oscillatory

open BochnerRieszSpec (Space)
open BochnerRieszMeansSpec
open BochnerRieszShellSpec (convolve lowCutoff lowSymbol highSymbol highKernel shellKernel
  IsShellCutoff)

noncomputable section

open private integrable_multiplier ballWeight_nonneg ballWeight_le_one multiplier_eq
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszKernel
open private lowCutoff_eq_one lowCutoff_eq_zero lowSchwartz highSymbol_integrable shellSchwartz
  highKernel_smooth highKernel_sub highKernel_decay highKernel_radial dilateSchwartz fourier_dilate
  eLpNorm_dilate schwartz_fourier_eLpNorm_two convolve_congr_right
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszShells
open private continuous_action contDiff_kernel
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszNecessity

def bochnerRieszMeanOnSchwartz : BochnerRieszMeansSpec.actionType := action

private lemma threshold_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ threshold n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact div_nonneg (by linarith) (by positivity)

private lemma action_unit (δ : ℝ) {n : ℕ} (f : 𝓢(Space n, ℂ)) :
    action δ ⟨1, zero_lt_one⟩ f = BochnerRieszNecessitySpec.action δ f := by
  simp [BochnerRieszMeansSpec.action, BochnerRieszNecessitySpec.action]

theorem bochnerRiesz_failureAtUnitRadius : failureAtUnitRadius := by
  intro n hn δ hδ p hp hc h
  apply bochnerRiesz_unboundedOnSchwartz n hn δ ((threshold_nonneg hn).trans hδ.le) p hp hc
  simpa only [action_unit] using h

private lemma multiplier_norm_le_one {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (ξ : Space n) :
    ‖BochnerRieszSpec.multiplier δ ξ‖ ≤ 1 := by
  rw [multiplier_eq, Complex.norm_real, Real.norm_of_nonneg (ballWeight_nonneg _ _)]
  exact ballWeight_le_one hδ (sq_nonneg _)

private lemma inverse_dilate {n : ℕ} (f : Space n → ℂ) {t : ℝ} (ht : 0 < t)
    (ξ : Space n) :
    𝓕⁻ (fun x : Space n => f (t • x)) ξ =
      (((t ^ n)⁻¹ : ℝ) : ℂ) * 𝓕⁻ f (t⁻¹ • ξ) := by
  simp only [Real.fourierInv_eq_fourier_neg, fourier_dilate f ht, smul_neg]

private lemma inverse_const_mul {n : ℕ} (c : ℂ) (f : Space n → ℂ) (x : Space n) :
    𝓕⁻ (fun ξ => c * f ξ) x = c * 𝓕⁻ f x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_const_mul]
  apply integral_congr_ae
  refine .of_forall fun ξ => ?_
  change ((𝐞 (inner ℝ ξ x) : Circle) : ℂ) * (c * f ξ) =
    c * (((𝐞 (inner ℝ ξ x) : Circle) : ℂ) * f ξ)
  ring

private lemma inverse_add {n : ℕ} {f g : Space n → ℂ} (hf : Integrable f) (hg : Integrable g)
    (x : Space n) :
    𝓕⁻ (fun ξ => f ξ + g ξ) x = 𝓕⁻ f x + 𝓕⁻ g x := by
  simp only [Real.fourierInv_eq_fourier_neg, Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff (-x)).2 hf)
    ((Real.fourierIntegral_convergent_iff (-x)).2 hg)

private lemma inverse_mul_fourier {n : ℕ} {m : Space n → ℂ} (hm : Integrable m)
    (f : 𝓢(Space n, ℂ)) :
    𝓕⁻ (fun ξ => m ξ * 𝓕 (f : Space n → ℂ) ξ) = convolve (𝓕⁻ m) f := by
  funext x
  let F (z : Space n × Space n) : ℂ :=
    ((𝐞 (inner ℝ z.1 (x - z.2)) : Circle) : ℂ) * (m z.1 * f z.2)
  have hF : Integrable F (volume.prod volume) := by
    have hprod : Integrable (fun z : Space n × Space n => m z.1 * f z.2)
        (volume.prod volume) := hm.mul_prod (f.integrable (μ := volume))
    refine hprod.mono ?_ (.of_forall fun z => ?_)
    · have hc : Continuous (fun z : Space n × Space n =>
          ((𝐞 (inner ℝ z.1 (x - z.2)) : Circle) : ℂ)) :=
        continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
      exact hc.aestronglyMeasurable.mul hprod.1
    · simp [F, Circle.norm_coe]
  calc
    _ = ∫ ξ, ∫ y, F (ξ, y) := by
      rw [Real.fourierInv_eq]
      apply integral_congr_ae
      refine .of_forall fun ξ => ?_
      change ((𝐞 (inner ℝ ξ x) : Circle) : ℂ) * (m ξ * 𝓕 (f : Space n → ℂ) ξ) = _
      rw [Real.fourier_eq]
      change ((𝐞 (inner ℝ ξ x) : Circle) : ℂ) *
        (m ξ * ∫ y, ((𝐞 (-inner ℝ y ξ) : Circle) : ℂ) * f y) = _
      rw [← mul_assoc, ← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      dsimp [F]
      rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul,
        real_inner_comm ξ y]
      ring
    _ = ∫ y, ∫ ξ, F (ξ, y) := integral_integral_swap hF
    _ = ∫ y, (𝓕⁻ m (x - y)) * f y := by
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      change (∫ ξ, F (ξ, y)) = 𝓕⁻ m (x - y) * f y
      rw [Real.fourierInv_eq]
      change (∫ ξ, F (ξ, y)) =
        (∫ ξ, ((𝐞 (inner ℝ ξ (x - y)) : Circle) : ℂ) * m ξ) * f y
      rw [← integral_mul_const]
      apply integral_congr_ae
      exact .of_forall fun ξ => (mul_assoc _ _ _).symm
    _ = _ := by
      change (∫ y, 𝓕⁻ m (x - y) * f y) = ∫ y, 𝓕⁻ m y * f (x - y)
      simpa only [sub_sub_cancel] using
        (integral_sub_left_eq_self (fun y => 𝓕⁻ m y * f (x - y)) x (μ := volume))

private lemma action_convolve {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (R : Radius) (f : 𝓢(Space n, ℂ)) :
    action δ R f = convolve (𝓕⁻ (fun ξ : Space n =>
      BochnerRieszSpec.multiplier δ ((R : ℝ)⁻¹ • ξ))) f :=
  inverse_mul_fourier ((integrable_multiplier n hδ).comp_smul (inv_ne_zero R.2.ne')) f

private lemma action_dilate {n : ℕ} (δ : ℝ) (R : Radius) (f : 𝓢(Space n, ℂ)) :
    action δ R f = fun x => (action δ ⟨1, zero_lt_one⟩
      (dilateSchwartz f (inv_ne_zero R.2.ne'))) ((R : ℝ) • x) := by
  let r : ℝ := R
  have hr : 0 < r := R.2
  let a (ξ : Space n) := BochnerRieszSpec.multiplier δ ξ * 𝓕 (f : Space n → ℂ) (r • ξ)
  have h₁ : (fun ξ : Space n => BochnerRieszSpec.multiplier δ (r⁻¹ • ξ) *
      𝓕 (f : Space n → ℂ) ξ) = fun ξ => a (r⁻¹ • ξ) := by
    funext ξ
    simp [a, smul_smul, mul_inv_cancel₀ hr.ne']
  have h₂ : (fun ξ : Space n => BochnerRieszSpec.multiplier δ ξ *
      𝓕 (dilateSchwartz f (inv_ne_zero hr.ne') : Space n → ℂ) ξ) =
      fun ξ => ((r ^ n : ℝ) : ℂ) * a ξ := by
    funext ξ
    change BochnerRieszSpec.multiplier δ ξ * 𝓕 (fun x => f (r⁻¹ • x)) ξ = _
    rw [fourier_dilate _ (inv_pos.mpr hr), inv_pow, inv_inv, inv_inv]
    dsimp [a]
    ring
  funext x
  unfold BochnerRieszMeansSpec.action
  simp only [inv_one, one_smul]
  rw [h₁, h₂, inverse_dilate a (inv_pos.mpr hr), inverse_const_mul, inv_pow, inv_inv, inv_inv]

private lemma failure_of_uniform {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : threshold n < δ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hcrit : δ ≤ criticalIndex n p) :
    ¬ ∃ B, UniformRealization (n := n) δ p B := by
  rintro ⟨B, ⟨C, hC, hB⟩, hagree⟩
  apply bochnerRiesz_failureAtUnitRadius n hn δ hδ p Fact.out hcrit
  let D : ℝ≥0 := ⟨C, hC⟩
  refine ⟨D, fun f => ?_⟩
  let R : Radius := ⟨1, zero_lt_one⟩
  let g := B R (f.toLp p volume)
  rw [← eLpNorm_congr_ae (hagree R f)]
  change eLpNorm (g : Space n → ℂ) p volume ≤ _
  rw [← Lp.enorm_def, ← eLpNorm_congr_ae (SchwartzMap.coeFn_toLp f p volume),
    ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm]
  have hCast : (D : ℝ≥0∞) = ENNReal.ofReal C := (ENNReal.ofReal_eq_coe_nnreal hC).symm
  rw [hCast, ← ENNReal.ofReal_mul hC]
  have hh : ‖g‖ ≤ C * ‖f.toLp p volume‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (hB R) (norm_nonneg _))
  exact ENNReal.ofReal_le_ofReal hh

private lemma young_convolution {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {k f : Space n → ℂ} (hk : Integrable k) (hf : MemLp f p volume) :
    (∀ᵐ x ∂volume, ConvolutionExistsAt k f x (ContinuousLinearMap.mul ℂ ℂ) volume) ∧
    MemLp (convolve k f) p volume ∧
    eLpNorm (convolve k f) p volume ≤ eLpNorm k 1 volume * eLpNorm f p volume :=
  AN06.Convolution.young hn 1 p p le_rfl hp hp (by simp) k f
    (memLp_one_iff_integrable.mpr hk) hf

private def convolutionLp {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : Space n → ℂ) (hk : Integrable k) : ComplexLp n p →L[ℂ] ComplexLp n p := by
  let h (f : ComplexLp n p) := young_convolution hn (Fact.out : 1 ≤ p) hk (Lp.memLp f)
  let T (f : ComplexLp n p) : ComplexLp n p :=
    (h f).2.1.toLp (convolve k f)
  have hT (f : ComplexLp n p) : (T f : Space n → ℂ) =ᵐ[volume] convolve k f :=
    MemLp.coeFn_toLp _
  let L : ComplexLp n p →ₗ[ℂ] ComplexLp n p :=
    { toFun := T
      map_add' := fun f g => by
        apply Lp.ext
        have he := convolve_congr_right k (Lp.coeFn_add f g)
        filter_upwards [hT (f + g), hT f, hT g, Lp.coeFn_add (T f) (T g),
          (h f).1, (h g).1] with x hfg hf hg hadd hfx hgx
        change T (f + g) x = (T f + T g : ComplexLp n p) x
        rw [hfg, hadd, Pi.add_apply, hf, hg, he]
        exact hfx.distrib_add hgx
      map_smul' := fun c f => by
        apply Lp.ext
        have he := convolve_congr_right k (Lp.coeFn_smul c f)
        filter_upwards [hT (c • f), hT f, Lp.coeFn_smul c (T f)] with x hcf hf hsmul
        change T (c • f) x = (c • T f : ComplexLp n p) x
        rw [hcf, hsmul, Pi.smul_apply, hf, he]
        exact congrFun convolution_smul x }
  refine L.mkContinuous (eLpNorm k 1 volume).toReal (fun f => ?_)
  change ‖T f‖ ≤ _
  rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hk).eLpNorm_ne_top
      (Lp.memLp f).eLpNorm_ne_top) (h f).2.2

private lemma convolutionLp_apply {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {k : Space n → ℂ} (hk : Integrable k) (f : ComplexLp n p) :
    (convolutionLp hn k hk f : Space n → ℂ) =ᵐ[volume] convolve k f :=
  MemLp.coeFn_toLp (young_convolution hn Fact.out hk (Lp.memLp f)).2.1

private lemma convolutionLp_opNorm_le {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {k : Space n → ℂ} (hk : Integrable k) :
    ‖convolutionLp (p := p) hn k hk‖ ≤ (eLpNorm k 1 volume).toReal := by
  apply ContinuousLinearMap.opNorm_le_bound _ ENNReal.toReal_nonneg
  intro f
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (convolutionLp_apply hn hk f),
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr hk).eLpNorm_ne_top
      (Lp.memLp f).eLpNorm_ne_top)
    (young_convolution hn Fact.out hk (Lp.memLp f)).2.2

private lemma kernel_integrable {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : ((n : ℝ) - 1) / 2 < δ) :
    Integrable (BochnerRieszSpec.kernel (n := n) δ) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ₀ : 0 ≤ δ := by linarith
  obtain ⟨C, hC, hbound⟩ := (bochnerRieszKernel_sizeAndOscillation n hn δ hδ₀).2.2.2
  have hdim : (Module.finrank ℝ (Space n) : ℝ) < δ + ((n : ℝ) - 1) / 2 + 1 := by
    rw [finrank_euclideanSpace_fin]
    linarith
  refine ((integrable_one_add_norm (μ := volume) hdim).const_mul C).mono'
    ((contDiff_kernel hδ₀).continuous.aestronglyMeasurable) (.of_forall fun x => ?_)
  change ‖BochnerRieszSpec.kernel δ x‖ ≤ C * (1 + ‖x‖) ^ (-(δ + ((n : ℝ) - 1) / 2 + 1))
  rw [show -(δ + ((n : ℝ) - 1) / 2 + 1) = -(δ + ((n : ℝ) - 1) / 2) - 1 by ring]
  exact hbound x

private lemma scaled_kernel_norm {n : ℕ} {k : Space n → ℂ} (hk : Integrable k) (R : Radius) :
    eLpNorm (fun x => ((R : ℝ) ^ n : ℝ) • k ((R : ℝ) • x)) 1 volume =
      eLpNorm k 1 volume := by
  let r : ℝ := R
  have hr : 0 < r := R.2
  have hi : Integrable (fun x => r ^ n • k (r • x)) :=
    ((hk.comp_smul hr.ne').smul (r ^ n) : Integrable (_ • _) volume)
  rw [eLpNorm_one_eq_lintegral_enorm hi.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_enorm hk.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hi, ← ofReal_integral_norm_eq_lintegral_enorm hk]
  congr 1
  simp_rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr.le n)]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x => ‖k x‖) r (hR := hr.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]

private lemma uniform_of_integrable_kernel {n : ℕ} (hn : 2 ≤ n) {δ : ℝ}
    (hδ : 0 ≤ δ) (hk : Integrable (BochnerRieszSpec.kernel (n := n) δ))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    ∃ B, UniformRealization (n := n) δ p B := by
  let k := BochnerRieszSpec.kernel (n := n) δ
  let kR (R : Radius) (x : Space n) := ((R : ℝ) ^ n : ℝ) • k ((R : ℝ) • x)
  have hi (R : Radius) : Integrable (kR R) :=
    ((hk.comp_smul R.2.ne').smul ((R : ℝ) ^ n) : Integrable (_ • _) volume)
  let B (R : Radius) := convolutionLp (p := p) (by omega) (kR R) (hi R)
  refine ⟨B, ⟨(eLpNorm k 1 volume).toReal, ENNReal.toReal_nonneg, fun R => ?_⟩,
    fun R f => ?_⟩
  · exact (convolutionLp_opNorm_le (by omega) (hi R)).trans_eq
      (congrArg ENNReal.toReal (scaled_kernel_norm hk R))
  · have he : 𝓕⁻ (fun ξ : Space n => BochnerRieszSpec.multiplier δ ((R : ℝ)⁻¹ • ξ)) =
        kR R := by
      funext x
      rw [inverse_dilate _ (inv_pos.mpr R.2), inv_pow, inv_inv, inv_inv]
      rfl
    rw [action_convolve hδ, he]
    exact (convolutionLp_apply (by omega) (hi R) _).trans
      (.of_forall (congrFun (convolve_congr_right _ (SchwartzMap.coeFn_toLp f p volume))))

private def spatialCutoff {n : ℕ} (x : Space n) : ℂ := (lowCutoff x : ℂ)

private lemma spatialCutoff_smooth {n : ℕ} : ContDiff ℝ ∞ (spatialCutoff (n := n)) :=
  Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))

private lemma spatialCutoff_norm_le_one {n : ℕ} (x : Space n) : ‖spatialCutoff x‖ ≤ 1 := by
  rw [spatialCutoff, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ lowCutoff x from Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private def spatialSchwartz (n : ℕ) : 𝓢(Space n, ℂ) :=
  (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space n) (3 / 4))
    (fun x hx => by
      by_contra h
      apply hx
      rw [mem_closedBall, dist_zero_right, not_le] at h
      simp [spatialCutoff, lowCutoff_eq_zero h.le])).toSchwartzMap spatialCutoff_smooth

private def annularCutoff {n : ℕ} (x : Space n) : ℂ :=
  spatialCutoff x - spatialCutoff ((2 : ℝ) • x)

private lemma annularCutoff_isShell {n : ℕ} : IsShellCutoff (annularCutoff (n := n)) := by
  refine ⟨spatialCutoff_smooth.sub (spatialCutoff_smooth.comp (contDiff_const_smul _)),
    ?_, 1 / 4, 3 / 4, by norm_num, by norm_num, ?_⟩
  · intro x y hxy
    simp [annularCutoff, spatialCutoff, lowCutoff, norm_smul, hxy]
  · intro x hx
    have hd : ‖(2 : ℝ) • x‖ = 2 * ‖x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    rcases hx with hx | hx
    · have hx₁ : ‖x‖ ≤ 1 / 2 := by linarith
      have hx₂ : ‖(2 : ℝ) • x‖ ≤ 1 / 2 := by rw [hd]; linarith
      simp [annularCutoff, spatialCutoff, lowCutoff_eq_one hx₁, lowCutoff_eq_one hx₂]
    · have hx₂ : 3 / 4 ≤ ‖(2 : ℝ) • x‖ := by rw [hd]; linarith
      simp [annularCutoff, spatialCutoff, lowCutoff_eq_zero hx.le, lowCutoff_eq_zero hx₂]

private def truncatedHigh {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) : 𝓢(Space n, ℂ) := by
  let c := (2 : ℝ) ^ N
  have hc : 0 < c := pow_pos (by norm_num) _
  let k (x : Space n) := spatialCutoff (c⁻¹ • x) * highKernel δ x
  have hs : Function.support k ⊆ closedBall 0 ((3 / 4) * c) := by
    intro x hx
    by_contra h
    rw [mem_closedBall, dist_zero_right, not_le] at h
    have h' : 3 / 4 ≤ ‖c⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← div_eq_inv_mul]
      exact (le_div_iff₀ hc).2 h.le
    apply hx
    simp [k, spatialCutoff, lowCutoff_eq_zero h']
  exact (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs).toSchwartzMap
    ((spatialCutoff_smooth.comp (contDiff_const_smul _)).mul (highKernel_smooth n hδ))

private lemma truncatedHigh_apply {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (x : Space n) :
    truncatedHigh hδ N x = spatialCutoff (((2 : ℝ) ^ N)⁻¹ • x) * highKernel δ x :=
  rfl

private lemma truncatedHigh_succ {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (x : Space n) :
    truncatedHigh hδ (N + 1) x =
      truncatedHigh hδ N x + shellKernel δ annularCutoff (N + 1) x := by
  have he : (2 : ℝ) • (((2 : ℝ) ^ (N + 1))⁻¹ • x) = ((2 : ℝ) ^ N)⁻¹ • x := by
    rw [smul_smul, pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  simp only [truncatedHigh_apply, shellKernel, annularCutoff, he]
  ring

-- The annular cutoffs telescope to the dilated spatial cutoff on the high-frequency kernel.
private def truncatedKernel {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) : 𝓢(Space n, ℂ) :=
  𝓕⁻ (lowSchwartz n δ) + truncatedHigh hδ N

private def partialOutput {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (f : 𝓢(Space n, ℂ)) :
    𝓢(Space n, ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (truncatedKernel hδ N) f

private lemma partialOutput_apply {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ)
    (f : 𝓢(Space n, ℂ)) :
    (partialOutput hδ N f : Space n → ℂ) = convolve (truncatedKernel hδ N) f :=
  funext (SchwartzMap.convolution_apply _ _ _)

private lemma partialOutput_tendsto {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    (f : 𝓢(Space n, ℂ)) (x : Space n) :
    Tendsto (fun N => partialOutput hδ N f x) atTop
      (𝓝 (action δ ⟨1, zero_lt_one⟩ f x)) := by
  have hk (y : Space n) : ∀ᶠ N : ℕ in atTop,
      truncatedKernel hδ N y = BochnerRieszSpec.kernel δ y := by
    have ht : Tendsto (fun N : ℕ => ((2 : ℝ) ^ N)⁻¹ • y) atTop (𝓝 0) := by
      simpa only [inv_pow, zero_smul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one
          (by norm_num : 0 ≤ (2 : ℝ)⁻¹) (by norm_num)).smul_const y
    have hb : ∀ᶠ N : ℕ in atTop, ‖((2 : ℝ) ^ N)⁻¹ • y‖ < 1 / 2 :=
      (tendsto_order.mp ht.norm).2 _ (by simp)
    filter_upwards [hb] with N hN
    change (𝓕⁻ (lowSchwartz n δ) : 𝓢(Space n, ℂ)) y +
      truncatedHigh hδ N y = _
    rw [truncatedHigh_apply, spatialCutoff, lowCutoff_eq_one hN.le, Complex.ofReal_one,
      one_mul, highKernel_sub n hδ]
    abel
  obtain ⟨L, _, hL⟩ := (𝓕⁻ (lowSchwartz n δ) : 𝓢(Space n, ℂ)).decay 0 0
  obtain ⟨H, hH, hK⟩ := highKernel_decay n hn hδ
  have hdec (y : Space n) : ‖highKernel δ y‖ ≤ H := by
    refine (hK y).trans (mul_le_of_le_one_right hH ?_)
    apply Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hbound (N : ℕ) (y : Space n) : ‖truncatedKernel hδ N y‖ ≤ L + H := by
    change ‖(𝓕⁻ (lowSchwartz n δ) : 𝓢(Space n, ℂ)) y + truncatedHigh hδ N y‖ ≤ _
    refine (norm_add_le _ _).trans (add_le_add (by simpa using hL y) ?_)
    rw [truncatedHigh_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spatialCutoff_norm_le_one _)).trans (hdec y)
  simp only [partialOutput_apply, action_convolve hδ, inv_one, one_smul]
  change Tendsto (fun N : ℕ => ∫ y, truncatedKernel hδ N y * f (x - y))
    atTop (𝓝 (∫ y, BochnerRieszSpec.kernel δ y * f (x - y)))
  refine tendsto_integral_of_dominated_convergence (fun y => (L + H) * ‖f (x - y)‖)
    (fun N => (by fun_prop : Continuous (fun y => truncatedKernel hδ N y * f (x - y))).aestronglyMeasurable)
    ((((volume : Measure (Space n)).measurePreserving_sub_left x).integrable_comp_of_integrable
      (f.integrable (μ := volume))).norm.const_mul (L + H))
    (fun N => .of_forall fun y => ?_) (.of_forall fun y => ?_)
  · change ‖truncatedKernel hδ N y * f (x - y)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound N y) (norm_nonneg _)
  · exact tendsto_const_nhds.congr' ((hk y).mono fun N hN => congrArg (· * f (x - y)) hN.symm)

private lemma partialOutput_small_p {n : ℕ} (hn : 2 ≤ n) {δ p : ℝ} (hδ : 0 ≤ δ)
    (hp : 1 ≤ p) (hTS : p ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3))
    (hcrit : (n : ℝ) * (1 / p - 1 / 2) - 1 / 2 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f : 𝓢(Space n, ℂ)),
      eLpNorm (partialOutput hδ N f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C₂, Cp, hC₂, hCp, hShell⟩ :=
    bochnerRiesz_shellEstimates n hn δ hδ p hp hTS annularCutoff
      (annularCutoff_isShell (n := n))
  let P := ENNReal.ofReal p
  have hp₁ : 1 ≤ P := by simpa [P] using ENNReal.ofReal_le_ofReal hp
  let e := (n : ℝ) * (1 / p - 1 / 2) - δ - 1 / 2
  have he : e < 0 := by dsimp [e]; linarith
  let ρ : ℝ := (2 : ℝ) ^ e
  have hρ₀ : 0 ≤ ρ := Real.rpow_nonneg (by norm_num) _
  have hρ₁ : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  let K₀ := (eLpNorm (truncatedKernel (n := n) hδ 0) 1 volume).toReal
  have hK₀ : 0 ≤ K₀ := ENNReal.toReal_nonneg
  classical
  let S (N : ℕ) := ∑ i ∈ Finset.range N, Cp * ρ ^ (i + 1)
  have hS₀ (N : ℕ) : 0 ≤ S N := Finset.sum_nonneg (fun i _ => mul_nonneg hCp (pow_nonneg hρ₀ _))
  have hsumm : Summable (fun i : ℕ => Cp * ρ ^ (i + 1)) := by
    simpa only [pow_succ, mul_assoc] using
      ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_right ρ).mul_left Cp
  have hS (N : ℕ) : S N ≤ ∑' i : ℕ, Cp * ρ ^ (i + 1) :=
    hsumm.sum_le_tsum _ (fun i _ => mul_nonneg hCp (pow_nonneg hρ₀ _))
  have hN (N : ℕ) (f : 𝓢(Space n, ℂ)) :
      eLpNorm (partialOutput hδ N f) P volume ≤
        ENNReal.ofReal (K₀ + S N) * eLpNorm f P volume := by
    induction N with
    | zero =>
      rw [partialOutput_apply, show S 0 = 0 by simp [S], add_zero, ENNReal.ofReal_toReal
        ((truncatedKernel (n := n) hδ 0).memLp 1 volume).eLpNorm_ne_top]
      exact (young_convolution (by omega) hp₁ (truncatedKernel hδ 0).integrable
        (f.memLp P volume)).2.2
    | succ N ih =>
      obtain ⟨hs, _, a, b, _, _, hz⟩ := annularCutoff_isShell (n := n)
      let k := shellSchwartz hs hz hδ (N + 1)
      let g := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) k f
      have hg : (g : Space n → ℂ) = convolve (shellKernel δ annularCutoff (N + 1)) f :=
        funext (SchwartzMap.convolution_apply _ _ _)
      have hrec : partialOutput hδ (N + 1) f = partialOutput hδ N f + g := by
        have hker : truncatedKernel (n := n) hδ (N + 1) = truncatedKernel hδ N + k := by
          ext x
          change _ + truncatedHigh hδ (N + 1) x = (_ + truncatedHigh hδ N x) + k x
          rw [truncatedHigh_succ, ← add_assoc]
          rfl
        simp only [partialOutput, hker, map_add, add_apply, g]
      rw [hrec, show S (N + 1) = S N + Cp * ρ ^ (N + 1) by simp [S, Finset.sum_range_succ],
        ← add_assoc, ENNReal.ofReal_add (add_nonneg hK₀ (hS₀ N)) (by positivity), add_mul]
      change eLpNorm ((partialOutput hδ N f : Space n → ℂ) + (g : Space n → ℂ)) P volume ≤ _
      refine (eLpNorm_add_le hp₁).trans (add_le_add ih ?_)
      have hj := ((hShell (N + 1) (by omega)).1 f).2.2.2
      change eLpNorm (convolve (shellKernel δ annularCutoff (N + 1)) f) P volume ≤ _ at hj
      rw [hg, show ρ ^ (N + 1) = ((2 : ℝ) ^ (N + 1)) ^ e by
        dsimp [ρ]
        rw [← Real.rpow_mul_natCast (by norm_num), mul_comm e,
          Real.rpow_natCast_mul (by norm_num)]]
      exact hj
  refine ⟨K₀ + ∑' i : ℕ, Cp * ρ ^ (i + 1), add_nonneg hK₀ (le_trans (hS₀ 0) (hS 0)),
    fun N f => (hN N f).trans (mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (add_le_add_right (hS N) K₀)) _)⟩

private lemma highSymbol_norm_le_one {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (x : Space n) :
    ‖highSymbol δ x‖ ≤ 1 := by
  have h₀ : 0 ≤ lowCutoff x := Real.smoothTransition.nonneg _
  have h₁ : lowCutoff x ≤ 1 := Real.smoothTransition.le_one _
  rw [show highSymbol δ x = ((1 - lowCutoff x : ℝ) : ℂ) * BochnerRieszSpec.multiplier δ x by
    simp only [highSymbol, lowSymbol, Complex.ofReal_sub, Complex.ofReal_one]
    ring, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (multiplier_norm_le_one hδ x)

private lemma fourier_mul_inverse {n : ℕ} {m : Space n → ℂ}
    (hm : Integrable m) (c k : 𝓢(Space n, ℂ))
    (hk : ∀ x, k x = c x * 𝓕⁻ m x) :
    𝓕 (k : Space n → ℂ) = convolve m (𝓕 c : 𝓢(Space n, ℂ)) := by
  let g := (𝓕 c : 𝓢(Space n, ℂ))
  have hb : BddAbove (range fun x => ‖g x‖) := by
    use SchwartzMap.seminorm ℝ 0 0 g
    rintro _ ⟨x, rfl⟩
    exact g.norm_le_seminorm ℝ x
  have hc : Continuous (convolve m g) :=
    hb.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℂ ℂ) hm g.continuous
  have hi : Integrable (convolve m g) :=
    hm.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) g.integrable
  have he : 𝓕⁻ (convolve m g) = (k : Space n → ℂ) := by
    funext x
    rw [Real.fourierInv_eq_fourier_neg, convolve, Real.fourier_mul_convolution_eq hm g.integrable,
      ← Real.fourierInv_eq_fourier_neg, ← Real.fourierInv_eq_fourier_neg,
      ← SchwartzMap.fourierInv_coe, show 𝓕⁻ g = c by simp [g], hk, mul_comm]
  have hne : 𝓕 (convolve m g) = fun x => k (-x) := by
    funext x
    rw [← he, Real.fourierInv_eq_fourier_neg, neg_neg]
  rw [← he, hc.fourier_fourierInv_eq hi _]
  rw [hne]
  exact ((LinearIsometryEquiv.neg ℝ (E := Space n)).measurePreserving).integrable_comp_of_integrable k.integrable

private lemma partialOutput_two {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (f : 𝓢(Space n, ℂ)),
      eLpNorm (partialOutput hδ N f) 2 volume ≤
        ENNReal.ofReal C * eLpNorm f 2 volume := by
  let g := (𝓕 (spatialSchwartz n) : 𝓢(Space n, ℂ))
  let A := ∫ x : Space n, ‖g x‖
  have hA : 0 ≤ A := integral_nonneg fun x => norm_nonneg _
  refine ⟨1 + A, by positivity, fun N f => ?_⟩
  let c := ((2 : ℝ) ^ N)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  let u := dilateSchwartz (spatialSchwartz n) hc.ne'
  let v := (𝓕 u : 𝓢(Space n, ℂ))
  have hu (x : Space n) : u x = spatialCutoff (c • x) := rfl
  have hv : (v : Space n → ℂ) = fun x => ((c ^ n)⁻¹ : ℝ) • g (c⁻¹ • x) := by
    funext x
    rw [show (v : Space n → ℂ) = 𝓕 (u : Space n → ℂ) from SchwartzMap.fourier_coe u,
      show (u : Space n → ℂ) = fun x => (spatialSchwartz n) (c • x) from rfl,
      fourier_dilate _ hc, SchwartzMap.fourier_coe]
    rfl
  have hnv : (∫ x : Space n, ‖v x‖) = A := by
    simp_rw [show ∀ x, v x = _ from congrFun hv, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hc.le n))]
    rw [integral_const_mul,
      Measure.integral_comp_inv_smul_of_nonneg volume (fun x : Space n => ‖g x‖) (R := c) hc.le,
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  have hFour : 𝓕 (truncatedHigh (n := n) hδ N : Space n → ℂ) =
      convolve (highSymbol δ) v :=
    fourier_mul_inverse (highSymbol_integrable n hδ) u _ (fun x => by
      rw [hu, truncatedHigh_apply]
      rfl)
  have hBhigh (x : Space n) : ‖𝓕 (truncatedHigh hδ N : Space n → ℂ) x‖ ≤ A := by
    rw [hFour, ← hnv]
    change ‖∫ y, highSymbol δ y * v (x - y)‖ ≤ _
    have hInt : Integrable (fun y => ‖v (x - y)‖) :=
      ((volume : Measure (Space n)).measurePreserving_sub_left x).integrable_comp_of_integrable
        v.integrable.norm
    calc
      _ ≤ ∫ y, ‖highSymbol δ y * v (x - y)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖v (x - y)‖ := by
        apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hInt
        exact .of_forall fun y => by
          change ‖highSymbol δ y * v (x - y)‖ ≤ ‖v (x - y)‖
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (highSymbol_norm_le_one hδ y)
      _ = _ := integral_sub_left_eq_self (fun y => ‖v y‖) volume x
  have hBlow (x : Space n) : ‖lowSchwartz n δ x‖ ≤ 1 := by
    change ‖spatialCutoff x * BochnerRieszSpec.multiplier δ x‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (spatialCutoff_norm_le_one x)).trans
      (multiplier_norm_le_one hδ x)
  have hB (x : Space n) : ‖𝓕 (truncatedKernel hδ N) x‖ ≤ 1 + A := by
    change ‖(𝓕 ((𝓕⁻ (lowSchwartz n δ) : 𝓢(Space n, ℂ)) + truncatedHigh hδ N) : 𝓢(Space n, ℂ)) x‖ ≤ _
    rw [show (𝓕 ((𝓕⁻ (lowSchwartz n δ) : 𝓢(Space n, ℂ)) + truncatedHigh hδ N) :
        𝓢(Space n, ℂ)) = lowSchwartz n δ + 𝓕 (truncatedHigh hδ N) by
      change SchwartzMap.fourierTransformCLM ℂ ((𝓕⁻ (lowSchwartz n δ)) + truncatedHigh hδ N) = _
      rw [map_add]
      change 𝓕 (𝓕⁻ (lowSchwartz n δ)) + 𝓕 (truncatedHigh hδ N) = _
      rw [FourierTransform.fourier_fourierInv_eq], add_apply, SchwartzMap.fourier_coe]
    exact (norm_add_le _ _).trans (add_le_add (hBlow x) (hBhigh x))
  rw [← schwartz_fourier_eLpNorm_two (partialOutput hδ N f),
    ← schwartz_fourier_eLpNorm_two f]
  calc
    _ ≤ eLpNorm (fun x : Space n => (1 + A : ℝ) • (𝓕 f : 𝓢(Space n, ℂ)) x) 2 volume := by
      apply eLpNorm_mono (by exact (𝓕 (partialOutput hδ N f)).continuous.aestronglyMeasurable)
      intro x
      rw [partialOutput, SchwartzMap.fourier_convolution_apply,
        Real.fourier_mul_convolution_eq (truncatedKernel hδ N).integrable f.integrable,
        norm_mul, norm_smul, Real.norm_of_nonneg (by positivity), ← SchwartzMap.fourier_coe,
        ← SchwartzMap.fourier_coe]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)
    _ ≤ _ := by
      simpa only [← Pi.smul_def, Real.enorm_eq_ofReal_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + A)]
        using (eLpNorm_const_smul_le (μ := (volume : Measure (Space n))) (p := 2)
          (c := 1 + A) (f := (𝓕 f : 𝓢(Space n, ℂ))))

private abbrev schwartzConvolve {n : ℕ} :=
  SchwartzMap.convolution (E := Space n) (ContinuousLinearMap.mul ℂ ℂ)

private lemma convolutionLp_schwartz {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k f : 𝓢(Space n, ℂ)) :
    convolutionLp hn k k.integrable (f.toLp p volume) =
      (schwartzConvolve k f).toLp p volume := by
  apply Lp.ext
  filter_upwards [convolutionLp_apply hn k.integrable (f.toLp p volume),
    SchwartzMap.coeFn_toLp (schwartzConvolve k f) p volume] with x hx hy
  rw [hx, hy, convolve_congr_right _ (SchwartzMap.coeFn_toLp f p volume)]
  exact (SchwartzMap.convolution_apply _ k f x).symm

private lemma convolutionLp_bound_of_schwartz {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (k : 𝓢(Space n, ℂ)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : 𝓢(Space n, ℂ), eLpNorm (schwartzConvolve k f) p volume ≤
      ENNReal.ofReal C * eLpNorm f p volume) (f : ComplexLp n p) :
    ‖convolutionLp hn k k.integrable f‖ ≤ C * ‖f‖ := by
  let T := convolutionLp (p := p) hn k k.integrable
  refine (SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (μ := volume)
    (p := p) hpt).induction_on f
    (isClosed_le T.continuous.norm (continuous_const.mul continuous_norm)) (fun g => ?_)
  change ‖T (g.toLp p volume)‖ ≤ C * ‖g.toLp p volume‖
  rw [show T (g.toLp p volume) = (schwartzConvolve k g).toLp p volume by
    exact convolutionLp_schwartz hn k g, SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.memLp p volume).eLpNorm_ne_top) (h g)

open ExpandedFA.Interpolation.RieszThorinSpec (SumSpace Interpolates EndpointBound)

-- Both endpoint extensions use the same convolution on their intersection.
private lemma interpolate_convolution {n : ℕ} (hn : 0 < n)
    {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]
    (hp₀ : p₀ ≠ ⊤) (hp₁ : p₁ ≠ ⊤) {θ M₀ M₁ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hp : Interpolates p₀ p₁ p θ) (k : 𝓢(Space n, ℂ))
    (h₀ : ∀ f : 𝓢(Space n, ℂ), eLpNorm (schwartzConvolve k f) p₀ volume ≤
      ENNReal.ofReal M₀ * eLpNorm f p₀ volume)
    (h₁ : ∀ f : 𝓢(Space n, ℂ), eLpNorm (schwartzConvolve k f) p₁ volume ≤
      ENNReal.ofReal M₁ * eLpNorm f p₁ volume) (f : 𝓢(Space n, ℂ)) :
    eLpNorm (schwartzConvolve k f) p volume ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p volume := by
  let μ : Measure (Space n) := volume
  let S (r : ℝ≥0∞) := Lp.LpSubmodule ℂ ℂ r μ
  let X := Space n →ₘ[μ] ℂ
  let T (r : ℝ≥0∞) [Fact (1 ≤ r)] : X →ₗ.[ℂ] X :=
    ⟨S r, (S r).subtype.comp (convolutionLp (p := r) hn k k.integrable).toLinearMap⟩
  have hT (r : ℝ≥0∞) [Fact (1 ≤ r)] (f : S r) :
      (T r f : Space n → ℂ) =ᵐ[μ] convolve k f :=
    convolutionLp_apply hn k.integrable f
  have hEq (x : S p₀) (y : S p₁) (hxy : (x : X) = y) : T p₀ x = T p₁ y := by
    apply AEEqFun.ext
    filter_upwards [hT p₀ x, hT p₁ y] with z hx hy
    rw [hx, hy]
    congr 1
    exact congrArg (fun w : X => (w : Space n → ℂ)) hxy

  let B : SumSpace μ p₀ p₁ →ₗ[ℂ] X := ((T p₀).sup (T p₁) hEq).toFun
  have hleft (f : S p₀) (g : SumSpace μ p₀ p₁) (he : (f : X) = g) :
      B g = T p₀ f := (((T p₀).left_le_sup (T p₁) hEq).2 he).symm
  have hright (f : S p₁) (g : SumSpace μ p₀ p₁) (he : (f : X) = g) :
      B g = T p₁ f := (((T p₀).right_le_sup (T p₁) hEq).2 he).symm
  have hend (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr : r ≠ ⊤) (M : ℝ) (hM : 0 ≤ M)
      (hS : ∀ f : 𝓢(Space n, ℂ), eLpNorm (schwartzConvolve k f) r μ ≤
        ENNReal.ofReal M * eLpNorm f r μ)
      (hrEq : ∀ (f : S r) (g : SumSpace μ p₀ p₁), (f : X) = g → B g = T r f) :
      EndpointBound B r r M := by
    intro g hg
    let f : ComplexLp n r := ⟨g.1, hg.eLpNorm_lt_top⟩
    have he : B g = T r f := hrEq f g rfl
    let y := convolutionLp hn k k.integrable (f : ComplexLp n r)
    have hy : (T r f : X) = (y : X) := rfl
    rw [he, hy]
    refine ⟨Lp.memLp y, ?_⟩
    change eLpNorm (y : Space n → ℂ) r μ ≤ ENNReal.ofReal M * eLpNorm ((f : ComplexLp n r) : Space n → ℂ) r μ
    have hef : eLpNorm (f : Space n → ℂ) r μ = ‖(f : ComplexLp n r)‖ₑ :=
      (Lp.enorm_def _).symm
    rw [← Lp.enorm_def, hef, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hM]
    exact ENNReal.ofReal_le_ofReal (convolutionLp_bound_of_schwartz hn hr k hM hS f)
  obtain ⟨hf, _, hnorm⟩ := AN06.Interpolation.riesz_thorin μ μ p₀ p₁ p₀ p₁ p p
    θ M₀ M₁ hθ₀ hθ₁ hM₀ hM₁ hp hp B
    (hend p₀ hp₀ M₀ hM₀ h₀ hleft) (hend p₁ hp₁ M₁ hM₁ h₁ hright) (f.toLp p μ)
  have hEqIn : (f.toLp p₀ μ : X) = (f.toLp p μ : X) :=
    AEEqFun.ext ((SchwartzMap.coeFn_toLp f p₀ μ).trans (SchwartzMap.coeFn_toLp f p μ).symm)
  rw [hleft (f.toLp p₀ μ) _ hEqIn] at hnorm
  have hEqOut : (T p₀ (f.toLp p₀ μ) : Space n → ℂ) =ᵐ[μ] schwartzConvolve k f := by
    filter_upwards [hT p₀ (f.toLp p₀ μ)] with x hx
    rw [hx, convolve_congr_right _ (SchwartzMap.coeFn_toLp f p₀ μ)]
    exact (SchwartzMap.convolution_apply _ k f x).symm
  rw [eLpNorm_congr_ae hEqOut, SchwartzMap.norm_toLp] at hnorm
  exact (ENNReal.toReal_le_toReal (SchwartzMap.memLp _ p μ).eLpNorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp p μ).eLpNorm_ne_top)).mp
    (by simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ M₀ ^ (1 - θ) * M₁ ^ θ)]
      using hnorm)

private lemma partialOutput_le_two {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : threshold n < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp₂ : p ≤ 2) (hcrit : criticalIndex n p < δ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ (N : ℕ) (f : 𝓢(Space n, ℂ)),
      eLpNorm (partialOutput ((threshold_nonneg hn).trans hδ.le) N f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  have hδ₀ : 0 ≤ δ := (threshold_nonneg hn).trans hδ.le
  have hpfin : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hp₂
  have hpR : 1 ≤ p.toReal := by
    simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hpfin).2 hp
  have hpR₂ : p.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp₂
  let t : ℝ := 2 * ((n : ℝ) + 1) / ((n : ℝ) + 3)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht₁ : 1 ≤ t := (le_div_iff₀ (by positivity)).2 (by linarith)
  have ht₂ : t < 2 := (div_lt_iff₀ (by positivity)).2 (by linarith)
  have ht0 : 0 < t := zero_lt_one.trans_le ht₁
  have htcrit : (n : ℝ) * (1 / t - 1 / 2) - 1 / 2 = threshold n := by
    dsimp [t, threshold]
    field_simp
    ring
  by_cases hpt : p.toReal ≤ t
  · have hcritR : (n : ℝ) * (1 / p.toReal - 1 / 2) - 1 / 2 < δ := by
      have hi : (1 / 2 : ℝ) ≤ 1 / p.toReal := one_div_le_one_div_of_le (by linarith) hpR₂
      unfold criticalIndex at hcrit
      rw [ENNReal.toReal_inv, ← one_div, abs_of_nonneg (sub_nonneg.mpr hi)] at hcrit
      exact hcrit
    simpa only [ENNReal.ofReal_toReal hpfin] using partialOutput_small_p hn hδ₀ hpR hpt hcritR
  by_cases hpEq : p = 2
  · subst p
    exact partialOutput_two hδ₀
  have hpR₂' : p.toReal < 2 := by
    simpa using (ENNReal.toReal_lt_toReal hpfin (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).2
      (lt_of_le_of_ne hp₂ hpEq)
  obtain ⟨C₀, hC₀, h₀⟩ := partialOutput_small_p hn hδ₀ ht₁ le_rfl (htcrit ▸ hδ)
  obtain ⟨C₁, hC₁, h₁⟩ := partialOutput_two (n := n) hδ₀
  let θ := (1 / t - 1 / p.toReal) / (1 / t - 1 / 2)
  have ha : (0 : ℝ) < 1 / t - 1 / 2 := sub_pos.mpr (one_div_lt_one_div_of_lt ht0 ht₂)
  have hb : (0 : ℝ) < 1 / t - 1 / p.toReal :=
    sub_pos.mpr (one_div_lt_one_div_of_lt ht0 (lt_of_not_ge hpt))
  have hc : (1 / 2 : ℝ) < 1 / p.toReal := one_div_lt_one_div_of_lt (by linarith) hpR₂'
  have hθ₀ : 0 < θ := div_pos hb ha
  have hθ₁ : θ < 1 := (div_lt_one ha).2 (by linarith)
  have hθ : Interpolates (ENNReal.ofReal t) 2 p θ := by
    unfold Interpolates
    rw [← ENNReal.ofReal_toReal hpfin, ← ENNReal.ofReal_inv_of_pos (by linarith : 0 < p.toReal),
      ← ENNReal.ofReal_inv_of_pos ht0, ← show ENNReal.ofReal 2 = 2 by norm_num,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ 1 - θ), ← ENNReal.ofReal_mul hθ₀.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    have hmul : θ * (1 / t - 1 / 2) = 1 / t - 1 / p.toReal := div_mul_cancel₀ _ ha.ne'
    rw [one_div, one_div, one_div] at hmul
    nlinarith
  have : Fact (1 ≤ ENNReal.ofReal t) := ⟨by simpa using ENNReal.ofReal_le_ofReal ht₁⟩
  have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine ⟨C₀ ^ (1 - θ) * C₁ ^ θ, by positivity, fun N f => ?_⟩
  exact interpolate_convolution (by omega) ENNReal.ofReal_ne_top (by norm_num)
    hθ₀ hθ₁ hC₀ hC₁ hθ (truncatedKernel hδ₀ N) (h₀ N) (h₁ N) f

private lemma truncatedKernel_even {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (x : Space n) :
    truncatedKernel hδ N (-x) = truncatedKernel hδ N x := by
  have hlo : (lowSchwartz n δ : Space n → ℂ) ∘ LinearIsometryEquiv.neg ℝ (E := Space n) =
      (lowSchwartz n δ : Space n → ℂ) := by
    funext y
    change lowSymbol δ (-y) = lowSymbol δ y
    simp [lowSymbol, lowCutoff, BochnerRieszSpec.multiplier]
  have he : 𝓕⁻ (lowSchwartz n δ : Space n → ℂ) (-x) =
      𝓕⁻ (lowSchwartz n δ : Space n → ℂ) x := by
    change 𝓕⁻ (lowSchwartz n δ : Space n → ℂ) ((LinearIsometryEquiv.neg ℝ) x) = _
    rw [← Real.fourierInv_comp_linearIsometry, hlo]
  change (𝓕⁻ (lowSchwartz n δ) : 𝓢(Space n, ℂ)) (-x) + truncatedHigh hδ N (-x) =
    (𝓕⁻ (lowSchwartz n δ) : 𝓢(Space n, ℂ)) x + truncatedHigh hδ N x
  simp only [SchwartzMap.fourierInv_coe, he, truncatedHigh_apply, smul_neg]
  congr 1
  rw [show highKernel δ (-x) = highKernel δ x from (highKernel_radial n δ) (norm_neg x)]
  simp [spatialCutoff, lowCutoff]

private lemma schwartzConvolve_pairing {n : ℕ} (k f g : 𝓢(Space n, ℂ))
    (hk : ∀ x, k (-x) = k x) :
    (∫ x, schwartzConvolve k f x * g x) = ∫ x, f x * schwartzConvolve k g x := by
  have hkF (x : Space n) : (𝓕⁻ k : 𝓢(Space n, ℂ)) x = (𝓕 k : 𝓢(Space n, ℂ)) x := by
    rw [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
    change 𝓕 (k : Space n → ℂ) ((LinearIsometryEquiv.neg ℝ) x) = _
    rw [← Real.fourier_comp_linearIsometry,
      show (k : Space n → ℂ) ∘ LinearIsometryEquiv.neg ℝ = k from funext hk]
  have hF (f : 𝓢(Space n, ℂ)) (x : Space n) :
      (𝓕 (schwartzConvolve k f) : 𝓢(Space n, ℂ)) x = (𝓕 k : 𝓢(Space n, ℂ)) x *
        (𝓕 f : 𝓢(Space n, ℂ)) x := by
    rw [SchwartzMap.fourier_convolution_apply, Real.fourier_mul_convolution_eq k.integrable f.integrable,
      SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  have hI (g : 𝓢(Space n, ℂ)) (x : Space n) :
      (𝓕⁻ (schwartzConvolve k g) : 𝓢(Space n, ℂ)) x = (𝓕⁻ k : 𝓢(Space n, ℂ)) x *
        (𝓕⁻ g : 𝓢(Space n, ℂ)) x := by
    simpa only [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe, Real.fourierInv_eq_fourier_neg]
      using hF g (-x)
  calc
    _ = ∫ x, (𝓕 (schwartzConvolve k f) : 𝓢(Space n, ℂ)) x * (𝓕⁻ g : 𝓢(Space n, ℂ)) x := by
      symm
      simpa only [FourierTransform.fourier_fourierInv_eq] using
        SchwartzMap.integral_fourier_mul_eq (schwartzConvolve k f) (𝓕⁻ g)
    _ = ∫ x, (𝓕 f : 𝓢(Space n, ℂ)) x * (𝓕⁻ (schwartzConvolve k g) : 𝓢(Space n, ℂ)) x := by
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      change (𝓕 (schwartzConvolve k f) : 𝓢(Space n, ℂ)) x * (𝓕⁻ g : 𝓢(Space n, ℂ)) x =
        (𝓕 f : 𝓢(Space n, ℂ)) x * (𝓕⁻ (schwartzConvolve k g) : 𝓢(Space n, ℂ)) x
      rw [hF, hI, hkF]
      ring
    _ = _ := by
      simpa only [FourierTransform.fourier_fourierInv_eq] using
        SchwartzMap.integral_fourier_mul_eq f (𝓕⁻ (schwartzConvolve k g))

open ExpandedFA.FunctionSpaces
open ExpandedFA.FunctionSpaces.ScalarLpIntegralPairingSpec (IntegralPairingValue)

private lemma dual_convolution {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [ENNReal.HolderConjugate q p] (hqt : q ≠ ⊤) (k : 𝓢(Space n, ℂ))
    (hk : ∀ x, k (-x) = k x) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f : 𝓢(Space n, ℂ), eLpNorm (schwartzConvolve k f) q volume ≤
      ENNReal.ofReal C * eLpNorm f q volume) (f : 𝓢(Space n, ℂ)) :
    eLpNorm (schwartzConvolve k f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  let μ : Measure (Space n) := volume
  let y := (schwartzConvolve k f).toLp p μ
  let L := IntegralPairingValue μ q p y
  have hL : ‖L‖ ≤ C * ‖f.toLp p μ‖ := by
    apply ContinuousLinearMap.opNorm_le_bound L (by positivity)
    intro g
    refine (SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (μ := μ) (p := q)
      hqt).induction_on g
      (isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)) (fun g => ?_)
    change ‖L (g.toLp q μ)‖ ≤ (C * ‖f.toLp p μ‖) * ‖g.toLp q μ‖
    have h₁ := lp_pairing_on_representatives μ q p (g : Space n → ℂ)
      (schwartzConvolve k f : Space n → ℂ) (g.memLp q μ) ((schwartzConvolve k f).memLp p μ)
    have h₂ := lp_pairing_on_representatives μ q p (schwartzConvolve k g : Space n → ℂ)
      (f : Space n → ℂ) ((schwartzConvolve k g).memLp q μ) (f.memLp p μ)
    have hswap : (∫ x, g x * schwartzConvolve k f x) = ∫ x, schwartzConvolve k g x * f x := by
      simpa only [mul_comm] using schwartzConvolve_pairing k f g hk
    have he : L (g.toLp q μ) =
        IntegralPairingValue μ q p (f.toLp p μ) ((schwartzConvolve k g).toLp q μ) :=
      h₁.trans (hswap.trans h₂.symm)
    rw [he]
    have hg : ‖(schwartzConvolve k g).toLp q μ‖ ≤ C * ‖g.toLp q μ‖ := by
      rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp]
      simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
        ENNReal.toReal_mono
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g.memLp q μ).eLpNorm_ne_top) (h g)
    calc
      _ ≤ ‖f.toLp p μ‖ * ‖(schwartzConvolve k g).toLp q μ‖ :=
        lp_pairing_apply_bound μ q p _ _
      _ ≤ ‖f.toLp p μ‖ * (C * ‖g.toLp q μ‖) := mul_le_mul_of_nonneg_left hg (norm_nonneg _)
      _ = _ := by ring
  rw [lp_pairing_exact_norm μ q p hqt (Or.inl inferInstance) y] at hL
  rw [← ENNReal.ofReal_toReal ((schwartzConvolve k f).memLp p μ).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (f.memLp p μ).eLpNorm_ne_top, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal
    (by simpa only [y, SchwartzMap.norm_toLp] using hL)

private lemma partialOutput_bound {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : threshold n < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hcrit : criticalIndex n p < δ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ (N : ℕ) (f : 𝓢(Space n, ℂ)),
      eLpNorm (partialOutput ((threshold_nonneg hn).trans hδ.le) N f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  by_cases hp₂ : p ≤ 2
  · exact partialOutput_le_two hn hδ hp hp₂ hcrit
  let q := ENNReal.conjExponent p
  have hp' : 2 < p := lt_of_not_ge hp₂
  let : Fact (1 ≤ p) := ⟨hp⟩
  let : ENNReal.HolderConjugate p q := ENNReal.HolderConjugate.conjExponent hp
  let : ENNReal.HolderConjugate q p := ENNReal.HolderConjugate.symm
  have hq : 1 ≤ q := ENNReal.HolderConjugate.one_le q p
  let : Fact (1 ≤ q) := ⟨hq⟩
  have hi : p⁻¹ + q⁻¹ = 1 := by
    simpa using (ENNReal.HolderTriple.inv_add_inv_eq_inv p q 1)
  have hpi : p⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr hp'.le
  have hqi : (2 : ℝ≥0∞)⁻¹ ≤ q⁻¹ := by
    have he := ENNReal.inv_two_add_inv_two
    have hhalf : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ + q⁻¹ := by
      rw [he, ← hi]
      exact add_le_add_left hpi _
    exact (ENNReal.add_le_add_iff_left (by norm_num)).mp hhalf
  have hq₂ : q ≤ 2 := ENNReal.inv_le_inv.mp hqi
  have hqt : q ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hq₂
  have hqcrit : criticalIndex n q = criticalIndex n p := by
    have hreal := congrArg ENNReal.toReal hi
    rw [ENNReal.toReal_add (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hp).ne')
      (ENNReal.inv_ne_top.mpr (zero_lt_one.trans_le hq).ne'), ENNReal.toReal_one] at hreal
    unfold criticalIndex
    rw [show (q⁻¹).toReal - 1 / 2 = -((p⁻¹).toReal - 1 / 2) by linarith, abs_neg]
  obtain ⟨C, hC, hB⟩ := partialOutput_le_two hn hδ hq hq₂ (hqcrit ▸ hcrit)
  refine ⟨C, hC, fun N f => ?_⟩
  exact dual_convolution (p := p) (q := q) hqt (truncatedKernel _ N)
    (truncatedKernel_even _ N) hC (hB N) f

private lemma action_unit_bound {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : threshold n < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hcrit : criticalIndex n p < δ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ f : 𝓢(Space n, ℂ),
      eLpNorm (action δ ⟨1, zero_lt_one⟩ f) p volume ≤
        ENNReal.ofReal C * eLpNorm f p volume := by
  have hδ₀ : 0 ≤ δ := (threshold_nonneg hn).trans hδ.le
  obtain ⟨C, hC, hB⟩ := partialOutput_bound hn hδ hp hcrit
  refine ⟨C, hC, fun f => ?_⟩
  have hc : Continuous (action δ ⟨1, zero_lt_one⟩ f) := by
    rw [action_unit]
    exact continuous_action hδ₀ f
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun N => (partialOutput hδ₀ N f).continuous.aestronglyMeasurable) _
    hc.aestronglyMeasurable (.of_forall (partialOutput_tendsto hn hδ₀ f))).trans ?_
  exact liminf_le_of_frequently_le' (Frequently.of_forall fun N => hB N f)

private lemma eLpNorm_comp_dilate {n : ℕ} {t p : ℝ} (ht : 0 < t) (hp : 0 < p)
    {g : Space n → ℂ} (hg : Continuous g) :
    eLpNorm (fun x : Space n => g (t • x)) (ENNReal.ofReal p) volume =
      ENNReal.ofReal (t ^ (-(n : ℝ) / p)) * eLpNorm g (ENNReal.ofReal p) volume := by
  let μ : Measure (Space n) := volume
  have htmap := Measure.map_addHaar_smul μ ht.ne'
  rw [finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le n))] at htmap
  have hn : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  change eLpNorm (g ∘ (fun x : Space n => t • x)) (ENNReal.ofReal p) μ = _
  have htmeas : Measurable (fun x : Space n => t • x) := measurable_id.const_smul t
  rw [← eLpNorm_map_measure hg.aestronglyMeasurable htmeas.aemeasurable, htmap,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top hn ENNReal.ofReal_ne_top]
  simp only [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofReal hp.le, smul_eq_mul]
  congr 1
  rw [ENNReal.ofReal_rpow_of_pos (by positivity), Real.inv_rpow (pow_nonneg ht.le n),
    ← Real.rpow_neg (pow_nonneg ht.le n),
    ← Real.rpow_natCast, ← Real.rpow_mul ht.le]
  congr 2
  ring

private lemma action_continuous {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (R : Radius)
    (f : 𝓢(Space n, ℂ)) : Continuous (action δ R f) := by
  rw [action_dilate, action_unit]
  exact (continuous_action hδ _).comp
    (show Continuous (fun x : Space n => (R : ℝ) • x) by fun_prop)

private lemma action_bound_all_radii {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : threshold n < δ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hcrit : criticalIndex n p < δ) :
    ∃ (C : ℝ), 0 ≤ C ∧ ∀ (R : Radius) (f : 𝓢(Space n, ℂ)),
      eLpNorm (action δ R f) p volume ≤ ENNReal.ofReal C * eLpNorm f p volume := by
  have hδ₀ : 0 ≤ δ := (threshold_nonneg hn).trans hδ.le
  have hpR : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
  obtain ⟨C, hC, hB⟩ := action_unit_bound hn hδ hp hcrit
  refine ⟨C, hC, fun R f => ?_⟩
  let g := dilateSchwartz f (inv_ne_zero R.2.ne')
  let r : ℝ := R
  have hr : 0 < r := R.2
  let s := -(n : ℝ) / p.toReal
  have hB' := hB g
  rw [← ENNReal.ofReal_toReal hpt] at hB' ⊢
  rw [action_dilate δ R f, eLpNorm_comp_dilate hr hpR (action_continuous hδ₀ _ g)]
  refine (mul_le_mul_right hB' _).trans_eq ?_
  rw [show eLpNorm g (ENNReal.ofReal p.toReal) volume =
      ENNReal.ofReal (r⁻¹ ^ s) * eLpNorm f (ENNReal.ofReal p.toReal) volume from
    eLpNorm_dilate f (inv_pos.mpr hr) hpR]
  rw [mul_left_comm, ← mul_assoc (ENNReal.ofReal (r ^ s)), ← ENNReal.ofReal_mul (by positivity),
    Real.inv_rpow hr.le, mul_inv_cancel₀ ((Real.rpow_pos_of_pos hr s).ne'), ENNReal.ofReal_one, one_mul]

private lemma action_linear {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (R : Radius) :
    ∃ T : 𝓢(Space n, ℂ) →ₗ[ℂ] (Space n → ℂ), ∀ f, T f = action δ R f := by
  let m (ξ : Space n) := BochnerRieszSpec.multiplier δ ((R : ℝ)⁻¹ • ξ)
  have hm := (integrable_multiplier n hδ).comp_smul (inv_ne_zero R.2.ne')
  have hi (f : 𝓢(Space n, ℂ)) :
      Integrable (fun ξ => m ξ * (𝓕 f : 𝓢(Space n, ℂ)) ξ) :=
    hm.mul_bdd (𝓕 f : 𝓢(Space n, ℂ)).continuous.aestronglyMeasurable
      (.of_forall ((𝓕 f : 𝓢(Space n, ℂ)).norm_le_seminorm ℝ))
  let F : 𝓢(Space n, ℂ) →L[ℂ] 𝓢(Space n, ℂ) := SchwartzMap.fourierTransformCLM ℂ
  have hF (f : 𝓢(Space n, ℂ)) : (F f : Space n → ℂ) = 𝓕 (f : Space n → ℂ) :=
    SchwartzMap.fourier_coe f
  have hA (f : 𝓢(Space n, ℂ)) : action δ R f = 𝓕⁻ (fun ξ => m ξ * F f ξ) := by
    unfold BochnerRieszMeansSpec.action
    rw [← hF]
  refine ⟨{ toFun := action δ R
            map_add' := fun f g => ?_
            map_smul' := fun c f => ?_ }, fun _ => rfl⟩
  · funext x
    simp only [hA, map_add, add_apply]
    simp_rw [mul_add]
    exact inverse_add (hi f) (hi g) x
  · funext x
    simp only [hA, map_smul, smul_apply, smul_eq_mul]
    simp_rw [mul_left_comm (m _) c]
    exact inverse_const_mul c _ x

private lemma uniform_finite {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : threshold n < δ)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hpt : p ≠ ⊤) (hcrit : criticalIndex n p < δ) :
    ∃ B, UniformRealization (n := n) δ p B := by
  let μ : Measure (Space n) := volume
  have hδ₀ : 0 ≤ δ := (threshold_nonneg hn).trans hδ.le
  obtain ⟨C, hC, hB⟩ := action_bound_all_radii hn hδ Fact.out hpt hcrit
  choose T hT using (fun R : Radius => action_linear (n := n) hδ₀ R)
  have hmem (R : Radius) (f : 𝓢(Space n, ℂ)) : MemLp (T R f) p μ := by
    rw [hT]
    exact (hB R f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p μ).eLpNorm_lt_top)
  let A (R : Radius) : 𝓢(Space n, ℂ) →ₗ[ℂ] ComplexLp n p :=
    { toFun := fun f => (hmem R f).toLp (T R f)
      map_add' := fun f g => by
        rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
        exact .of_forall (congrFun ((T R).map_add f g))
      map_smul' := fun c f => by
        rw [← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
        exact .of_forall (congrFun ((T R).map_smul c f)) }
  let e := (SchwartzMap.toLpCLM ℂ ℂ p μ (E := Space n)).toLinearMap
  have he : DenseRange e :=
    SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (μ := μ) hpt
  have hnorm (R : Radius) (f : 𝓢(Space n, ℂ)) : ‖A R f‖ ≤ C * ‖e f‖ := by
    change ‖(hmem R f).toLp (T R f)‖ ≤ C * ‖f.toLp p μ‖
    rw [Lp.norm_toLp, hT, SchwartzMap.norm_toLp]
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
      ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (f.memLp p μ).eLpNorm_ne_top) (hB R f)
  refine ⟨fun R => (A R).extendOfNorm e, ⟨C, hC, fun R => ?_⟩, fun R f => ?_⟩
  · exact LinearMap.opNorm_extendOfNorm_le he hC (hnorm R)
  · change ((A R).extendOfNorm e (e f) : Space n → ℂ) =ᵐ[μ] _
    rw [LinearMap.extendOfNorm_eq he ⟨C, hnorm R⟩]
    exact (MemLp.coeFn_toLp (hmem R f)).trans (.of_forall (congrFun (hT R f)))

/-- Uniform boundedness of the Bochner–Riesz means in the strict critical range. -/
theorem bochnerRiesz_boundedness : boundedness := by
  intro n hn δ hδ p hp
  let : Fact (1 ≤ p) := ⟨hp⟩
  constructor
  · intro h
    exact lt_of_not_ge (fun hc => failure_of_uniform hn hδ hc h)
  · intro hc
    by_cases hpt : p = ⊤
    · subst p
      have hh : ((n : ℝ) - 1) / 2 < δ := by
        simp [criticalIndex] at hc
        linarith
      exact uniform_of_integrable_kernel hn ((threshold_nonneg hn).trans hδ.le)
        (kernel_integrable hn hh)
    · exact uniform_finite hn hδ hpt hc

private def scaledSchwartz {n : ℕ} (k : 𝓢(Space n, ℂ)) (R : Radius) : 𝓢(Space n, ℂ) :=
  ((R : ℝ) ^ n : ℝ) • dilateSchwartz k R.2.ne'

private lemma scaledSchwartz_fourier {n : ℕ} (k : 𝓢(Space n, ℂ)) (R : Radius)
    (ξ : Space n) :
    𝓕 (scaledSchwartz k R : Space n → ℂ) ξ = 𝓕 (k : Space n → ℂ) ((R : ℝ)⁻¹ • ξ) := by
  let r : ℝ := R
  have hr : 0 < r := R.2
  have hc (c : ℂ) (f : Space n → ℂ) :
      𝓕 (fun x => c * f x) ξ = c * 𝓕 f ξ := by
    simpa only [Real.fourierInv_eq_fourier_neg, neg_neg] using inverse_const_mul c f (-ξ)
  change 𝓕 (fun x => (↑(r ^ n) : ℂ) * k (r • x)) ξ = _
  rw [hc, fourier_dilate _ hr, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (pow_ne_zero _ hr.ne'), Complex.ofReal_one, one_mul]

private def scaledApproximation {n : ℕ} (k : 𝓢(Space n, ℂ)) (ε : ℝ) (x : Space n) : ℂ :=
  (ε⁻¹ ^ n : ℝ) • k (ε⁻¹ • x)

private lemma scaledApproximation_isApproximateIdentity {n : ℕ} (k : 𝓢(Space n, ℂ))
    (hm : (∫ x, k x) = 1) :
    AN06.Convolution.IsApproximateIdentity (scaledApproximation k) := by
  have hi (ε : ℝ) (hε : 0 < ε) : Integrable (scaledApproximation k ε) :=
    ((k.integrable (μ := volume)).comp_smul (inv_ne_zero hε.ne')).smul (ε⁻¹ ^ n)
  refine ⟨hi, fun ε hε => ?_, ⟨∫ x, ‖k x‖, integral_nonneg (fun _ => norm_nonneg _),
    fun ε hε => ?_⟩, fun a ha => ?_⟩
  · simp only [scaledApproximation, integral_smul]
    rw [Measure.integral_comp_smul_of_nonneg volume (k : Space n → ℂ) ε⁻¹
      (hR := inv_nonneg.mpr hε.le), finrank_euclideanSpace_fin, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hε.ne')), one_smul, hm]
  · simp only [scaledApproximation, norm_smul, Real.norm_of_nonneg (pow_nonneg
      (inv_nonneg.mpr hε.le) n)]
    rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume (fun x => ‖k x‖) ε⁻¹
      (hR := inv_nonneg.mpr hε.le), finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hε.ne')), one_mul]
  · let s (ε : ℝ) := {x : Space n | a < ε * ‖x‖}
    have hms (ε : ℝ) : MeasurableSet (s ε) := measurableSet_lt measurable_const (by fun_prop)
    have he (ε : ℝ) (hε : 0 < ε) :
        (∫ x in {x : Space n | a < ‖x‖}, ‖scaledApproximation k ε x‖) =
          ∫ x, (s ε).indicator (fun x => ‖k x‖) x := by
      have hset : ε⁻¹ • {x : Space n | a < ‖x‖} = s ε := by
        ext x
        rw [mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hε.ne'), inv_inv, Set.mem_ofPred_eq,
          norm_smul, Real.norm_of_nonneg hε.le]
        rfl
      simp only [scaledApproximation, norm_smul, Real.norm_of_nonneg (pow_nonneg
        (inv_nonneg.mpr hε.le) n)]
      rw [integral_const_mul, Measure.setIntegral_comp_smul_of_pos volume
        (fun x => ‖k x‖) _ (inv_pos.mpr hε), finrank_euclideanSpace_fin, hset, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hε.ne')), one_mul,
        integral_indicator (hms ε)]
    have ht : Tendsto (fun ε => ∫ x, (s ε).indicator (fun x => ‖k x‖) x) (𝓝[>] 0)
        (𝓝 (∫ _ : Space n, (0 : ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun x : Space n => ‖k x‖)
      · exact .of_forall fun ε => (k.continuous.norm.aestronglyMeasurable.indicator (hms ε))
      · exact .of_forall fun ε => .of_forall fun x => by
          by_cases hx : x ∈ s ε
          · simp [indicator_of_mem hx]
          · simp [indicator_of_notMem hx]
      · exact k.integrable.norm
      · refine .of_forall fun x => ?_
        have hz : Tendsto (fun ε : ℝ => ε * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
          have ht0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          simpa only [zero_mul] using ht0.mul_const ‖x‖
        exact tendsto_const_nhds.congr' (((tendsto_order.mp hz).2 a ha).mono fun ε hε => by
          have hsx : x ∉ s ε := not_lt_of_ge hε.le
          exact (indicator_of_notMem hsx _).symm)
    simp only [integral_zero] at ht
    exact ht.congr' (mem_of_superset self_mem_nhdsWithin fun ε hε => (he ε hε).symm)

private lemma radius_coe_tendsto : Tendsto (fun R : Radius => (R : ℝ)) atTop atTop := by
  refine tendsto_atTop.2 fun a => ?_
  let R : Radius := ⟨max a 1, lt_of_lt_of_le zero_lt_one (le_max_right ..)⟩
  filter_upwards [eventually_ge_atTop R] with S hS
  exact (le_max_left a (1 : ℝ)).trans hS

private lemma inverse_radius_tendsto : Tendsto (fun R : Radius => (R : ℝ)⁻¹) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp radius_coe_tendsto, .of_forall fun R => inv_pos.mpr R.2⟩

private def scaledConvolutionLp {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : 𝓢(Space n, ℂ)) (R : Radius) : ComplexLp n p →L[ℂ] ComplexLp n p :=
  convolutionLp hn (scaledSchwartz k R) (scaledSchwartz k R).integrable

private lemma scaledConvolutionLp_bound {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (k : 𝓢(Space n, ℂ)) (R : Radius) :
    ‖scaledConvolutionLp (p := p) hn k R‖ ≤ (eLpNorm k 1 volume).toReal :=
  (convolutionLp_opNorm_le hn (scaledSchwartz k R).integrable).trans_eq
    (congrArg ENNReal.toReal (scaled_kernel_norm (k.integrable (μ := volume)) R))

private lemma scaledConvolutionLp_tendsto {n : ℕ} (hn : 0 < n) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hpt : p ≠ ⊤) (k : 𝓢(Space n, ℂ)) (hm : (∫ x, k x) = 1)
    (f : ComplexLp n p) :
    Tendsto (fun R => scaledConvolutionLp hn k R f) atTop (𝓝 f) := by
  have hh := (AN06.Convolution.approximateRecoveryLp hn
    (scaledApproximation_isApproximateIdentity k hm) Fact.out hpt (Lp.memLp f)).2
  have ht := hh.comp inverse_radius_tendsto
  have hf := Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun R => scaledConvolutionLp hn k R f)
    f (Lp.memLp f) (fi := atTop)
  rw [Lp.toLp_coeFn] at hf
  apply hf.mpr
  refine ht.congr fun R => ?_
  apply eLpNorm_congr_ae
  change (AN06.Convolution.convolution (scaledApproximation k ((R : ℝ)⁻¹)) f -
    (f : Space n → ℂ)) =ᵐ[volume] (scaledConvolutionLp hn k R f : Space n → ℂ) - f
  have he : scaledApproximation k ((R : ℝ)⁻¹) = (scaledSchwartz k R : Space n → ℂ) := by
    funext x
    simp only [scaledApproximation, inv_inv]
    rfl
  rw [he]
  exact ((convolutionLp_apply hn (scaledSchwartz k R).integrable f).symm.sub
    EventuallyEq.rfl)

private def halfRadius (R : Radius) : Radius :=
  ⟨(R : ℝ) / 2, half_pos R.2⟩

private lemma halfRadius_tendsto : Tendsto halfRadius atTop atTop := by
  refine tendsto_atTop.2 fun R => ?_
  let S : Radius := ⟨2 * (R : ℝ), by positivity [R.2]⟩
  filter_upwards [eventually_ge_atTop S] with T hT
  change (R : ℝ) ≤ (T : ℝ) / 2
  change 2 * (R : ℝ) ≤ (T : ℝ) at hT
  exact (le_div_iff₀ (by norm_num)).2 (by simpa [mul_comm] using hT)

private lemma inverseSchwartz_integral {n : ℕ} (f : 𝓢(Space n, ℂ)) :
    (∫ x, (𝓕⁻ f : 𝓢(Space n, ℂ)) x) = f 0 := by
  calc
    _ = 𝓕 ((𝓕⁻ f : 𝓢(Space n, ℂ)) : Space n → ℂ) 0 := by simp [Real.fourier_eq]
    _ = _ := by rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

-- The cutoff at half the radius places the input entirely in the low-frequency region.
private lemma cutoff_action {n : ℕ} (δ : ℝ) (R : Radius) (f : 𝓢(Space n, ℂ)) :
    let low := scaledSchwartz (𝓕⁻ (lowSchwartz n δ)) R
    let cut := scaledSchwartz (𝓕⁻ (spatialSchwartz n)) (halfRadius R)
    action δ R (schwartzConvolve cut f) = (schwartzConvolve low (schwartzConvolve cut f) : Space n → ℂ) := by
  dsimp only
  let low := scaledSchwartz (𝓕⁻ (lowSchwartz n δ)) R
  let cut := scaledSchwartz (𝓕⁻ (spatialSchwartz n)) (halfRadius R)
  let g := schwartzConvolve cut f
  change action δ R g = (schwartzConvolve low g : Space n → ℂ)
  have hFour (k v : 𝓢(Space n, ℂ)) (x : Space n) :
      𝓕 (schwartzConvolve k v : Space n → ℂ) x =
        𝓕 (k : Space n → ℂ) x * 𝓕 (v : Space n → ℂ) x := by
    rw [← SchwartzMap.fourier_coe, SchwartzMap.fourier_convolution_apply,
      Real.fourier_mul_convolution_eq k.integrable v.integrable]
  have hlo (x : Space n) : 𝓕 (low : Space n → ℂ) x = lowSymbol δ ((R : ℝ)⁻¹ • x) := by
    dsimp [low]
    rw [scaledSchwartz_fourier, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
    rfl
  have hcut (x : Space n) :
      𝓕 (cut : Space n → ℂ) x = spatialCutoff (((halfRadius R : Radius) : ℝ)⁻¹ • x) := by
    dsimp [cut]
    rw [scaledSchwartz_fourier, ← SchwartzMap.fourier_coe,
      FourierTransform.fourier_fourierInv_eq]
    rfl
  have hs : 𝓕 (schwartzConvolve low g : Space n → ℂ) =
      fun ξ => BochnerRieszSpec.multiplier δ ((R : ℝ)⁻¹ • ξ) * 𝓕 (g : Space n → ℂ) ξ := by
    funext x
    rw [hFour, hlo]
    dsimp [g]
    rw [hFour, hcut]
    by_cases h : ‖(R : ℝ)⁻¹ • x‖ ≤ 1 / 2
    · simp [lowSymbol, lowCutoff_eq_one h]
    · have hnorm : ‖((halfRadius R : Radius) : ℝ)⁻¹ • x‖ =
          2 * ‖(R : ℝ)⁻¹ • x‖ := by
        simp only [halfRadius, div_eq_mul_inv, mul_inv_rev, inv_inv, ← smul_smul,
          norm_smul (2 : ℝ), Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
      have hs : 3 / 4 ≤ ‖((halfRadius R : Radius) : ℝ)⁻¹ • x‖ := by rw [hnorm]; linarith
      simp [spatialCutoff, lowCutoff_eq_zero hs]
  unfold BochnerRieszMeansSpec.action
  rw [← hs, ← SchwartzMap.fourier_coe, ← SchwartzMap.fourierInv_coe,
    FourierTransform.fourierInv_fourier_eq]

/-- Strong (L^p) convergence for every finite exponent in the bounded range. -/
theorem bochnerRiesz_convergence : convergence := by
  intro n hn δ hδ p hp hpt _
  let : Fact (1 ≤ p) := ⟨hp⟩
  intro B hB f
  obtain ⟨⟨C, hC, hbound⟩, hagree⟩ := hB
  have hn₀ : 0 < n := by omega
  let low : 𝓢(Space n, ℂ) := 𝓕⁻ (lowSchwartz n δ)
  let cut : 𝓢(Space n, ℂ) := 𝓕⁻ (spatialSchwartz n)
  have hlom : (∫ x, low x) = 1 := by
    dsimp [low]
    rw [inverseSchwartz_integral]
    change lowSymbol δ (0 : Space n) = 1
    simp [lowSymbol, lowCutoff_eq_one (by simp : ‖(0 : Space n)‖ ≤ 1 / 2),
      BochnerRieszSpec.multiplier]
  have hcutm : (∫ x, cut x) = 1 := by
    dsimp [cut]
    rw [inverseSchwartz_integral]
    change spatialCutoff (0 : Space n) = 1
    simp [spatialCutoff, lowCutoff_eq_one (by simp : ‖(0 : Space n)‖ ≤ 1 / 2)]
  let L (R : Radius) := scaledConvolutionLp (p := p) hn₀ low R
  let P (R : Radius) := scaledConvolutionLp (p := p) hn₀ cut (halfRadius R)
  have hL : Tendsto (fun R => L R f) atTop (𝓝 f) :=
    scaledConvolutionLp_tendsto hn₀ hpt.ne low hlom f
  have hP : Tendsto (fun R => P R f) atTop (𝓝 f) :=
    (scaledConvolutionLp_tendsto hn₀ hpt.ne cut hcutm f).comp halfRadius_tendsto
  have hcomp (R : Radius) : (B R).comp (P R) = (L R).comp (P R) := by
    apply ContinuousLinearMap.ext
    intro g
    refine (SchwartzMap.denseRange_toLpCLM (E := Space n) (F := ℂ) (μ := volume)
      (p := p) hpt.ne).induction_on g
      (isClosed_eq ((B R).comp (P R)).continuous ((L R).comp (P R)).continuous) (fun v => ?_)
    change B R (P R (v.toLp p volume)) = L R (P R (v.toLp p volume))
    let w := schwartzConvolve (scaledSchwartz cut (halfRadius R)) v
    rw [show P R (v.toLp p volume) = w.toLp p volume from
      convolutionLp_schwartz hn₀ (scaledSchwartz cut (halfRadius R)) v,
      show L R (w.toLp p volume) = (schwartzConvolve (scaledSchwartz low R) w).toLp p volume from
        convolutionLp_schwartz hn₀ (scaledSchwartz low R) w]
    apply Lp.ext
    filter_upwards [hagree R w, SchwartzMap.coeFn_toLp (schwartzConvolve (scaledSchwartz low R) w) p volume]
      with x hx hy
    rw [hx, hy]
    exact congrFun (cutoff_action δ R v) x
  let M : ℝ := C + (eLpNorm low 1 volume).toReal
  have hM (R : Radius) : ‖B R - L R‖ ≤ M :=
    (norm_sub_le _ _).trans (add_le_add (hbound R) (scaledConvolutionLp_bound hn₀ low R))
  have herr : Tendsto (fun R => (B R - L R) (f - P R f)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hz : Tendsto (fun R => M * ‖f - P R f‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero, mul_zero] using
        (((tendsto_const_nhds (x := f)).sub hP).norm.const_mul M)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun R =>
      ((B R - L R).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hM R) (norm_nonneg _))) hz
  have he (R : Radius) : (B R - L R) (f - P R f) + L R f = B R f := by
    have hc : B R (P R f) = L R (P R f) := DFunLike.congr_fun (hcomp R) f
    simp only [map_sub, sub_apply, hc]
    abel
  simpa only [zero_add] using (herr.add hL).congr he

end
end FourierAN06.Oscillatory
