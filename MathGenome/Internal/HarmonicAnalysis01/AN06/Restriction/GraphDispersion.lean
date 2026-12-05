import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Restriction.GraphDispersion
import MathGenome.Internal.HarmonicAnalysis01.AN06.Oscillation.DefiniteHessian
import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Plancherel
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.RieszThorin
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Analysis.Real.Pi.Bounds
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Convolution FourierTransform

namespace AN06.Restriction.GraphDispersion

open AN06.Fourier AN06.Oscillation
open ExpandedFA.Interpolation.RieszThorinSpec (SumSpace EndpointBound Interpolates)

noncomputable section

open private graphSymbol_memLp from MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.CurvedPhaseData

abbrev graphOutputExponent : Specs.AN06.Restriction.GraphDispersion.graphOutputExponentType :=
  Specs.AN06.Restriction.GraphDispersion.graphOutputExponent

abbrev graphInputExponent : Specs.AN06.Restriction.GraphDispersion.graphInputExponentType :=
  Specs.AN06.Restriction.GraphDispersion.graphInputExponent

abbrev graphKernel : Specs.AN06.Restriction.GraphDispersion.graphKernelType :=
  @Specs.AN06.Restriction.GraphDispersion.graphKernel

abbrev graphConvolution : Specs.AN06.Restriction.GraphDispersion.graphConvolutionType :=
  @Specs.AN06.Restriction.GraphDispersion.graphConvolution

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ}

local notation "μ" => (volume : Measure (Euclidean d))

private theorem exponent_interpolation (hd : 0 < d) :
    let θ := (d : ℝ) / ((d : ℝ) + 2)
    Interpolates 1 2 (graphInputExponent d) θ ∧
      Interpolates ∞ 2 (graphOutputExponent d) θ := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hhalf : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
    norm_num
  change Interpolates 1 2 (graphInputExponent d) _ ∧ Interpolates ∞ 2 (graphOutputExponent d) _
  constructor
  · simp only [Interpolates, graphInputExponent, Specs.AN06.Restriction.GraphDispersion.graphInputExponent]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_one, mul_one, hhalf,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add]
    · congr 1
      field_simp
      ring
    · rw [sub_nonneg, div_le_one (by positivity)]
      linarith
    · positivity
  · simp only [Interpolates, graphOutputExponent, Specs.AN06.Restriction.GraphDispersion.graphOutputExponent]
    rw [← ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.inv_top, mul_zero, zero_add, hhalf,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

theorem exponent_identities : Specs.AN06.Restriction.GraphDispersion.exponentIdentitiesType := by
  intro d hd
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  change (ENNReal.ofReal (2 * ((d : ℝ) + 2) / ((d : ℝ) + 4)))⁻¹ +
      (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d))⁻¹ = 1 ∧ _
  constructor
  · rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
    ring
  · unfold Specs.AN06.Restriction.GraphDispersion.graphOutputExponent
    rw [ENNReal.toReal_ofReal (by positivity)]
    field_simp
    ring

private def squaredAmplitude (χ : Euclidean d → ℂ) : Euclidean d → ℂ :=
  fun ξ => (‖χ ξ‖ ^ 2 : ℝ)

private theorem squaredAmplitude_smooth (hχ : SmoothCompactAmplitude U χ) :
    SmoothCompactAmplitude U (squaredAmplitude χ) := by
  have hs : Function.support (squaredAmplitude χ) ⊆ Function.support χ := by
    intro x hx
    by_contra h
    have hz : χ x = 0 := by simpa [Function.mem_support] using h
    exact hx (by simp [squaredAmplitude, hz])
  refine ⟨?_, hχ.2.1.mono hs, (closure_mono hs).trans hχ.2.2⟩
  have hc := hχ.1
  have hr : ContDiffOn ℝ ∞ (fun x => (χ x).re) U :=
    Complex.reCLM.contDiff.comp_contDiffOn hc
  have hi : ContDiffOn ℝ ∞ (fun x => (χ x).im) U :=
    Complex.imCLM.contDiff.comp_contDiffOn hc
  have hh : ContDiffOn ℝ ∞ (fun x => (χ x).re * (χ x).re + (χ x).im * (χ x).im) U :=
    (hr.mul hr).add (hi.mul hi)
  change ContDiffOn ℝ ∞ (fun x => ((‖χ x‖ ^ 2 : ℝ) : ℂ)) U
  simpa only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Function.comp_def,
    Complex.ofRealCLM_apply] using
    Complex.ofRealCLM.contDiff.comp_contDiffOn hh

private theorem symbol_smooth (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) :
    SmoothCompactAmplitude U (graphSymbol U φ χ t) := by
  have hs : Function.support (graphSymbol U φ χ t) ⊆ Function.support χ := by
    intro x hx
    by_contra h
    have hz : χ x = 0 := by simpa [Function.mem_support] using h
    exact hx (by
      by_cases hu : x ∈ U <;>
        simp [Specs.AN06.Oscillation.graphSymbol, hu, hz])
  refine ⟨?_, hχ.2.1.mono hs, (closure_mono hs).trans hχ.2.2⟩
  have hphase : ContDiffOn ℝ ∞
      (fun x => Complex.exp ((2 * Real.pi * (t * φ x) : ℝ) * Complex.I)) U := by
    change ContDiffOn ℝ ∞ (fun x => Complex.exp (Complex.ofRealCLM
      (2 * Real.pi * (t * φ x)) * Complex.I)) U
    fun_prop
  exact (hphase.mul (squaredAmplitude_smooth hχ).1).congr
    (fun x hx => Set.indicator_of_mem hx _)

private def symbolSchwartz (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) : Schwartz d :=
  (symbol_smooth hφ hχ t).2.1.toSchwartzMap
    (smoothCompactAmplitude_contDiff hU (symbol_smooth hφ hχ t))

private def kernelSchwartz (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) : Schwartz d :=
  (schwartzFourier d).symm (symbolSchwartz hU hφ hχ t)

private theorem kernelSchwartz_coe (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) :
    (kernelSchwartz hU hφ hχ t : Euclidean d → ℂ) = graphKernel U φ χ t := by
  funext x
  exact schwartzFourierInv_apply _ _

private theorem fourier_kernel (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) :
    integralFourier (graphKernel U φ χ t) = graphSymbol U φ χ t := by
  rw [← kernelSchwartz_coe hU hφ hχ t]
  funext x
  rw [← schwartzFourier_apply, kernelSchwartz, ContinuousLinearEquiv.apply_symm_apply]
  rfl

private theorem symbol_mul_fourier_integrable (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) {f : Euclidean d → ℂ} (hf : Integrable f) :
    Integrable (fun ξ => graphSymbol U φ χ t ξ * integralFourier f ξ) := by
  have hs : Integrable (graphSymbol U φ χ t) := (symbolSchwartz hU hφ hχ t).integrable
  have hc : Continuous (integralFourier f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  exact hs.mul_bdd hc.aestronglyMeasurable
    (.of_forall (Real.norm_fourier_le_integral_norm f))

private theorem graphConvolution_continuous (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) {f : Euclidean d → ℂ} (hf : Integrable f) :
    Continuous (graphConvolution U φ χ t f) := by
  change Continuous (f ⋆[ContinuousLinearMap.mul ℂ ℂ] graphKernel U φ χ t)
  rw [← kernelSchwartz_coe hU hφ hχ t]
  let k := kernelSchwartz hU hφ hχ t
  have hb : BddAbove (range fun x => ‖k x‖) :=
    ⟨SchwartzMap.seminorm ℝ 0 0 k, by rintro _ ⟨x, rfl⟩; exact k.norm_le_seminorm ℝ x⟩
  exact hb.continuous_convolution_right_of_integrable _ hf k.continuous

theorem convolution_fourier : Specs.AN06.Restriction.GraphDispersion.convolutionFourierType := by
  intro d U φ χ hU hφ hχ t f hf
  have hk : Integrable (graphKernel U φ χ t) := by
    rw [← kernelSchwartz_coe hU hφ hχ t]
    exact (kernelSchwartz hU hφ hχ t).integrable
  have hc : ∀ ξ, integralFourier (graphConvolution U φ χ t f) ξ =
      graphSymbol U φ χ t ξ * integralFourier f ξ := by
    intro ξ
    change 𝓕 (f ⋆[ContinuousLinearMap.mul ℂ ℂ] graphKernel U φ χ t) ξ = _
    rw [Real.fourier_mul_convolution_eq hf hk]
    change integralFourier f ξ * integralFourier (graphKernel U φ χ t) ξ = _
    rw [fourier_kernel hU hφ hχ, mul_comm]
  have hc' := funext hc
  have hconv : Integrable (graphConvolution U φ χ t f) :=
    hf.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hk
  have hi := symbol_mul_fourier_integrable hU hφ hχ t hf
  rw [← hc'] at hi ⊢
  exact ((graphConvolution_continuous hU hφ hχ t hf).fourierInv_fourier_eq hconv hi).symm

private theorem kernel_eq_oscillatory (hU : IsOpen U) (t : ℝ) (ht : t ≠ 0) (x : Euclidean d) :
    graphKernel U φ χ t x =
      oscillatoryIntegral U φ (squaredAmplitude χ) (2 * Real.pi * t) (t⁻¹ • x) := by
  change integralFourierInv (graphSymbol U φ χ t) x = _
  rw [integralFourierInv_apply]
  unfold oscillatoryIntegral Specs.AN06.Oscillation.oscillatoryIntegral
  rw [← integral_indicator (s := U)]
  · apply integral_congr_ae
    filter_upwards with ξ
    by_cases hξ : ξ ∈ U
    · rw [indicator_of_mem hξ]
      simp only [graphSymbol, Specs.AN06.Oscillation.graphSymbol, indicator_of_mem hξ,
        squaredAmplitude, Specs.AN06.Oscillation.translatedPhase]
      rw [mul_right_comm, ← Complex.exp_add]
      congr 2
      simp only [dot, Specs.AN06.Fourier.dot, real_inner_smul_left,
        Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_ofNat]
      have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht
      field_simp
    · simp [graphSymbol, Specs.AN06.Oscillation.graphSymbol, hξ]
  · exact hU.measurableSet

theorem kernel_decay : Specs.AN06.Restriction.GraphDispersion.kernelDecayType := by
  intro d U φ χ h hχ
  rcases h with ⟨hd, hU, hconv, hφ, c, hc⟩
  obtain ⟨C, hC, hbound⟩ := definiteHessian_decay hd hU hconv hφ hc (squaredAmplitude_smooth hχ)
  refine ⟨C, hC, fun t ht x => ?_⟩
  change ‖graphKernel U φ χ t x‖ ≤ _
  rw [kernel_eq_oscillatory hU t ht]
  refine (hbound _ _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have hπ : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hle : |t| ≤ 1 + |2 * Real.pi * t| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hπ) (abs_nonneg t)]
  exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht) hle (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) (by norm_num))

theorem uniform_l2 : Specs.AN06.Restriction.GraphDispersion.uniformL2Type := by
  intro d U φ χ hU hφ hχ
  have hχc := (smoothCompactAmplitude_contDiff hU hχ).continuous
  obtain ⟨D, hD⟩ := hχ.2.1.exists_bound_of_continuous hχc
  let B : ℝ := (max D 0) ^ 2 + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun t f => ?_⟩
  let m := graphSymbol_memLp hU hφ hχ t
  have hsm : ‖m.toLp (graphSymbol U φ χ t)‖ ≤ B := by
    rw [Lp.norm_toLp _ m, eLpNorm_exponent_top m.aestronglyMeasurable]
    have he : eLpNormEssSup (graphSymbol U φ χ t) (volume : Measure (Euclidean d)) ≤ ENNReal.ofReal B := by
      apply eLpNormEssSup_le_of_ae_bound
      filter_upwards with ξ
      by_cases hξ : ξ ∈ U
      · simp only [graphSymbol, Specs.AN06.Oscillation.graphSymbol, indicator_of_mem hξ,
          norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg ‖χ ξ‖)]
        exact (pow_le_pow_left₀ (norm_nonneg _) ((hD ξ).trans (le_max_left _ _)) 2).trans
          (le_add_of_nonneg_right zero_le_one)
      · simpa [graphSymbol, Specs.AN06.Oscillation.graphSymbol, hξ] using hB.le
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hB.le)
  change ‖(l2Fourier d).symm ((ContinuousLinearMap.mul ℂ ℂ).holderL (volume : Measure (Euclidean d)) ∞ 2 2
    (m.toLp (graphSymbol U φ χ t)) (l2Fourier d f))‖ ≤ B * ‖f‖
  rw [(l2Fourier d).symm.norm_map]
  calc
    _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ * ‖m.toLp (graphSymbol U φ χ t)‖ *
        ‖l2Fourier d f‖ := ContinuousLinearMap.norm_holder_apply_apply_le _ _ _
    _ ≤ B * ‖f‖ := by
      rw [(l2Fourier d).norm_map]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
          (norm_nonneg _)).trans (by simpa using hsm)) (norm_nonneg _)

private theorem convolution_commutes_ae (k : Euclidean d → ℂ)
    {f g : Euclidean d → ℂ} (h : f =ᵐ[μ] g) :
    f ⋆[ContinuousLinearMap.mul ℂ ℂ] k = g ⋆[ContinuousLinearMap.mul ℂ ℂ] k :=
  convolution_congr (ContinuousLinearMap.mul ℂ ℂ) h EventuallyEq.rfl

private def convolutionL1 (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) :
    Lp ℂ 1 μ →ₗ[ℂ] (Euclidean d →ₘ[μ] ℂ) := by
  let k := graphKernel U φ χ t
  let hcont := fun f : Lp ℂ 1 μ =>
    graphConvolution_continuous hU hφ hχ t (L1.integrable_coeFn f)
  have hk : MemLp k ∞ μ := by
    dsimp [k]
    rw [← kernelSchwartz_coe hU hφ hχ t]
    exact (kernelSchwartz hU hφ hχ t).memLp ∞ μ
  let action : Lp ℂ 1 μ →ₗ[ℂ] C(Euclidean d, ℂ) :=
    { toFun := fun f => ⟨graphConvolution U φ χ t f, hcont f⟩
      map_add' := ?_
      map_smul' := ?_ }
  exact (ContinuousMap.toAEEqFunLinearMap (𝕜 := ℂ) μ).comp action
  · intro f g
    apply ContinuousMap.coe_injective
    change (⇑(f + g) ⋆[ContinuousLinearMap.mul ℂ ℂ] k) =
      (⇑f ⋆[ContinuousLinearMap.mul ℂ ℂ] k) + (⇑g ⋆[ContinuousLinearMap.mul ℂ ℂ] k)
    rw [convolution_commutes_ae k (Lp.coeFn_add f g)]
    exact (ConvolutionExists.of_memLp_memLp _ (Lp.memLp f) hk).add_distrib
      (ConvolutionExists.of_memLp_memLp _ (Lp.memLp g) hk)
  · intro c f
    apply ContinuousMap.coe_injective
    change (⇑(c • f) ⋆[ContinuousLinearMap.mul ℂ ℂ] k) =
      c • (⇑f ⋆[ContinuousLinearMap.mul ℂ ℂ] k)
    rw [convolution_commutes_ae k (Lp.coeFn_smul c f), smul_convolution]

private theorem convolutionL1_coe (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) (f : Lp ℂ 1 μ) :
    (convolutionL1 hU hφ hχ t f : Euclidean d → ℂ) =ᵐ[μ] graphConvolution U φ χ t f :=
  AEEqFun.coeFn_mk _ _

private theorem convolutionL1_eq_multiplier (hd : 0 < d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hχ : SmoothCompactAmplitude U χ) (t : ℝ)
    (f : Lp ℂ 1 μ) (g : L2 d) (hfg : (f : Euclidean d →ₘ[μ] ℂ) = g) :
    convolutionL1 hU hφ hχ t f =
      (spatialMultiplier hU hφ.continuousOn hχ t g : Euclidean d →ₘ[μ] ℂ) := by
  have hfg' : (f : Euclidean d → ℂ) =ᵐ[μ] g := by rw [← hfg]
  have hg : Integrable (g : Euclidean d → ℂ) := (L1.integrable_coeFn f).congr hfg'
  have hF := Fourier.Plancherel.integral_compatibility (by omega : 1 ≤ d)
    (g : Euclidean d → ℂ) (Lp.memLp g) hg
  rw [Lp.toLp_coeFn] at hF
  let b : Euclidean d → ℂ :=
    fun ξ => graphSymbol U φ χ t ξ * integralFourier (g : Euclidean d → ℂ) ξ
  have hb := symbol_mul_fourier_integrable hU hφ hχ t hg
  let u := spatialMultiplier hU hφ.continuousOn hχ t g
  have hu : (l2Fourier d u : Euclidean d → ℂ) =ᵐ[μ] b :=
    (spatialMultiplier_fourier_ae hU hφ.continuousOn hχ t g).trans
      (hF.mono fun ξ hξ => congrArg (graphSymbol U φ χ t ξ * ·) hξ)
  have hb2 : MemLp b 2 μ := (Lp.memLp (l2Fourier d u)).ae_eq hu
  have hbu : hb2.toLp b = l2Fourier d u :=
    Lp.ext ((MemLp.coeFn_toLp hb2).trans hu.symm)
  have hInv := Fourier.Plancherel.inverse_integral_compatibility (by omega : 1 ≤ d) b hb2 hb
  rw [hbu, LinearIsometryEquiv.symm_apply_apply] at hInv
  apply AEEqFun.ext
  refine (convolutionL1_coe hU hφ hχ t f).trans (.trans ?_ hInv.symm)
  change graphConvolution U φ χ t (f : Euclidean d → ℂ) =ᵐ[μ] integralFourierInv b
  change (⇑f ⋆[ContinuousLinearMap.mul ℂ ℂ] graphKernel U φ χ t) =ᵐ[μ] integralFourierInv b
  rw [convolution_commutes_ae _ hfg']
  exact EventuallyEq.of_eq (convolution_fourier hU hφ hχ t _ hg)

private theorem exists_sum_operator {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P Q : Submodule R M}
    (A : P →ₗ[R] N) (B : Q →ₗ[R] N)
    (h : ∀ (f : P) (g : Q), (f : M) = g → A f = B g) :
    ∃ T : (P ⊔ Q : Submodule R M) →ₗ[R] N,
      (∀ f : P, T ⟨f, Submodule.mem_sup_left f.property⟩ = A f) ∧
      (∀ g : Q, T ⟨g, Submodule.mem_sup_right g.property⟩ = B g) := by
  let i : P →ₗ[R] (P ⊔ Q : Submodule R M) := Submodule.inclusion le_sup_left
  let j : Q →ₗ[R] (P ⊔ Q : Submodule R M) := Submodule.inclusion le_sup_right
  let sum := i.coprod j
  have hs : Function.Surjective sum := by
    intro x
    obtain ⟨f, hf, g, hg, hfg⟩ := Submodule.mem_sup.mp x.property
    exact ⟨(⟨f, hf⟩, ⟨g, hg⟩), Subtype.ext hfg⟩
  have hk : LinearMap.ker sum ≤ LinearMap.ker (A.coprod B) := by
    rintro ⟨f, g⟩ hfg
    have hfg' : (f : M) + (g : M) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hfg)
    have hEq : (f : M) = (-g : Q) := eq_neg_of_add_eq_zero_left hfg'
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, h f (-g) hEq, map_neg, neg_add_cancel]
  let T := (sum.liftOfSurjective hs) ⟨A.coprod B, hk⟩
  refine ⟨T, fun f => ?_, fun g => ?_⟩
  · have h₁ := LinearMap.equivOfSurjective_apply hs hk (m := (f, 0))
    change T (i f) = A f
    simpa [T, sum] using h₁
  · have h₂ := LinearMap.equivOfSurjective_apply hs hk (m := (0, g))
    change T (j g) = B g
    simpa [T, sum] using h₂

private theorem convolution_bound (hU : IsOpen U) (hφ : ContDiffOn ℝ ∞ φ U)
    (hχ : SmoothCompactAmplitude U χ) (t : ℝ) {M : ℝ}
    (hkernel : ∀ x, ‖graphKernel U φ χ t x‖ ≤ M) (f : Lp ℂ 1 μ) :
    MemLp (convolutionL1 hU hφ hχ t f) ∞ μ ∧
      eLpNorm (convolutionL1 hU hφ hχ t f) ∞ μ ≤ ENNReal.ofReal M * eLpNorm f 1 μ := by
  let k := graphKernel U φ χ t
  have hk : MemLp k ∞ μ := by
    rw [show k = graphKernel U φ χ t from rfl, ← kernelSchwartz_coe hU hφ hχ t]
    exact (kernelSchwartz hU hφ hχ t).memLp ∞ μ
  have hkM : eLpNorm k ∞ μ ≤ ENNReal.ofReal M := by
    rw [eLpNorm_exponent_top hk.aestronglyMeasurable]
    exact eLpNormEssSup_le_of_ae_bound (.of_forall hkernel)
  have hb : eLpNorm (convolutionL1 hU hφ hχ t f) ∞ μ ≤
      ENNReal.ofReal M * eLpNorm f 1 μ := by
    rw [eLpNorm_congr_ae (convolutionL1_coe hU hφ hχ t f),
      eLpNorm_exponent_top (graphConvolution_continuous hU hφ hχ t
        (L1.integrable_coeFn f)).aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_enorm_bound
    filter_upwards with x
    calc
      ‖graphConvolution U φ χ t f x‖ₑ ≤
          ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm f 1 μ * eLpNorm k ∞ μ :=
        enorm_convolution_le (p := 1) (q := ∞) (ContinuousLinearMap.mul ℂ ℂ) (Lp.aestronglyMeasurable f)
          hk.aestronglyMeasurable x
      _ ≤ ENNReal.ofReal M * eLpNorm f 1 μ := by
        have hop : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
        simpa only [one_mul, mul_comm (eLpNorm f 1 μ)] using
          mul_le_mul' (mul_le_mul' hop (le_refl (eLpNorm f 1 μ))) hkM
  exact ⟨hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top f)), hb⟩

theorem dispersion : Specs.AN06.Restriction.GraphDispersion.dispersionType := by
  intro d U φ χ h hχ
  let vol : Measure (Euclidean d) := volume
  have hd : 0 < d := h.1
  have hU : IsOpen U := h.2.1
  have hφ : ContDiffOn ℝ ∞ φ U := h.2.2.2.1
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  let θ : ℝ := (d : ℝ) / ((d : ℝ) + 2)
  have hθ₀ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ < 1 := by dsimp [θ]; rw [div_lt_one (by positivity)]; linarith
  obtain ⟨A, hA, hkernel⟩ := kernel_decay h hχ
  obtain ⟨B, hB, hL2⟩ := uniform_l2 hU hφ.continuousOn hχ
  refine ⟨A, B, A ^ (1 - θ) * B ^ θ, hA, hB, by positivity, fun t ht => ?_⟩
  let M : ℝ := A * |t| ^ (-(d : ℝ) / 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let L := convolutionL1 hU hφ hχ t
  let R : L2 d →ₗ[ℂ] (Euclidean d →ₘ[vol] ℂ) :=
    (Lp.LpSubmodule ℂ ℂ 2 vol).subtype.comp
      (spatialMultiplier hU hφ.continuousOn hχ t).toLinearMap
  obtain ⟨T, hT₁, hT₂⟩ := exists_sum_operator
    (P := Lp.LpSubmodule ℂ ℂ 1 vol) (Q := Lp.LpSubmodule ℂ ℂ 2 vol) L R
    (convolutionL1_eq_multiplier hd hU hφ hχ t)
  have hEnd₁ : EndpointBound T 1 ∞ M := by
    intro f hf
    let g : Lp ℂ 1 vol := ⟨f.val, Lp.mem_Lp_iff_memLp.mpr hf⟩
    have hTg : T f = L g := hT₁ g
    rw [hTg]
    exact convolution_bound hU hφ hχ t (hkernel t ht) g
  have hEnd₂ : EndpointBound T 2 2 B := by
    intro f hf
    let g : L2 d := ⟨f.val, Lp.mem_Lp_iff_memLp.mpr hf⟩
    let z := spatialMultiplier hU hφ.continuousOn hχ t g
    have hTg : T f = (z : Euclidean d →ₘ[vol] ℂ) := hT₂ g
    rw [hTg]
    refine ⟨Lp.memLp z, ?_⟩
    change eLpNorm z 2 vol ≤ ENNReal.ofReal B * eLpNorm g 2 vol
    rw [← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hB.le]
    exact ENNReal.ofReal_le_ofReal (hL2 t g)
  refine ⟨T, fun f => ?_, fun f => ?_, hEnd₁, hEnd₂, fun f => ?_⟩
  · refine ⟨Submodule.mem_sup_left f.property, ?_⟩
    rw [hT₁ f]
    exact convolutionL1_coe hU hφ hχ t f
  · exact ⟨Submodule.mem_sup_right f.property, hT₂ f⟩
  · obtain ⟨hp, hq⟩ := exponent_interpolation hd
    have : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
    have : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
    obtain ⟨hf, hout, hnorm⟩ :=
      AN06.Interpolation.riesz_thorin vol vol 1 2 ∞ 2 (graphInputExponent d)
        (graphOutputExponent d) θ M B hθ₀ hθ₁ hM hB.le hp hq T hEnd₁ hEnd₂ f
    refine ⟨hf, hout, hnorm.trans_eq ?_⟩
    have hpower : (-(d : ℝ) / 2) * (1 - θ) = -(2 / (graphOutputExponent d).toReal) := by
      change (-(d : ℝ) / 2) * (1 - (d : ℝ) / ((d : ℝ) + 2)) =
        -(2 / (ENNReal.ofReal (2 * ((d : ℝ) + 2) / d)).toReal)
      rw [ENNReal.toReal_ofReal (by positivity)]
      field_simp
      ring
    dsimp [M]
    rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul (abs_nonneg t), hpower]
    ring

/-- On integrable square-integrable inputs, including Schwartz functions, the
canonical multiplier has the convolution representative. -/
theorem spatialMultiplier_eq_convolution (hd : 0 < d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hχ : SmoothCompactAmplitude U χ) (t : ℝ)
    (f : Euclidean d → ℂ) (h₂ : MemLp f 2 μ) (h₁ : Integrable f) :
    (spatialMultiplier hU hφ.continuousOn hχ t (h₂.toLp f) : Euclidean d → ℂ) =ᵐ[μ]
      graphConvolution U φ χ t f := by
  let h₁' := memLp_one_iff_integrable.mpr h₁
  let f₁ := h₁'.toLp f
  have hclass : (f₁ : Euclidean d →ₘ[μ] ℂ) = h₂.toLp f :=
    AEEqFun.ext (h₁'.coeFn_toLp.trans h₂.coeFn_toLp.symm)
  have hEq := convolutionL1_eq_multiplier hd hU hφ hχ t f₁ (h₂.toLp f) hclass
  have hcoe := convolutionL1_coe hU hφ hχ t f₁
  rw [hEq] at hcoe
  refine hcoe.trans (EventuallyEq.of_eq ?_)
  exact convolution_commutes_ae (graphKernel U φ χ t) h₁'.coeFn_toLp

/-- The dispersive estimate for the canonical multiplier on its (L^2) domain,
whenever the input also belongs to the interpolated input space. -/
theorem spatialMultiplier_dispersion (h : CurvedPhase U φ) (hχ : SmoothCompactAmplitude U χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ f : L2 d,
      MemLp (f : Euclidean d → ℂ) (graphInputExponent d) μ →
      let u := spatialMultiplier h.2.1 h.2.2.2.1.continuousOn hχ t f
      MemLp (u : Euclidean d → ℂ) (graphOutputExponent d) μ ∧
        (eLpNorm u (graphOutputExponent d) μ).toReal ≤
          C * |t| ^ (-(2 / (graphOutputExponent d).toReal)) *
            (eLpNorm f (graphInputExponent d) μ).toReal := by
  obtain ⟨_, _, C, _, _, hC, hT⟩ := dispersion h hχ
  refine ⟨C, hC, fun t ht f hf => ?_⟩
  obtain ⟨T, _, h₂, _, _, hInterp⟩ := hT t ht
  obtain ⟨hf₂, hf₂eq⟩ := h₂ f
  obtain ⟨hfp, hmem, hnorm⟩ := hInterp (hf.toLp f)
  have hclass : ((hf.toLp (f : Euclidean d → ℂ) : Lp ℂ (graphInputExponent d) μ) :
      Euclidean d →ₘ[μ] ℂ) = f := AEEqFun.ext hf.coeFn_toLp
  have houtput := (congrArg T (Subtype.ext hclass : ⟨_, hfp⟩ = ⟨_, hf₂⟩)).trans hf₂eq
  rw [houtput] at hmem hnorm
  rw [Lp.norm_toLp] at hnorm
  exact ⟨hmem, hnorm⟩

end

end AN06.Restriction.GraphDispersion
