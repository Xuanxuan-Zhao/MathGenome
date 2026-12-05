import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.GraphExtension
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.NonzeroCurvatureDecay
import MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.CurvedGraphExtension
import Batteries.Tactic.OpenPrivate

open MeasureTheory Set Filter
open scoped ENNReal ContDiff ComplexInnerProductSpace

namespace FourierAN06.Oscillatory

open AN06.Fourier AN06.Oscillation
open Specs.AN06.Restriction.GraphDispersion Specs.AN06.Restriction.GraphAdjoint
open ExpandedFA.Interpolation.RieszThorinSpec (EndpointBound)

noncomputable section

variable {d : ℕ} {U : Set (Euclidean d)} {φ : Euclidean d → ℝ} {χ : Euclidean d → ℂ}

local notation "dx" => (volume : Measure (Euclidean d))
local notation "dt" => (volume : Measure ℝ)
local notation "dξ" => (Measure.restrict (volume : Measure (Euclidean d)) U)

local instance : SFinite (spacetimeVolume d) := by
  change SFinite (Measure.prod dt dx)
  infer_instance

local instance : (spacetimeVolume d).HasTemperateGrowth := by
  change (Measure.prod dt dx).HasTemperateGrowth
  infer_instance

open private squaredAmplitude_smooth kernel_eq_oscillatory exponent_interpolation
  convolutionL1 convolutionL1_eq_multiplier exists_sum_operator convolution_bound
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.GraphDispersion

private theorem separated_kernel_decay {c : ℝ} (hd : 0 < d) (hU : IsOpen U)
    (hconv : Convex ℝ U) (hφ : ContDiffOn ℝ ∞ φ U) (hc : 0 < c)
    (hsep : ∀ x ∈ U, ∀ y ∈ U, c * ‖x - y‖ ≤
      ‖gradientWithin φ U x - gradientWithin φ U y‖) (hχ : SmoothCompactAmplitude U χ) :
    ∃ A : ℝ, 0 < A ∧ ∀ t : ℝ, t ≠ 0 → ∀ x,
      ‖graphKernel U φ χ t x‖ ≤ A * |t| ^ (-(d : ℝ) / 2) := by
  obtain ⟨A, hA, hbound⟩ :=
    separatedGradientDecay hd hU hconv hφ hc hsep (squaredAmplitude_smooth hχ)
  refine ⟨A, hA, fun t ht x => ?_⟩
  change ‖AN06.Restriction.GraphDispersion.graphKernel U φ χ t x‖ ≤ _
  rw [kernel_eq_oscillatory hU t ht]
  apply (hbound _ _).trans
  apply mul_le_mul_of_nonneg_left _ hA.le
  apply Real.rpow_le_rpow_of_nonpos (abs_pos.mpr ht) _ (by
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
  calc
    |t| ≤ (2 * Real.pi) * |t| := le_mul_of_one_le_left (abs_nonneg t)
      (by linarith [Real.pi_gt_three])
    _ ≤ 1 + (2 * Real.pi) * |t| := le_add_of_nonneg_left zero_le_one

/-- Interpolate on the sum of the two spatial input spaces and specialize the
result to the Plancherel representative on the intersection. -/
private theorem multiplier_dispersion (hd : 0 < d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hχ : SmoothCompactAmplitude U χ)
    {A : ℝ} (hA : 0 < A)
    (hkernel : ∀ t : ℝ, t ≠ 0 → ∀ x, ‖graphKernel U φ χ t x‖ ≤ A * |t| ^ (-(d : ℝ) / 2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 → ∀ f : L2 d,
      MemLp (f : Euclidean d → ℂ) (graphInputExponent d) dx →
      let u := spatialMultiplier hU hφ.continuousOn hχ t f
      MemLp (u : Euclidean d → ℂ) (graphOutputExponent d) dx ∧
        (eLpNorm u (graphOutputExponent d) dx).toReal ≤
          C * |t| ^ (-(2 / (graphOutputExponent d).toReal)) *
            (eLpNorm f (graphInputExponent d) dx).toReal := by
  obtain ⟨B, hB, hL2⟩ := AN06.Restriction.GraphDispersion.uniform_l2 hU hφ.continuousOn hχ
  let θ : ℝ := d / ((d : ℝ) + 2)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hθ₀ : 0 < θ := by dsimp [θ]; positivity
  have hθ₁ : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  obtain ⟨hp, hq⟩ := exponent_interpolation hd
  refine ⟨A ^ (1 - θ) * B ^ θ, by positivity, fun t ht f hf => ?_⟩
  let M : ℝ := A * |t| ^ (-(d : ℝ) / 2)
  let S := spatialMultiplier hU hφ.continuousOn hχ t
  let R : L2 d →ₗ[ℂ] (Euclidean d →ₘ[dx] ℂ) :=
    (Lp.LpSubmodule ℂ ℂ 2 dx).subtype.comp S.toLinearMap
  obtain ⟨T, hT₁, hT₂⟩ := exists_sum_operator
    (P := Lp.LpSubmodule ℂ ℂ 1 dx) (Q := Lp.LpSubmodule ℂ ℂ 2 dx)
    (convolutionL1 hU hφ hχ t) R (convolutionL1_eq_multiplier hd hU hφ hχ t)
  have hEnd₁ : EndpointBound T 1 ∞ M := by
    intro u hu
    let g : Lp ℂ 1 dx := ⟨u.val, Lp.mem_Lp_iff_memLp.mpr hu⟩
    rw [show T u = convolutionL1 hU hφ hχ t g from hT₁ g]
    exact convolution_bound hU hφ hχ t (hkernel t ht) g
  have hEnd₂ : EndpointBound T 2 2 B := by
    intro u hu
    let g : L2 d := ⟨u.val, Lp.mem_Lp_iff_memLp.mpr hu⟩
    rw [show T u = (S g : Euclidean d →ₘ[dx] ℂ) from hT₂ g]
    refine ⟨Lp.memLp _, ?_⟩
    change eLpNorm (S g) 2 dx ≤ ENNReal.ofReal B * eLpNorm g 2 dx
    rw [← Lp.enorm_def, ← Lp.enorm_def, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul hB.le]
    exact ENNReal.ofReal_le_ofReal (hL2 t g)
  let : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩
  let : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let : Fact (1 ≤ (∞ : ℝ≥0∞)) := ⟨le_top⟩
  obtain ⟨hg, hout, hnorm⟩ := AN06.Interpolation.riesz_thorin dx dx 1 2 ∞ 2
    (graphInputExponent d) (graphOutputExponent d) θ M B hθ₀ hθ₁
    (by dsimp [M]; positivity) hB.le hp hq T hEnd₁ hEnd₂ (hf.toLp f)
  have hclass : ((hf.toLp (f : Euclidean d → ℂ) : Lp ℂ (graphInputExponent d) dx) :
      Euclidean d →ₘ[dx] ℂ) = f := AEEqFun.ext hf.coeFn_toLp
  rw [(congrArg T (Subtype.ext hclass :
      ⟨_, hg⟩ = ⟨_, Submodule.mem_sup_right f.property⟩)).trans (hT₂ f)] at hout hnorm
  rw [Lp.norm_toLp] at hnorm
  refine ⟨hout, hnorm.trans_eq ?_⟩
  have hpower : (-(d : ℝ) / 2) * (1 - θ) = -(2 / (graphOutputExponent d).toReal) := by
    rw [graphOutputExponent, ENNReal.toReal_ofReal (by positivity)]
    dsimp [θ]
    field_simp
    ring
  dsimp [M]
  rw [Real.mul_rpow hA.le (by positivity), ← Real.rpow_mul (abs_nonneg t), hpower]
  ring

open private graphAdjoint_eq measurable_timeAmplitude amplitude_memLp
  norm_graphAdjoint_le timeL1 integrable_timeL1 timeL1_nonneg norm_timeAmplitude_le
  integral_wave wave phase continuous_phase norm_phase continuous_dot measurable_phaseOn
  integrable_spacetime frequencyPairing timeAmplitude integral_star_eq phase_add star_phase
  ae_memLp_slice
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.GraphAdjoint

private theorem adjoint_mem (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) (F : SchwartzMap (Spacetime d) ℂ) :
    MemLp (graphAdjoint φ χ F) 2 dξ := by
  have hmeas : Measurable (graphAdjoint φ χ F) := by
    change Measurable (AN06.Restriction.GraphAdjoint.graphAdjoint φ χ F)
    rw [funext (graphAdjoint_eq (φ := φ) (χ := χ) F)]
    exact (StronglyMeasurable.integral_prod_right' (ν := dt)
      ((measurable_timeAmplitude hU hφ hχ F).comp measurable_swap).stronglyMeasurable).measurable
  exact ((amplitude_memLp hU hχ).norm.mul_const (∫ t, timeL1 F t ∂dt)).mono'
    hmeas.aestronglyMeasurable (.of_forall (norm_graphAdjoint_le hU hφ hχ F))

/-- The adjoint pairing follows by exchanging the patch and spacetime integrals.
The product majorant is the patch density times the norm of the test. -/
private theorem extension_pairing (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) (F : SchwartzMap (Spacetime d) ℂ) (h : PatchL2 U) :
    Integrable (fun p => graphExtension U φ χ h p * star (F p)) (spacetimeVolume d) ∧
      (∫ p, graphExtension U φ χ h p * star (F p) ∂spacetimeVolume d) =
        ∫ ξ, h ξ * star (graphAdjoint φ χ F ξ) ∂dξ := by
  classical
  let k : Spacetime d × Euclidean d → ℂ := fun z =>
    wave φ z.1 z.2 * (χ z.2 * h z.2) * star (F z.1)
  have hm : Measurable k := by
    have heq : k = fun z =>
        wave (U.indicator φ) z.1 z.2 * (χ z.2 * h z.2) * star (F z.1) := by
      funext z
      by_cases hz : z.2 ∈ U
      · simp [k, wave, indicator_of_mem hz]
      · have hzero : χ z.2 = 0 := image_eq_zero_of_notMem_tsupport (fun hs => hz (hχ.2.2 hs))
        simp [k, hzero]
    rw [heq]
    have hw : Measurable (fun z : Spacetime d × Euclidean d =>
        wave (U.indicator φ) z.1 z.2) :=
      continuous_phase.measurable.comp
        ((continuous_dot.measurable.comp
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).add
          ((measurable_fst.comp measurable_fst).mul
            ((measurable_phaseOn hU hφ).comp measurable_snd)))
    exact (hw.mul
      (((smoothCompactAmplitude_contDiff hU hχ).continuous.measurable.comp measurable_snd).mul
        ((Lp.stronglyMeasurable h).measurable.comp measurable_snd))).mul
      ((Complex.continuous_conj.comp F.continuous).measurable.comp measurable_fst)
  have hχh := (amplitude_memLp hU hχ).integrable_mul (Lp.memLp h)
  have hi : Integrable k ((spacetimeVolume d).prod dξ) :=
    ((integrable_spacetime F).norm.mul_prod hχh.norm).mono hm.aestronglyMeasurable
      (.of_forall fun z => by simp [k, wave, norm_mul, mul_comm])
  have hleft (p : Spacetime d) :
      (∫ ξ, k (p, ξ) ∂dξ) = graphExtension U φ χ h p * star (F p) := by
    change (∫ ξ, (wave φ p ξ * (χ ξ * h ξ)) * star (F p) ∂dξ) =
      (∫ ξ, wave φ p ξ * (χ ξ * h ξ) ∂dξ) * star (F p)
    exact integral_mul_const _ _
  have hright (ξ : Euclidean d) :
      (∫ p, k (p, ξ) ∂spacetimeVolume d) = h ξ * star (graphAdjoint φ χ F ξ) := by
    rw [← integral_wave F ξ, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p => by dsimp [k]; ring)
  refine ⟨by simpa only [hleft] using hi.integral_prod_left, ?_⟩
  simpa only [hleft, hright] using
    (integral_integral_swap (f := fun p ξ => k (p, ξ)) hi)

private theorem frequency_pairing_integrable (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) (F : SchwartzMap (Spacetime d) ℂ) :
    Integrable (frequencyPairing φ χ F) (Measure.prod (Measure.prod dt dt) dξ) := by
  have hm := measurable_timeAmplitude hU hφ hχ F
  have hm' : Measurable (frequencyPairing φ χ F) :=
    (hm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul
      (Complex.continuous_conj.measurable.comp
        (hm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
  have hχi : Integrable (fun ξ => ‖χ ξ‖ ^ 2) dξ := by
    simpa [Real.rpow_two] using
      (amplitude_memLp hU hχ).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine (((integrable_timeL1 F).mul_prod (integrable_timeL1 F)).mul_prod hχi).mono
    hm'.aestronglyMeasurable (.of_forall ?_)
  rintro ⟨⟨t, s⟩, ξ⟩
  change ‖frequencyPairing φ χ F ((t, s), ξ)‖ ≤ ‖timeL1 F t * timeL1 F s * ‖χ ξ‖ ^ 2‖
  simp only [frequencyPairing, norm_mul, norm_star, Real.norm_eq_abs,
    abs_of_nonneg (timeL1_nonneg F _), abs_of_nonneg (sq_nonneg ‖χ ξ‖)]
  calc
    _ ≤ (‖χ ξ‖ * timeL1 F s) * (‖χ ξ‖ * timeL1 F t) :=
      mul_le_mul (norm_timeAmplitude_le F s ξ) (norm_timeAmplitude_le F t ξ)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (timeL1_nonneg F s))
    _ = _ := by ring

private theorem pairing_eq_frequency (hd : 0 < d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hχ : SmoothCompactAmplitude U χ)
    (F : SchwartzMap (Spacetime d) ℂ) (t s : ℝ)
    (hs₁ : Integrable (fun x => F (s, x)) dx) (ht₁ : Integrable (fun x => F (t, x)) dx)
    (hs₂ : MemLp (fun x => F (s, x)) 2 dx) (ht₂ : MemLp (fun x => F (t, x)) 2 dx) :
    graphPairing U φ χ F (t, s) = ∫ ξ, frequencyPairing φ χ F ((t, s), ξ) ∂dξ := by
  let u := spatialMultiplier hU hφ.continuousOn hχ (t - s) (hs₂.toLp _)
  have hpair : graphPairing U φ χ F (t, s) = ⟪ht₂.toLp _, u⟫ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [AN06.Restriction.GraphDispersion.spatialMultiplier_eq_convolution
      hd hU hφ hχ (t-s) _ hs₂ hs₁, ht₂.coeFn_toLp] with x hx htx
    change _ = (u x) * star ((ht₂.toLp _) x)
    rw [htx]
    exact congrArg (· * star (F (t,x))) hx.symm
  rw [hpair, ← Plancherel.inner_preservation hd, MeasureTheory.L2.inner_def,
    ← integral_indicator hU.measurableSet]
  apply integral_congr_ae
  filter_upwards [Plancherel.integral_compatibility hd _ hs₂ hs₁,
    Plancherel.integral_compatibility hd _ ht₂ ht₁,
    spatialMultiplier_fourier_ae hU hφ.continuousOn hχ (t - s) (hs₂.toLp _)]
    with ξ hs ht hm
  change (l2Fourier d u) ξ * star ((l2Fourier d (ht₂.toLp _)) ξ) = _
  dsimp only [u]
  rw [hm, hs, ht]
  by_cases hξ : ξ ∈ U
  · rw [indicator_of_mem hξ, graphSymbol, Specs.AN06.Oscillation.graphSymbol, indicator_of_mem hξ]
    change (phase ((t - s) * φ ξ) * (‖χ ξ‖ ^ 2 : ℝ) * integralFourier (fun x => F (s,x)) ξ) *
      star (integralFourier (fun x => F (t,x)) ξ) = _
    rw [show (t - s) * φ ξ = -(s * φ ξ) + t * φ ξ by ring, phase_add]
    simp only [frequencyPairing, timeAmplitude, star_mul, star_star, star_phase, neg_neg]
    have hsq : ((‖χ ξ‖ ^ 2 : ℝ) : ℂ) = χ ξ * star (χ ξ) := by
      rw [Complex.ofReal_pow]
      exact (Complex.mul_conj' (χ ξ)).symm
    rw [hsq]
    ring
  · rw [indicator_of_notMem hξ, graphSymbol, Specs.AN06.Oscillation.graphSymbol,
      indicator_of_notMem hξ, zero_mul, zero_mul]

/-- The squared adjoint norm as a time-time pairing with the spatial multiplier. -/
private theorem adjoint_norm_squared (hd : 0 < d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hχ : SmoothCompactAmplitude U χ)
    (F : SchwartzMap (Spacetime d) ℂ) :
    Integrable (graphPairing U φ χ F) (Measure.prod dt dt) ∧
      (((eLpNorm (graphAdjoint φ χ F) 2 dξ).toReal ^ 2 : ℝ) : ℂ) =
        ∫ t, ∫ s, graphPairing U φ χ F (t,s) ∂dt ∂dt := by
  have hk := frequency_pairing_integrable hU hφ.continuousOn hχ F
  have h₁ := (integrable_spacetime F).prod_right_ae
  have h₂ := ae_memLp_slice F (p := 2) two_ne_zero ENNReal.ofNat_ne_top
  have hf := Measure.quasiMeasurePreserving_fst (μ := dt) (ν := dt)
  have hg := Measure.quasiMeasurePreserving_snd (μ := dt) (ν := dt)
  have heq : graphPairing U φ χ F =ᵐ[Measure.prod dt dt]
      (fun p => ∫ ξ, frequencyPairing φ χ F (p, ξ) ∂dξ) := by
    filter_upwards [hf.ae h₁, hg.ae h₁, hf.ae h₂, hg.ae h₂] with p ht₁ hs₁ ht₂ hs₂
    exact pairing_eq_frequency hd hU hφ hχ F p.1 p.2 hs₁ ht₁ hs₂ ht₂
  have hP := hk.integral_prod_left.congr heq.symm
  have hA := adjoint_mem hU hφ.continuousOn hχ F
  let a := hA.toLp (graphAdjoint φ χ F)
  refine ⟨hP, ?_⟩
  have hself : ((‖a‖ ^ 2 : ℝ) : ℂ) = ⟪a,a⟫ := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) a).symm
  rw [show (eLpNorm (graphAdjoint φ χ F) 2 dξ).toReal = ‖a‖ from (Lp.norm_toLp _ hA).symm,
    hself,
    MeasureTheory.L2.inner_def, ← integral_prod _ hP, integral_congr_ae heq,
    ← integral_prod _ hk, integral_prod_symm _ hk]
  apply integral_congr_ae
  filter_upwards [hA.coeFn_toLp] with ξ hξ
  rw [RCLike.inner_apply, hξ]
  change AN06.Restriction.GraphAdjoint.graphAdjoint φ χ F ξ *
    star (AN06.Restriction.GraphAdjoint.graphAdjoint φ χ F ξ) = _
  rw [graphAdjoint_eq, ← integral_star_eq, mul_comm, ← integral_prod_mul]
  exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)

open private timeNorm timeNorm_nonneg timeNorm_eq timeNorm_memLp
  graph_power_conditions inputPower outputPower timePotential_bound time_pairing_le holder_norms
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.GraphAdjoint

/-- Use the one-dimensional fractional integral on the time norms of the
Schwartz slices. Its order is strictly between zero and one. -/
private theorem adjoint_bound (hd : 0 < d) (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ∞ φ U) (hχ : SmoothCompactAmplitude U χ)
    {A : ℝ} (hA : 0 < A)
    (hkernel : ∀ t : ℝ, t ≠ 0 → ∀ x, ‖graphKernel U φ χ t x‖ ≤ A * |t| ^ (-(d : ℝ) / 2)) :
    ∃ D : ℝ, 0 < D ∧ ∀ F : SchwartzMap (Spacetime d) ℂ,
      (eLpNorm (graphAdjoint φ χ F) 2 dξ).toReal ≤
        D * (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal := by
  let p := inputPower d
  let q := outputPower d
  let γ := 1 - 2 / q
  obtain ⟨hpq, hq⟩ : p.HolderConjugate q ∧ 2 < q := graph_power_conditions hd
  have hq₀ : 0 < q := by linarith
  have hγ : 0 < γ := sub_pos.mpr ((div_lt_iff₀ hq₀).mpr (by linarith))
  have hγ₁ : γ < 1 := sub_lt_self _ (div_pos zero_lt_two hq₀)
  have hrel : 1 / q = 1 / p - γ := by
    have hpq' := hpq.inv_add_inv_eq_one
    simp only [← one_div] at hpq'
    dsimp only [γ]
    rw [show 2 / q = 1 / q + 1 / q by ring]
    linarith
  have hpγ : p < 1 / γ := by
    have h : γ < 1 / p := by linarith [div_pos zero_lt_one hq₀]
    exact (lt_div_iff₀ hγ).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hpq.pos).mp h)
  obtain ⟨B, hB⟩ := timePotential_bound hγ hγ₁ hpq.lt hpγ hrel
  obtain ⟨C, hC, hdisp⟩ := multiplier_dispersion hd hU hφ hχ hA hkernel
  have hD : 0 < C * (B : ℝ) + 1 := by positivity
  refine ⟨Real.sqrt (C * (B : ℝ) + 1), Real.sqrt_pos.2 hD, fun F => ?_⟩
  let G := timeNorm p F
  obtain ⟨hG, hGnorm⟩ := timeNorm_memLp hpq.pos F
  obtain ⟨hJi, hJ, hJnorm⟩ := hB G hG
  obtain ⟨hP, hsq⟩ := adjoint_norm_squared hd hU hφ hχ F
  have hPe : graphInputExponent d = ENNReal.ofReal p := rfl
  have hQ : (graphOutputExponent d).toReal = q := ENNReal.toReal_ofReal hq₀.le
  have hk : γ - 1 = -(2 / q) := by dsimp [γ]; ring
  have hi := (integrable_spacetime F).prod_right_ae
  have h₂ := ae_memLp_slice F (p := 2) two_ne_zero ENNReal.ofNat_ne_top
  have hp := ae_memLp_slice F (p := graphInputExponent d)
    (show ENNReal.ofReal p ≠ 0 from by simp [hpq.pos]) ENNReal.ofReal_ne_top
  have hmajor : ∀ᵐ t ∂dt, ∀ᵐ s ∂dt,
      ‖graphPairing U φ χ F (t,s)‖ ≤ C * |t - s| ^ (γ - 1) * G s * G t := by
    filter_upwards [hp] with t ht
    filter_upwards [hi, h₂, hp, (dt : Measure ℝ).ae_ne t] with s hs₁ hs₂ hs hst
    let f := hs₂.toLp (fun x => F (s,x))
    let u := spatialMultiplier hU hφ.continuousOn hχ (t - s) f
    have hfp : MemLp (f : Euclidean d → ℂ) (graphInputExponent d) dx :=
      (memLp_congr_ae hs₂.coeFn_toLp).mpr hs
    obtain ⟨hu, hub⟩ := hdisp (t - s) (sub_ne_zero.mpr hst.symm) f hfp
    have heq : graphPairing U φ χ F (t,s) = ∫ x, u x * star (F (t,x)) := by
      apply integral_congr_ae
      filter_upwards [AN06.Restriction.GraphDispersion.spatialMultiplier_eq_convolution
        hd hU hφ hχ (t-s) _ hs₂ hs₁] with x hx
      exact congrArg (· * star (F (t,x))) hx.symm
    rw [hQ, eLpNorm_congr_ae hs₂.coeFn_toLp, ← hk, hPe, timeNorm_eq hpq.pos F s hs] at hub
    rw [heq]
    calc
      _ ≤ ∫ x, ‖u x‖ * ‖F (t,x)‖ := by
        simpa only [norm_mul, norm_star] using
          norm_integral_le_integral_norm (μ := dx) (fun x => u x * star (F (t,x)))
      _ ≤ (eLpNorm u (graphOutputExponent d) dx).toReal * G t := by
        dsimp only [G]
        rw [← timeNorm_eq hpq.pos F t ht, ← hPe]
        exact holder_norms hpq.symm hu ht
      _ ≤ _ := mul_le_mul_of_nonneg_right hub (timeNorm_nonneg p F t)
  have hb := time_pairing_le hpq hC.le (timeNorm_nonneg p F) hG hJ hJi hP hmajor
  rw [← hsq, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hJnorm hC.le) ENNReal.toReal_nonneg)
  rw [hGnorm] at hb'
  let M := (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal
  have hbound : (eLpNorm (graphAdjoint φ χ F) 2 dξ).toReal ^ 2 ≤
      (C * (B : ℝ) + 1) * M ^ 2 := by
    calc
      _ ≤ C * ((B : ℝ) * M) * M := hb'
      _ = C * (B : ℝ) * M ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg)).mp
  simpa only [mul_pow, Real.sq_sqrt hD.le] using hbound

open private graphExponents_conjugate integral_mul_norm_le_L2 schwartzPairing
  graphExtension_pointwise eLpNorm_le_of_pointwise_and_endpoint
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Restriction.CurvedGraphExtension

/-- A continuous spacetime function with a bounded Schwartz pairing represents
the density obtained by scalar Lᵖ duality. -/
private theorem memLp_of_schwartz_pairing (hd : 0 < d) {E : Spacetime d → ℂ}
    (hE : Continuous E) {K : ℝ} (hK : 0 ≤ K)
    (hi : ∀ F : SchwartzMap (Spacetime d) ℂ,
      Integrable (fun z => F z * star (E z)) (spacetimeVolume d))
    (hb : ∀ F : SchwartzMap (Spacetime d) ℂ,
      ‖∫ z, F z * star (E z) ∂spacetimeVolume d‖ ≤
        K * (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal) :
    MemLp E (graphOutputExponent d) (spacetimeVolume d) ∧
      (eLpNorm E (graphOutputExponent d) (spacetimeVolume d)).toReal ≤ K := by
  let μ := spacetimeVolume d
  let p := graphInputExponent d
  let q := graphOutputExponent d
  let : ENNReal.HolderConjugate p q := graphExponents_conjugate hd
  let : Fact (1 ≤ p) := ⟨ENNReal.HolderConjugate.one_le p q⟩
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let : SigmaFinite μ := by
    change SigmaFinite (Measure.prod dt dx)
    infer_instance
  let : μ.IsAddHaarMeasure := by
    change (Measure.prod dt dx).IsAddHaarMeasure
    infer_instance
  let j := (SchwartzMap.toLpCLM ℂ ℂ p μ).toLinearMap
  have hp : p ≠ (⊤ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hj : DenseRange j := SchwartzMap.denseRange_toLpCLM (F := ℂ) hp
  let I := schwartzPairing E hi
  have htest (F : SchwartzMap (Spacetime d) ℂ) : ‖I F‖ ≤ K * ‖j F‖ := by
    change ‖∫ z, F z * star (E z) ∂μ‖ ≤ K * ‖j F‖
    simpa only [j, ContinuousLinearMap.coe_coe, SchwartzMap.toLpCLM_apply,
      SchwartzMap.norm_toLp] using hb F
  let L := I.extendOfNorm j
  have hL (F : SchwartzMap (Spacetime d) ℂ) : L (j F) = I F :=
    LinearMap.extendOfNorm_eq hj ⟨K, htest⟩ F
  have hLn : ‖L‖ ≤ K := LinearMap.opNorm_extendOfNorm_le hj hK htest
  obtain ⟨g, ⟨hg, hgn⟩, _⟩ :=
    ExpandedFA.FunctionSpaces.lp_duality_sigmaFinite μ p q hp L
  have hae : (fun z => star (E z)) =ᵐ[μ] (g : Spacetime d → ℂ) := by
    apply ae_eq_of_integral_contDiff_smul_eq hE.star.locallyIntegrable
      ((Lp.memLp g).locallyIntegrable (ENNReal.HolderConjugate.one_le q p))
    intro u hu huc
    let F := (huc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hu)
    have hF (z : Spacetime d) : F z = (u z : ℂ) := rfl
    calc
      (∫ z, u z • star (E z) ∂μ) = I F := by
        change _ = ∫ z, F z * star (E z) ∂μ
        simp only [hF, Complex.real_smul]
      _ = L (j F) := (hL F).symm
      _ = ∫ z, (j F) z * g z ∂μ := (hg (j F)).2
      _ = ∫ z, u z • g z ∂μ := by
        apply integral_congr_ae
        filter_upwards [F.coeFn_toLp p μ] with z hz
        rw [show (j F) z = F z from hz, hF, Complex.real_smul]
  have hconj : E =ᵐ[μ] (star (g : Spacetime d → ℂ)) := by
    filter_upwards [hae] with z hz
    exact (star_star (E z)).symm.trans (congrArg star hz)
  refine ⟨(Lp.memLp g).star.ae_eq hconj.symm, ?_⟩
  rw [eLpNorm_congr_ae hconj, eLpNorm_star, ← Lp.norm_def, hgn]
  exact hLn

private theorem extension_endpoint (hd : 0 < d) (hU : IsOpen U) (hφ : ContinuousOn φ U)
    (hχ : SmoothCompactAmplitude U χ) {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ F : SchwartzMap (Spacetime d) ℂ,
      (eLpNorm (graphAdjoint φ χ F) 2 dξ).toReal ≤
        D * (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal)
    (h : PatchL2 U) :
    MemLp (graphExtension U φ χ h) (graphOutputExponent d) (spacetimeVolume d) ∧
      (eLpNorm (graphExtension U φ χ h) (graphOutputExponent d) (spacetimeVolume d)).toReal ≤
        D * ‖h‖ := by
  let E := graphExtension U φ χ h
  apply memLp_of_schwartz_pairing hd (graphExtension_continuous hU hφ hχ h)
    (mul_nonneg hD (norm_nonneg h))
  · intro F
    have hi := Complex.conjCLE.toContinuousLinearMap.integrable_comp
      (extension_pairing hU hφ hχ F h).1
    change Integrable (fun z => star (E z * star (F z))) (spacetimeVolume d) at hi
    simpa only [star_mul, star_star] using hi
  · intro F
    change ‖∫ z, F z * star (E z) ∂spacetimeVolume d‖ ≤ _
    have heq : (∫ z, F z * star (E z) ∂spacetimeVolume d) =
        star (∫ z, E z * star (F z) ∂spacetimeVolume d) := by
      rw [← integral_star_eq]
      simp only [star_mul, star_star]
    rw [heq, norm_star, (extension_pairing hU hφ hχ F h).2]
    let g := graphAdjoint φ χ F
    calc
      _ ≤ ∫ ξ, ‖h ξ‖ * ‖g ξ‖ ∂dξ := by
        simpa only [norm_mul, norm_star] using
          (norm_integral_le_integral_norm (μ := dξ) (fun ξ => h ξ * star (g ξ)))
      _ ≤ (eLpNorm h 2 dξ).toReal * (eLpNorm g 2 dξ).toReal :=
        integral_mul_norm_le_L2 (Lp.memLp h) (adjoint_mem hU hφ hχ F)
      _ ≤ ‖h‖ * (D * (eLpNorm F (graphInputExponent d) (spacetimeVolume d)).toReal) := by
        rw [← Lp.norm_def]
        exact mul_le_mul_of_nonneg_left (hb F) (norm_nonneg h)
      _ = _ := by ring

/-- The graph extension theorem under a lower Lipschitz bound on the gradient.
The decay and the adjoint argument allow Hessians of any signature. -/
theorem separatedGraphExtension : Specs.FourierAN06.Oscillatory.separatedGraphExtensionType := by
  intro d U φ χ c hd hU hconv hφ hc hsep hχ
  obtain ⟨A, hA, hk⟩ := separated_kernel_decay hd hU hconv hφ hc hsep hχ
  obtain ⟨D, hD, hadj⟩ := adjoint_bound hd hU hφ hχ hA hk
  let B := (eLpNorm χ 2 (volume.restrict U)).toReal
  let C := max D B
  have hDC : D ≤ C := le_max_left _ _
  have hBC : B ≤ C := le_max_right _ _
  refine ⟨C, hD.trans_le hDC, fun r hr h => ?_⟩
  obtain ⟨hq, hqnorm⟩ := extension_endpoint hd hU hφ.continuousOn hχ hD.le hadj h
  have hC : 0 ≤ C * ‖h‖ := mul_nonneg (hD.le.trans hDC) (norm_nonneg h)
  let := graphExponents_conjugate hd
  have hq₀ : graphOutputExponent d ≠ 0 :=
    ENNReal.HolderConjugate.ne_zero (graphOutputExponent d) (graphInputExponent d)
  have hnorm : eLpNorm (graphExtension U φ χ h) r (spacetimeVolume d) ≤
      ENNReal.ofReal (C * ‖h‖) := by
    apply eLpNorm_le_of_pointwise_and_endpoint hq₀ ENNReal.ofReal_ne_top hr
      hq.aestronglyMeasurable
    · intro z
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((graphExtension_pointwise hU hχ h z).trans
        (mul_le_mul_of_nonneg_right hBC (norm_nonneg h)))
    · rw [← ENNReal.ofReal_toReal hq.eLpNorm_ne_top]
      exact ENNReal.ofReal_le_ofReal (hqnorm.trans
        (mul_le_mul_of_nonneg_right hDC (norm_nonneg h)))
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal hC hnorm⟩

end

end FourierAN06.Oscillatory
