import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingKernels
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section

open MeasureTheory Set Filter Function FourierTransform

set_option maxHeartbeats 1000000
open scoped SchwartzMap FourierTransform Laplacian Convolution Topology RealInnerProductSpace
  NNReal ENNReal InnerProductSpace ContDiff BoundedContinuousFunction

namespace FourierAN06.Testing.Reproducing

variable {d : ℕ}

private theorem finrank_space (d : ℕ) : Module.finrank ℝ (Space d) = d := by
  simp [Space]

private theorem space_nontrivial (hd : 0 < d) : Nontrivial (Space d) :=
  Module.finrank_pos_iff.mp (finrank_space d ▸ hd)

theorem exists_radial_bump : RadialBumpStatement := by
  intro d _
  let b : Space d → ℂ := fun x => (Real.smoothTransition (1 - ‖x‖ ^ 2) : ℝ)
  have hb0 : b 0 = 1 := by simp [b, Real.smoothTransition.one_of_one_le]
  have hbs : tsupport b ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    intro x hx
    by_contra h
    have hn : 1 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using h
    have hz : 1 - ‖x‖ ^ 2 ≤ 0 := by nlinarith
    exact hx (by simp [b, Real.smoothTransition.zero_of_nonpos hz])
  have hc : HasCompactSupport b :=
    (isCompact_closedBall (0 : Space d) 1).of_isClosed_subset isClosed_closure hbs
  have hs : ContDiff ℝ (⊤ : ℕ∞) b := by
    apply Complex.ofRealCLM.contDiff.comp
    exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_norm_sq (E := Space d) ℝ))
  refine ⟨hc.toSchwartzMap hs, ?_, ?_, ?_, hbs⟩
  · intro h
    have hh := congrArg (fun f : Kernel d => f 0) h
    exact one_ne_zero (hb0.symm.trans hh)
  · intro x
    exact Complex.ofReal_im _
  · intro x y h
    change b x = b y
    simp [b, h]

private theorem radial_even {H : Kernel d} (h : IsRadial H) : IsEven H :=
  fun x => h _ _ (norm_neg x)

private theorem fourier_radial {H : Kernel d} (h : IsRadial H) : IsRadial (𝓕 H) := by
  intro x y hxy
  let R : Space d ≃ₗᵢ[ℝ] Space d := (ℝ ∙ (x - y))ᗮ.reflection
  have hR : R x = y := Submodule.reflection_sub hxy
  rw [← hR]
  change ((𝓕 H : Kernel d) : Space d → ℂ) x = ((𝓕 H : Kernel d) : Space d → ℂ) (R x)
  rw [SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  calc
    _ = ∫ v : Space d, 𝐞 (-⟪R v, R x⟫) • H (R v) := by
      congr 1
      ext v
      rw [R.inner_map_map, h _ _ (R.norm_map v)]
    _ = _ := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun v => 𝐞 (-⟪v, R x⟫) • H v)

private theorem fourier_real_of_even {H : Kernel d} (hr : IsReal H) (he : IsEven H) :
    IsReal (𝓕 H) := by
  intro ξ
  have hc : ∀ x, (starRingEnd ℂ) (H x) = H x := fun x => Complex.conj_eq_iff_im.mpr (hr x)
  have hi : star (𝓕 H ξ) = 𝓕 H ξ := by
    change (starRingEnd ℂ) (((𝓕 H : Kernel d) : Space d → ℂ) ξ) =
      ((𝓕 H : Kernel d) : Space d → ℂ) ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp only [smul_eq_mul]
    rw [← integral_conj]
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, hc]
    calc
      _ = ∫ x : Space d, Complex.exp (↑(-2 * Real.pi * ⟪-x, ξ⟫) * Complex.I) * H (-x) := by
        congr 1
        ext x
        simp [he x, inner_neg_left]
      _ = _ := integral_neg_eq_self (fun x : Space d =>
        Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) * H x) volume
  exact Complex.conj_eq_iff_im.mp hi

private theorem fourier_zero_eq_integral (H : Kernel d) : 𝓕 H 0 = ∫ x, H x := by
  simp [SchwartzMap.fourier_coe, Real.fourier_eq]

private theorem fourier_laplacian (H : Kernel d) (ξ : Space d) :
    𝓕 (Δ H) ξ = ((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 H ξ := by
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, fourier_fourierInv_eq]
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
  simp [Complex.real_smul, mul_assoc]

private theorem fourier_laplacianPower (H : Kernel d) (k : ℕ) (ξ : Space d) :
    𝓕 (laplacianPower k H) ξ =
      (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) ^ k) * 𝓕 H ξ := by
  induction k with
  | zero => simp [laplacianPower]
  | succ k ih =>
    rw [laplacianPower, Function.iterate_succ_apply', ← laplacianPower,
      fourier_laplacian, ih]
    generalize (((-(2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ)) = z at *
    rw [pow_succ', mul_assoc]

private theorem laplacianPower_ne_zero {H : Kernel d} (h : H ≠ 0) (hd : 0 < d) (k : ℕ) :
    laplacianPower k H ≠ 0 := by
  letI := space_nontrivial hd
  intro hzero
  have hz : ∀ ξ : Space d, ξ ≠ 0 → 𝓕 H ξ = 0 := by
    intro ξ hξ
    have hh := fourier_laplacianPower H k ξ
    rw [hzero, FourierTransform.fourier_zero, zero_apply] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (by
      exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mul_ne_zero
        (neg_ne_zero.mpr (pow_ne_zero _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)))
        (pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)))))
  have hdense : Dense ({0}ᶜ : Set (Space d)) :=
    (dense_compl_singleton (0 : Space d))
  have hF : 𝓕 H = 0 := by
    ext ξ
    exact congrFun (Continuous.ext_on hdense (𝓕 H).continuous continuous_const hz) ξ
  apply h
  exact (fourierEquiv ℂ (Kernel d)).injective (by simpa using hF)

private theorem tsupport_laplacian_subset (H : Kernel d) : tsupport ((Δ H : Kernel d) : Space d → ℂ) ⊆ tsupport H := by
  classical
  rw [SchwartzMap.laplacian_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply closure_minimal _ isClosed_closure
  intro x hx
  by_contra h
  apply hx
  simp only [sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    by_contra hn
    exact h (SchwartzMap.tsupport_lineDerivOp_subset _ _
      (SchwartzMap.tsupport_lineDerivOp_subset _ _ (subset_tsupport _ hn)))

private theorem tsupport_laplacianPower_subset (H : Kernel d) (k : ℕ) :
    tsupport (laplacianPower k H) ⊆ tsupport H := by
  induction k with
  | zero => simp [laplacianPower]
  | succ k ih =>
    rw [laplacianPower, Function.iterate_succ_apply', ← laplacianPower]
    exact (tsupport_laplacian_subset _).trans ih


private theorem schwartz_norm_sub_le (H : Kernel d) (x y : Space d) :
    ‖H x - H y‖ ≤ SchwartzMap.seminorm ℝ 0 1 H * ‖x - y‖ := by
  let C : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 1 H, apply_nonneg _ _⟩
  have h : LipschitzWith C H := by
    apply lipschitzWith_of_nnnorm_fderiv_le H.differentiable
    intro x
    change ‖fderiv ℝ H x‖ ≤ SchwartzMap.seminorm ℝ 0 1 H
    rw [← norm_iteratedFDeriv_one]
    exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ H 1 x
  have hd := h.dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact hd

private theorem weighted_integrable_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} :
    Integrable f scaleMeasure ↔ IntegrableOn (fun t : ℝ => t⁻¹ • f t) (Ioi 0) := by
  rw [scaleMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  apply integrableOn_congr_fun _ measurableSet_Ioi
  intro x hx
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hx.out.le)]

private theorem weighted_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ → F) :
    (∫ t, f t ∂scaleMeasure) = ∫ t in Ioi 0, t⁻¹ • f t := by
  rw [scaleMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr hx.out.le)]

private theorem weighted_integral_on {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (f : ℝ → F) {s : Set ℝ}
    (hs : MeasurableSet s) (hpos : s ⊆ Ioi 0) :
    (∫ t in s, f t ∂scaleMeasure) = ∫ t in s, t⁻¹ • f t := by
  rw [scaleMeasure, restrict_withDensity hs, Measure.restrict_restrict hs,
    inter_eq_left.mpr hpos, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply setIntegral_congr_fun hs
  intro x hx
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos hx).out.le)]

private theorem weighted_integrable_on_iff {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {s : Set ℝ}
    (hs : MeasurableSet s) (hpos : s ⊆ Ioi 0) :
    IntegrableOn f s scaleMeasure ↔ IntegrableOn (fun t : ℝ => t⁻¹ • f t) s := by
  unfold IntegrableOn scaleMeasure
  rw [restrict_withDensity hs, Measure.restrict_restrict hs, inter_eq_left.mpr hpos,
    integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
  apply integrableOn_congr_fun _ hs
  intro x hx
  simp only [ENNReal.toReal_ofReal (inv_nonneg.mpr (hpos hx).out.le)]

private theorem ray_integrable (H : Kernel d) (hzero : H 0 = 0) (ξ : Space d) :
    Integrable (fun t : ℝ => ‖H (t • ξ)‖ ^ 2) scaleMeasure := by
  by_cases hξ : ξ = 0
  · simp [hξ, hzero]
  apply weighted_integrable_iff.mpr
  let C := SchwartzMap.seminorm ℝ 0 1 H * ‖ξ‖
  let D := SchwartzMap.seminorm ℝ 1 0 H / ‖ξ‖
  have hs (t : ℝ) (ht : 0 ≤ t) : ‖H (t • ξ)‖ ≤ t * C := by
    simpa [C, hzero, norm_smul, Real.norm_of_nonneg ht, mul_left_comm] using
      schwartz_norm_sub_le H (t • ξ) 0
  have hl (t : ℝ) (ht : 0 < t) : ‖H (t • ξ)‖ ≤ D / t := by
    apply (le_div_iff₀ ht).2
    apply (le_div_iff₀ (norm_pos_iff.mpr hξ)).2
    simpa [D, norm_smul, Real.norm_of_nonneg ht.le, mul_comm, mul_left_comm, mul_assoc] using
      SchwartzMap.norm_pow_mul_le_seminorm ℝ H 1 (t • ξ)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have hI : IntegrableOn (fun t : ℝ => C ^ 2 * t) (Ioc 0 1) volume :=
      ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    refine hI.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hp : 0 < t := ht.1
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹ • ‖H (t • ξ)‖ ^ 2), smul_eq_mul]
    calc
      t⁻¹ * ‖H (t • ξ)‖ ^ 2 ≤ t⁻¹ * (t * C) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hs t hp.le) _) (inv_nonneg.mpr hp.le)
      _ = C ^ 2 * t := by field_simp [ht.1.ne']
  · have hI := (integrableOn_Ioi_rpow_of_lt (a := -3) (c := 1) (by norm_num) one_pos).const_mul (D ^ 2)
    refine hI.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hp : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹ • ‖H (t • ξ)‖ ^ 2), smul_eq_mul]
    calc
      t⁻¹ * ‖H (t • ξ)‖ ^ 2 ≤ t⁻¹ * (D / t) ^ 2 := by
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hl t hp) _) (inv_nonneg.mpr hp.le)
      _ = D ^ 2 * t ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -↑(3 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
        field_simp

private theorem rayMass_smul_argument (H : Kernel d) {c : ℝ} (hc : 0 < c) (ξ : Space d) :
    rayMass H (c • ξ) = rayMass H ξ := by
  simp only [rayMass, weighted_integral, smul_eq_mul]
  let g := fun t : ℝ => t⁻¹ * ‖𝓕 H (t • ξ)‖ ^ 2
  trans c • ∫ t in Ioi 0, g (c * t)
  · rw [← integral_smul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hct : t⁻¹ = c * (c * t)⁻¹ := by field_simp [hc.ne', (mem_Ioi.mp ht).ne']
    simp only [g, smul_eq_mul, smul_smul, mul_comm t c]
    rw [← mul_assoc, ← hct]
  · simpa using integral_comp_mul_left_Ioi' g 0 hc

private theorem rayMass_eq_of_radial {H : Kernel d} (h : IsRadial (𝓕 H))
    {ξ η : Space d} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    rayMass H ξ = rayMass H η := by
  let c := ‖ξ‖ / ‖η‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hξ) (norm_pos_iff.mpr hη)
  rw [← rayMass_smul_argument H hc η]
  unfold rayMass
  congr 1
  funext t
  rw [h (t • ξ) (t • c • η) (by
    simp [c, norm_smul, Real.norm_of_nonneg hc.le, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hη)])]

private theorem rayMass_pos_of_value {H : Kernel d} (hzero : 𝓕 H 0 = 0)
    {ξ : Space d} (hvalue : 𝓕 H ξ ≠ 0) : 0 < rayMass H ξ := by
  rw [rayMass, weighted_integral]
  let U := Ioi (0 : ℝ) ∩ support (fun t : ℝ => 𝓕 H (t • ξ))
  have hU : IsOpen U := isOpen_Ioi.inter ((𝓕 H).continuous.comp
    (continuous_id.smul continuous_const)).isOpen_support
  have h1 : (1 : ℝ) ∈ U := ⟨mem_Ioi.mpr one_pos, by simpa using hvalue⟩
  apply (integral_pos_iff_support_of_nonneg_ae _ (weighted_integrable_iff.mp
    (ray_integrable (𝓕 H) hzero ξ))).mpr
  · refine (hU.measure_pos volume ⟨1, h1⟩).trans_le ?_
    rw [Measure.restrict_apply]
    · apply measure_mono
      rintro t ⟨ht, hv⟩
      exact ⟨mul_ne_zero (inv_ne_zero ht.out.ne') (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)), ht⟩
    · exact measurableSet_support (by fun_prop)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t (ht : 0 < t)
    change 0 ≤ t⁻¹ * _
    positivity

private theorem fourier_laplacianPower_zero (b : Kernel d) {k : ℕ} (hk : 0 < k) :
    𝓕 (laplacianPower k b) 0 = 0 := by
  rw [fourier_laplacianPower]
  simp [zero_pow hk.ne']


private theorem iteratedFDeriv_pow_mul_zero {q g : Space d → ℂ}
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hq0 : q 0 = 0) (hq1 : fderiv ℝ q 0 = 0) (k n : ℕ) (hn : n < 2 * k) :
    iteratedFDeriv ℝ n (fun x => q x ^ k * g x) 0 = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    have hnorm := norm_iteratedFDeriv_mul_le hq ((hq.pow k).mul hg) (0 : Space d)
      (n := n) (by simp)
    have hsum : (∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i q 0‖ *
          ‖iteratedFDeriv ℝ (n - i) (fun x => q x ^ k * g x) 0‖) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hile := Finset.mem_range.mp hi
      rcases i with _ | i
      · simp [iteratedFDeriv_zero_eq_comp, hq0]
      rcases i with _ | i
      · simp [norm_iteratedFDeriv_one, hq1]
      · rw [ih (n - (i + 1 + 1)) (by omega)]
        simp
    have he : (fun x => q x ^ (k + 1) * g x) =
        (fun x => q x * (q x ^ k * g x)) := by
      funext x
      rw [pow_succ', mul_assoc]
    rw [he]
    apply norm_le_zero_iff.mp
    exact hnorm.trans_eq hsum

private theorem iteratedFDeriv_fourier_laplacianPower_zero (b : Kernel d) {k n : ℕ}
    (hn : n < 2 * k) :
    iteratedFDeriv ℝ n ((𝓕 (laplacianPower k b) : Kernel d) : Space d → ℂ) 0 = 0 := by
  let q : Space d → ℂ := fun x => ((-(2 * Real.pi) ^ 2 * ‖x‖ ^ 2 : ℝ) : ℂ)
  have hf : ((𝓕 (laplacianPower k b) : Kernel d) : Space d → ℂ) =
      fun x => q x ^ k * 𝓕 b x := funext (fourier_laplacianPower b k)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_norm_sq (E := Space d) ℝ))
  have hd : HasFDerivAt (fun x : Space d => ‖x‖ ^ 2) (0 : Space d →L[ℝ] ℝ) 0 := by
    simpa using (hasStrictFDerivAt_norm_sq (0 : Space d)).hasFDerivAt
  have hq' : HasFDerivAt q (0 : Space d →L[ℝ] ℂ) 0 := by
    simpa only [q, Complex.ofRealCLM_apply, Function.comp_def, Pi.mul_apply, ContinuousLinearMap.comp_zero,
      smul_zero, add_zero] using Complex.ofRealCLM.hasFDerivAt.comp (0 : Space d)
      ((hasFDerivAt_const (c := -(2 * Real.pi) ^ 2) (0 : Space d)).mul hd)
  rw [hf]
  exact iteratedFDeriv_pow_mul_zero hq (𝓕 b).smooth'
    (by simp [q]) hq'.fderiv k n hn

private theorem moment_eq_zero_of_fourier_deriv (H : Kernel d) (α : Fin d → ℕ)
    (h : iteratedFDeriv ℝ (∑ j, α j) ((𝓕 H : Kernel d) : Space d → ℂ) 0 = 0) :
    ∫ x : Space d, H x * ∏ j, (x j : ℂ) ^ α j = 0 := by
  classical
  let n := ∑ j, α j
  let e : (Σ j : Fin d, Fin (α j)) ≃ Fin n :=
    (Fintype.equivFin _).trans (finCongr (by simp [n, Fintype.card_sigma]))
  let m : Fin n → Space d := fun i => EuclideanSpace.basisFun (Fin d) ℝ (e.symm i).1
  let f : Space d → ContinuousMultilinearMap ℝ (fun _ : Fin n => Space d) ℂ :=
    fun x => VectorFourier.fourierPowSMulRight (innerSL ℝ) H x n
  have hfi : Integrable f := VectorFourier.integrable_fourierPowSMulRight _
    (H.integrable_pow_mul volume n) H.continuous.aestronglyMeasurable
  have hd : iteratedFDeriv ℝ n (𝓕 (H : Space d → ℂ)) = 𝓕 f :=
    Real.iteratedFDeriv_fourier (N := ⊤) (fun j _ => H.integrable_pow_mul volume j)
      H.continuous.aestronglyMeasurable (by simp)
  rw [SchwartzMap.fourier_coe, hd] at h
  have hm := congrArg (fun A : ContinuousMultilinearMap ℝ
    (fun _ : Fin n => Space d) ℂ => A m) h
  change 𝓕 f 0 m = 0 at hm
  rw [Real.fourier_continuousMultilinearMap_apply hfi, Real.fourier_eq] at hm
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, f,
    VectorFourier.fourierPowSMulRight_apply,
    Complex.real_smul, smul_eq_mul] at hm
  change (∫ x : Space d, (- (2 * (Real.pi : ℂ) * Complex.I)) ^ n *
    (((∏ i, inner ℝ x (m i) : ℝ) : ℂ) * H x)) = 0 at hm
  have hprod (x : Space d) : ((∏ i, inner ℝ x (m i) : ℝ) : ℂ) =
      ∏ j, (x j : ℂ) ^ α j := by
    simp only [Complex.ofReal_prod, m, EuclideanSpace.inner_basisFun_real]
    calc
      _ = ∏ i : (Σ j : Fin d, Fin (α j)), (x i.1 : ℂ) :=
        Fintype.prod_equiv e.symm _ _ (fun _ => rfl)
      _ = _ := by rw [Fintype.prod_sigma]; simp
  simp only [hprod] at hm
  rw [integral_const_mul] at hm
  have hne : (- (2 * (Real.pi : ℂ) * Complex.I)) ^ n ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero))
  have hz := (mul_eq_zero.mp hm).resolve_left hne
  simpa only [mul_comm (∏ j, _)] using hz

private theorem laplacianPower_moments (b : Kernel d) (k m : ℕ) (h : m < 2 * k) :
    HasVanishingMoments (laplacianPower k b) m := by
  intro α ha
  exact moment_eq_zero_of_fourier_deriv _ α
    (iteratedFDeriv_fourier_laplacianPower_zero b (ha.trans_lt h))

private theorem laplacianPower_radial (b : Kernel d) (hb : IsRadial b) (k : ℕ) :
    IsRadial (laplacianPower k b) := by
  have hf : IsRadial (𝓕 (laplacianPower k b)) := by
    intro x y hxy
    rw [fourier_laplacianPower, fourier_laplacianPower, hxy, fourier_radial hb x y hxy]
  have hInv : IsRadial (𝓕⁻ (𝓕 (laplacianPower k b))) := by
    rw [SchwartzMap.fourierInv_apply_eq]
    intro x y hxy
    exact fourier_radial hf (-x) (-y) (by simpa using hxy)
  simpa using hInv

private theorem laplacianPower_real (b : Kernel d) (hb : IsRadialBump b) (k : ℕ) :
    IsReal (laplacianPower k b) := by
  have hf : IsReal (𝓕 (laplacianPower k b)) := by
    intro x
    rw [fourier_laplacianPower]
    have hr := fourier_real_of_even hb.2.1 (radial_even hb.2.2.1) x
    rw [← Complex.ofReal_pow, Complex.mul_im]
    rw [Complex.ofReal_im, hr, mul_zero, zero_mul, add_zero]
  have he : IsEven (𝓕 (laplacianPower k b)) :=
    radial_even (fourier_radial (laplacianPower_radial b hb.2.2.1 k))
  have hInv : IsReal (𝓕⁻ (𝓕 (laplacianPower k b))) := by
    rw [SchwartzMap.fourierInv_apply_eq]
    exact fun x => fourier_real_of_even hf he (-x)
  simpa using hInv

private theorem rayMass_smul (H : Kernel d) (c : ℝ) (ξ : Space d) :
    rayMass (c • H) ξ = c ^ 2 * rayMass H ξ := by
  simp only [rayMass, fourier_smul, smul_apply, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, integral_const_mul]

theorem normalize_laplacian_power : NormalizationStatement := by
  intro d hd k hk b hb
  let H := laplacianPower k b
  have hz : 𝓕 H 0 = 0 := fourier_laplacianPower_zero b hk
  have hF : (𝓕 H : Kernel d) ≠ 0 := by
    intro h
    apply laplacianPower_ne_zero hb.1 hd k
    apply (fourierEquiv ℂ (Kernel d)).injective
    change (𝓕 H : Kernel d) = 𝓕 (0 : Kernel d)
    rw [FourierTransform.fourier_zero, h]
  obtain ⟨ξ, hξ⟩ : ∃ ξ, 𝓕 H ξ ≠ 0 := by
    by_contra! hh
    apply hF
    ext ξ
    simpa using hh ξ
  have hξ0 : ξ ≠ 0 := fun hh => hξ (hh ▸ hz)
  let M := rayMass H ξ
  have hM : 0 < M := rayMass_pos_of_value hz hξ
  let c := (Real.sqrt M)⁻¹
  have hc : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hM)
  have hr := laplacianPower_radial b hb.2.2.1 k
  have hm (η : Space d) (hη : η ≠ 0) : rayMass H η = M :=
    rayMass_eq_of_radial (fourier_radial hr) hη hξ0
  refine ⟨c, hc, fun η hη => ?_, ?_, ?_⟩
  · rw [hm η hη]
    exact ⟨hM, rfl⟩
  · constructor
    · intro x
      rw [smul_apply, Complex.real_smul, Complex.mul_im]
      simp [laplacianPower_real b hb k x, H]
    · intro x
      simp only [smul_apply, radial_even hr x]
    · intro x y hxy
      simp only [smul_apply, hr x y hxy]
    · refine (closure_minimal ?_ isClosed_closure).trans
        ((tsupport_laplacianPower_subset b k).trans hb.2.2.2)
      intro x hx
      apply subset_tsupport H
      intro hx0
      apply hx
      change (c • H) x = 0
      rw [smul_apply, hx0, smul_zero]
    · rw [← fourier_zero_eq_integral, fourier_smul, smul_apply, hz, smul_zero]
    · intro η
      apply ray_integrable
      rw [fourier_smul, smul_apply, hz, smul_zero]
    · intro η hη
      rw [rayMass_smul, hm η hη]
      dsimp [c]
      rw [inv_pow, Real.sq_sqrt hM.le, inv_mul_cancel₀ hM.ne']
  · intro m hmk α hα
    simp only [smul_apply, Complex.real_smul, mul_assoc, integral_const_mul,
      laplacianPower_moments b k m hmk α hα, mul_zero, H]


/-- The usual dilation as an element of Schwartz space. -/
def dilate (H : Kernel d) {t : ℝ} (ht : t ≠ 0) : Kernel d :=
  (t ^ d)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ (Space d) t⁻¹ (inv_ne_zero ht)).toContinuousLinearEquiv H

@[simp] theorem dilate_apply (H : Kernel d) {t : ℝ} (ht : t ≠ 0) (x : Space d) :
    dilate H ht x = scale H t x := rfl

private theorem integral_scale_pair (H : Kernel d) {t : ℝ} (ht : 0 < t)
    (u : Space d → ℂ) :
    ∫ x, scale H t x * u x = ∫ x, H x * u (t • x) := by
  let g : Space d → ℂ := fun x => H x * u (t • x)
  have hg (x : Space d) : scale H t x * u x = (t ^ d)⁻¹ • g (t⁻¹ • x) := by
    simp [g, scale, smul_smul, mul_inv_cancel₀ ht.ne', mul_assoc]
  simp only [hg]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume g ht.le,
    finrank_space, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

private theorem integral_norm_scale (H : Kernel d) {t : ℝ} (ht : 0 < t) :
    ∫ x, ‖scale H t x‖ = ∫ x, ‖H x‖ := by
  simp only [scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg ht.le _))]
  change (∫ x : Space d, (t ^ d)⁻¹ • ‖H (t⁻¹ • x)‖) = _
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume (fun x => ‖H x‖) ht.le,
    finrank_space, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

theorem fourier_dilate (H : Kernel d) {t : ℝ} (ht : 0 < t) (ξ : Space d) :
    𝓕 (dilate H ht.ne') ξ = 𝓕 H (t • ξ) := by
  change ((𝓕 (dilate H ht.ne') : Kernel d) : Space d → ℂ) ξ =
    ((𝓕 H : Kernel d) : Space d → ℂ) (t • ξ)
  simp only [SchwartzMap.fourier_coe, Real.fourier_eq, dilate_apply, Circle.smul_def]
  calc
    _ = ∫ x : Space d, scale H t x * (𝐞 (-⟪x, ξ⟫) : ℂ) := by
      simp only [smul_eq_mul, mul_comm]
    _ = ∫ x : Space d, H x * (𝐞 (-⟪t • x, ξ⟫) : ℂ) := integral_scale_pair H ht _
    _ = _ := by
      simp only [real_inner_smul_left, real_inner_smul_right, Circle.smul_def, smul_eq_mul, mul_comm]

private abbrev mulCLM := ContinuousLinearMap.mul ℂ ℂ

/-- Schwartz convolution with complex multiplication. -/
def kernelConvolution (H K : Kernel d) : Kernel d :=
  SchwartzMap.convolution mulCLM H K

@[simp] theorem kernelConvolution_apply (H K : Kernel d) (x : Space d) :
    kernelConvolution H K x = convolution H K x :=
  SchwartzMap.convolution_apply mulCLM H K x

private theorem convolution_apply (f g : Space d → ℂ) (x : Space d) :
    convolution f g x = ∫ y, f y * g (x - y) := rfl

theorem convolution_scale (H K : Kernel d) {t : ℝ} (ht : 0 < t) (x : Space d) :
    convolution (scale H t) (scale K t) x = scale (kernelConvolution H K) t x := by
  rw [convolution_apply, integral_scale_pair _ ht]
  simp only [scale, smul_apply, kernelConvolution_apply, convolution_apply,
    smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [← integral_smul]
  congr 1
  ext y
  simp only [Complex.real_smul]
  ring

private theorem kernelSquare_support {ψ : Kernel d}
    (hs : tsupport ψ ⊆ Metric.closedBall 0 1) :
    tsupport (kernelConvolution ψ ψ) ⊆ Metric.closedBall 0 2 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra! h
  have hx2 : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using h
  apply hx
  rw [kernelConvolution_apply, convolution_apply]
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases hy : ‖y‖ ≤ 1
  · have hxy : 1 < ‖x - y‖ := by
      have htri := norm_add_le (x - y) y
      rw [sub_add_cancel] at htri
      linarith
    have hz : ψ (x - y) = 0 := by
      by_contra hz
      have := hs (subset_tsupport _ hz)
      exact hxy.not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using this)
    simp [hz]
  · have hz : ψ y = 0 := by
      by_contra hz
      have := hs (subset_tsupport _ hz)
      exact hy (by simpa [Metric.mem_closedBall, dist_zero_right] using this)
    simp [hz]

private theorem kernelSquare_radial {ψ : Kernel d} (h : IsRadial ψ) :
    IsRadial (kernelConvolution ψ ψ) := by
  intro x y hxy
  let R : Space d ≃ₗᵢ[ℝ] Space d := (ℝ ∙ (x - y))ᗮ.reflection
  have hR : R x = y := Submodule.reflection_sub hxy
  rw [kernelConvolution_apply, kernelConvolution_apply, convolution_apply, convolution_apply,
    ← hR]
  calc
    _ = ∫ v : Space d, ψ (R v) * ψ (R x - R v) := by
      congr 1
      ext v
      rw [← map_sub, h _ _ (R.norm_map v), h _ _ (R.norm_map (x - v))]
    _ = _ := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun v => ψ v * ψ (R x - v))

private theorem kernelSquare_real {ψ : Kernel d} (h : IsReal ψ) :
    IsReal (kernelConvolution ψ ψ) := by
  intro x
  change Complex.imCLM (kernelConvolution ψ ψ x) = 0
  rw [kernelConvolution_apply, convolution_apply, ← Complex.imCLM.integral_comp_comm]
  · apply integral_eq_zero_of_ae
    filter_upwards with y
    change (ψ y * ψ (x - y)).im = 0
    rw [Complex.mul_im, h y, h (x - y), mul_zero, zero_mul, add_zero]
  · exact (ConvolutionExists.of_memLp_memLp mulCLM (ψ.memLp 2) (ψ.memLp 2)) x

private theorem kernelSquare_fourier {ψ : Kernel d} (hr : IsReal ψ) (he : IsEven ψ)
    (ξ : Space d) :
    𝓕 (kernelConvolution ψ ψ) ξ = (‖𝓕 ψ ξ‖ ^ 2 : ℝ) := by
  rw [kernelConvolution, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
  change 𝓕 ψ ξ * 𝓕 ψ ξ = _
  have him := fourier_real_of_even hr he ξ
  rw [Complex.sq_norm, Complex.normSq_apply, him, mul_zero, add_zero]
  have hreal : ((𝓕 ψ ξ).re : ℂ) = 𝓕 ψ ξ := Complex.ext (by simp) (by simpa using him.symm)
  rw [Complex.ofReal_mul, hreal]

private theorem kernelSquare_mean_zero {ψ : Kernel d}
    (h : IsNormalizedKernel ψ) : ∫ x, kernelConvolution ψ ψ x = 0 := by
  rw [← fourier_zero_eq_integral, kernelSquare_fourier h.real h.even,
    fourier_zero_eq_integral, h.meanZero]
  simp


universe u

private theorem contDiff_integral_unitInterval {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (n : ℕ) {g : E × ℝ → F} (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x => ∫ s in (0 : ℝ)..1, g (x, s)) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.mpr
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun x t => g (x, t)) hg.continuous 0 1)
  | succ n ih =>
    let A := ContinuousLinearMap.inl ℝ E ℝ
    let D : E × ℝ → E →L[ℝ] F := fun z => (fderiv ℝ g z).comp A
    have hD : ContDiff ℝ n D :=
      (hg.fderiv_right (m := n) (by norm_cast)).clm_comp contDiff_const
    have hderiv (x : E) (s : ℝ) :
        HasFDerivAt (fun y => g (y, s)) (D (x, s)) x := by
      have hx := (hg.differentiable (by simp)).differentiableAt (x := (x, s)) |>.hasFDerivAt
      have hA : HasFDerivAt (fun y : E => (y, s)) A x := by
        simpa only [A, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
          using A.hasFDerivAt.add_const (x := x) (0, s)
      exact hx.comp x hA
    have hI (x : E) : HasFDerivAt (fun y => ∫ s in (0 : ℝ)..1, g (y, s))
        (∫ s in (0 : ℝ)..1, D (x, s)) x := by
      obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
        (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
          hD.continuous.continuousOn
      apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (s := Metric.ball x 1) (bound := fun _ => C) (Metric.ball_mem_nhds x one_pos)
      · exact Eventually.of_forall fun y =>
          (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · exact (hg.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
      · exact (hD.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      · refine Eventually.of_forall fun t ht y hy => hC (y, t) ⟨Metric.ball_subset_closedBall hy, ?_⟩
        exact uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ uIoc_subset_uIcc ht
      · exact intervalIntegrable_const
      · exact Eventually.of_forall fun t _ y _ => hderiv y t
    have hfd : fderiv ℝ (fun y => ∫ s in (0 : ℝ)..1, g (y, s)) =
        fun y => ∫ s in (0 : ℝ)..1, D (y, s) := funext fun y => (hI y).fderiv
    rw [show (↑(n + 1) : ℕ∞ω) = (n : ℕ∞ω) + 1 by simp]
    exact contDiff_succ_iff_fderiv.mpr
      ⟨fun x => (hI x).differentiableAt, by simp, hfd ▸ ih hD⟩

/-- The radial primitive of the self-convolution, written as an integral on a fixed interval. -/
private def lowKernel (K : Kernel d) (x : Space d) : ℂ :=
  ∫ s in (0 : ℝ)..1, s ^ (d - 1) • K (s • x)

private theorem lowKernel_smooth (K : Kernel d) : ContDiff ℝ (⊤ : ℕ∞) (lowKernel K) := by
  apply contDiff_infty.mpr
  intro n
  apply contDiff_integral_unitInterval n (g := fun p : Space d × ℝ => p.2 ^ (d - 1) • K (p.2 • p.1))
  exact (contDiff_snd.pow _).smul
    ((K.smooth'.of_le (by simp : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))).comp (contDiff_snd.smul contDiff_fst))

private theorem lowKernel_radialPrimitive (K : Kernel d) (hd : 0 < d) {c : ℝ}
    (hc : 0 < c) (x : Space d) :
    lowKernel K (c • x) = (c ^ d)⁻¹ • ∫ s in (0 : ℝ)..c, s ^ (d - 1) • K (s • x) := by
  have hsub := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1) (fun s : ℝ => s ^ (d - 1) • K (s • x)) c
  have hcomp (s : ℝ) : (c * s) ^ (d - 1) • K ((c * s) • x) =
      c ^ (d - 1) • (s ^ (d - 1) • K (s • (c • x))) := by
    rw [mul_pow, smul_smul, smul_smul, mul_comm s c]
  have he : c * c ^ (d - 1) = c ^ d := by
    conv_rhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hd), pow_succ']
  simp only [mul_zero, mul_one] at hsub
  have hf : (fun s : ℝ => (c * s) ^ (d - 1) • K ((c * s) • x)) =
    fun s => c ^ (d - 1) • (s ^ (d - 1) • K (s • (c • x))) := funext hcomp
  rw [hf, intervalIntegral.integral_smul, smul_smul, he] at hsub
  rw [← hsub, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_smul]
  rfl

private theorem lowKernel_support (K : Kernel d) (hd : 0 < d) (hrad : IsRadial K)
    (hk : tsupport K ⊆ Metric.closedBall 0 2) (hmass : ∫ x, K x = 0) :
    tsupport (lowKernel K) ⊆ Metric.closedBall 0 2 := by
  letI := space_nontrivial hd
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra! hx'
  let c := ‖x‖
  have hc : 2 < c := by simpa [c, Metric.mem_closedBall, dist_zero_right] using hx'
  have hc0 : 0 < c := by linarith
  let e : Space d := c⁻¹ • x
  have he : ‖e‖ = 1 := by simp [e, c, norm_smul, norm_ne_zero_iff.mp hc0.ne']
  let f : ℝ → ℂ := fun s => K (s • e)
  have hf (y : Space d) : f ‖y‖ = K y := by
    apply hrad
    simp [f, norm_smul, he]
  have hpolar := integral_fun_norm_addHaar (volume : Measure (Space d)) f
  simp only [hf, finrank_space, hmass] at hpolar
  have hcoeff : (volume : Measure (Space d)).real (Metric.ball 0 1) ≠ 0 := by
    apply ne_of_gt
    exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hzero : ∫ s in Ioi (0 : ℝ), s ^ (d - 1) • f s = 0 := by
    rw [← smul_assoc, nsmul_eq_mul] at hpolar
    exact (smul_eq_zero.mp hpolar.symm).resolve_left
      (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') hcoeff)
  have hcut : ∫ s in (0 : ℝ)..c, s ^ (d - 1) • K (s • e) = 0 := by
    change (∫ s in (0 : ℝ)..c, s ^ (d - 1) • f s) = 0
    rw [intervalIntegral.integral_of_le hc0.le, ← hzero, ← Ioc_union_Ioi_eq_Ioi hc0.le]
    symm
    apply integral_union_eq_left_of_forall measurableSet_Ioi
    intro s hs'
    have hse : 2 < ‖s • e‖ := by
      rw [norm_smul, he, mul_one, Real.norm_of_nonneg (hc0.trans hs').le]
      exact hc.trans hs'
    have hK : K (s • e) = 0 := by
      by_contra hne
      have hh := hk (subset_tsupport _ hne)
      exact hse.not_ge (by simpa [Metric.mem_closedBall, dist_zero_right] using hh)
    change s ^ (d - 1) • K (s • e) = 0
    rw [hK, smul_zero]
  apply hx
  have hce : c • e = x := by simp [e, smul_smul, hc0.ne']
  rw [← hce, lowKernel_radialPrimitive K hd hc0, hcut, smul_zero]

private theorem scale_lowKernel_eq_primitive (K Φ : Kernel d) (hd : 0 < d)
    (hΦ : (Φ : Space d → ℂ) = lowKernel K) {t : ℝ} (ht : 0 < t) (x : Space d) :
    scale Φ t x = ∫ s in (0 : ℝ)..t⁻¹, s ^ (d - 1) • K (s • x) := by
  simp only [scale, hΦ, lowKernel_radialPrimitive K hd (inv_pos.mpr ht),
    inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht.ne'), one_smul]

private theorem continuousOn_weighted_scale (K : Kernel d) (x : Space d) :
    ContinuousOn (fun t : ℝ => t⁻¹ • scale K t x) (Ioi 0) := by
  have hInv : ContinuousOn (fun t : ℝ => t⁻¹) (Ioi 0) :=
    continuousOn_id.inv₀ (fun _ ht => (mem_Ioi.mp ht).ne')
  have hPow : ContinuousOn (fun t : ℝ => (t ^ d)⁻¹) (Ioi 0) :=
    (continuousOn_id.pow _).inv₀ (fun _ ht => pow_ne_zero _ (mem_Ioi.mp ht).ne')
  exact hInv.smul (hPow.smul (K.continuous.comp_continuousOn (hInv.smul continuousOn_const)))

private theorem finite_window_primitive (K Φ : Kernel d) (hd : 0 < d)
    (hΦ : (Φ : Space d → ℂ) = lowKernel K) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (x : Space d) :
    IntegrableOn (fun t => scale K t x) (Ioc a b) scaleMeasure ∧
      (∫ t in Ioc a b, scale K t x ∂scaleMeasure) = scale Φ a x - scale Φ b x := by
  have hpos : Ioc a b ⊆ Ioi 0 := fun _ ht => ha.trans ht.1
  have hpos' : Icc a b ⊆ Ioi 0 := fun _ ht => ha.trans_le ht.1
  have hI := ((continuousOn_weighted_scale K x).mono hpos').intervalIntegrable_of_Icc (μ := volume) hab.le
  refine ⟨(weighted_integrable_on_iff measurableSet_Ioc hpos).mpr hI.1, ?_⟩
  rw [weighted_integral_on _ measurableSet_Ioc hpos, ← intervalIntegral.integral_of_le hab.le,
    scale_lowKernel_eq_primitive K Φ hd hΦ ha,
    scale_lowKernel_eq_primitive K Φ hd hΦ (ha.trans hab)]
  let w : ℝ → ℂ := fun s => s ^ (d - 1) • K (s • x)
  have hw : Continuous w := by unfold w; fun_prop
  have hD (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun t => ∫ s in (0 : ℝ)..t⁻¹, w s)
        (-(t⁻¹ • scale K t x)) t := by
    have hh0 := intervalIntegral.integral_hasDerivAt_right
      (hw.intervalIntegrable 0 t⁻¹) hw.stronglyMeasurable.stronglyMeasurableAtFilter hw.continuousAt
    have hh := hh0.scomp t ((hasDerivAt_id t).inv ht.ne')
    convert hh using 1
    · rfl
    simp only [scale, w, id_eq, one_div, div_pow, smul_smul, ← neg_smul, inv_pow]
    congr 1
    have hdp : t ^ d = t * t ^ (d - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hd), pow_succ']
    rw [hdp]
    field_simp
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hD t (hpos' ((uIcc_of_le hab.le) ▸ ht))) hI.neg
  rw [intervalIntegral.integral_neg] at hh
  exact neg_eq_iff_eq_neg.mp hh |>.trans (neg_sub _ _)


private instance : SigmaFinite scaleMeasure := by unfold scaleMeasure; infer_instance

private theorem integrableOn_const_scaleMeasure {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (c : ℝ) : IntegrableOn (fun _ => c) (Ioc a b) scaleMeasure := by
  apply (weighted_integrable_on_iff measurableSet_Ioc (fun _ ht => ha.trans ht.1)).mpr
  exact ((continuousOn_id.inv₀ (fun t (ht : t ∈ Icc a b) => (ha.trans_le ht.1).ne')).smul
    continuousOn_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self

private theorem scale_window_fubini (K : Kernel d) (u : Space d → ℂ) (hu : Measurable u)
    {C : ℝ} (hC : ∀ x, ‖u x‖ ≤ C) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    IntegrableOn (fun t => ∫ x, scale K t x * u x) (Ioc a b) scaleMeasure ∧
    (∫ t in Ioc a b, (∫ x, scale K t x * u x) ∂scaleMeasure) =
      ∫ x, (∫ t in Ioc a b, scale K t x * u x ∂scaleMeasure) := by
  let μ := scaleMeasure.restrict (Ioc a b)
  let F : ℝ × Space d → ℂ := fun p => scale K p.1 p.2 * u p.2
  have hF : Measurable F := by
    have hc := K.continuous
    unfold F scale
    fun_prop
  have hi : Integrable F (μ.prod volume) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    have hpos : ∀ᵐ t ∂μ, 0 < t :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => ha.trans ht.1
    have hs : ∀ᵐ t ∂μ, Integrable (fun x => F (t, x)) volume := by
      filter_upwards [hpos] with t ht
      have hk := (dilate K ht.ne').integrable (μ := volume)
      have hk' : Integrable (scale K t) := hk
      exact hk'.mul_bdd hu.aestronglyMeasurable (Eventually.of_forall hC)
    refine ⟨hs, ?_⟩
    apply (integrableOn_const_scaleMeasure ha hab (C * ∫ x, ‖K x‖)).mono'
    · exact hF.aestronglyMeasurable.norm.integral_prod_right'
    · filter_upwards [hpos, hs] with t ht hi
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_norm_scale K ht,
        ← integral_const_mul]
      apply integral_mono hi.norm (((dilate K ht.ne').integrable (μ := volume)).norm.const_mul C)
      intro x
      simp only [F, norm_mul, dilate_apply]
      exact (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _))
  exact ⟨hi.integral_prod_left, integral_integral_swap hi⟩

private theorem scale_window_pairing (K Φ : Kernel d) (hd : 0 < d)
    (hΦ : (Φ : Space d → ℂ) = lowKernel K) (u : Space d → ℂ) (hu : Measurable u)
    {C : ℝ} (hC : ∀ x, ‖u x‖ ≤ C) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t in Ioc a b, (∫ x, scale K t x * u x) ∂scaleMeasure) =
      (∫ x, scale Φ a x * u x) - ∫ x, scale Φ b x * u x := by
  have hl (t : ℝ) (ht : 0 < t) : Integrable (fun x => scale Φ t x * u x) := by
    have hh := (dilate Φ ht.ne').integrable (μ := volume)
    have hh' : Integrable (scale Φ t) := hh
    exact hh'.mul_bdd hu.aestronglyMeasurable (Eventually.of_forall hC)
  rw [(scale_window_fubini K u hu hC ha hab).2, ← integral_sub (hl a ha) (hl b (ha.trans hab))]
  congr 1
  ext x
  rw [integral_mul_const, (finite_window_primitive K Φ hd hΦ ha hab x).2, sub_mul]

private theorem fourier_window_of_kernel_identity (ψ Φ : Kernel d)
    (hψ : IsNormalizedKernel ψ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hwindow : ∀ x, IntegrableOn (fun t => scale (kernelConvolution ψ ψ) t x)
        (Ioc a b) scaleMeasure ∧
        (∫ t in Ioc a b, scale (kernelConvolution ψ ψ) t x ∂scaleMeasure) =
          scale Φ a x - scale Φ b x)
    (ξ : Space d) :
    (((∫ t in Ioc a b, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) : ℝ) : ℂ) =
      𝓕 Φ (a • ξ) - 𝓕 Φ (b • ξ) := by
  let u : Space d → ℂ := fun x => (𝐞 (-⟪x, ξ⟫) : ℂ)
  have hu : Measurable u := by fun_prop
  have hC : ∀ x, ‖u x‖ ≤ 1 := fun x => le_of_eq (Circle.norm_coe _)
  let K := kernelConvolution ψ ψ
  have hpair (G : Kernel d) {t : ℝ} (ht : 0 < t) :
      (∫ x, scale G t x * u x) = 𝓕 G (t • ξ) := by
    rw [← fourier_dilate G ht]
    change (∫ x, scale G t x * u x) =
      ((𝓕 (dilate G ht.ne') : Kernel d) : Space d → ℂ) ξ
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simp only [Circle.smul_def, smul_eq_mul, dilate_apply, u, mul_comm]
  have hPaired : (∫ t in Ioc a b, (∫ x, scale K t x * u x) ∂scaleMeasure) =
      𝓕 Φ (a • ξ) - 𝓕 Φ (b • ξ) := by
    rw [← hpair Φ ha, ← hpair Φ (ha.trans hab)]
    have hi (t : ℝ) (ht : 0 < t) : Integrable (fun x => scale Φ t x * u x) := by
      have hh : Integrable (scale Φ t) := (dilate Φ ht.ne').integrable
      exact hh.mul_bdd hu.aestronglyMeasurable (Eventually.of_forall hC)
    rw [(scale_window_fubini K u hu hC ha hab).2, ← integral_sub (hi a ha) (hi b (ha.trans hab))]
    congr 1
    ext x
    rw [integral_mul_const, (hwindow x).2, sub_mul]
  change Complex.ofRealCLM (∫ t in Ioc a b, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) = _
  rw [← Complex.ofRealCLM.integral_comp_comm (hψ.rayIntegrable ξ).integrableOn]
  rw [← hPaired]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change Complex.ofRealCLM (‖𝓕 ψ (t • ξ)‖ ^ 2) = ∫ x, scale K t x * u x
  rw [hpair K (ha.trans ht.1), kernelSquare_fourier hψ.real hψ.even]
  rfl

private theorem fourier_window (ψ Φ : Kernel d) (hd : 0 < d)
    (hψ : IsNormalizedKernel ψ)
    (hΦ : (Φ : Space d → ℂ) = lowKernel (kernelConvolution ψ ψ))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (ξ : Space d) :
    (((∫ t in Ioc a b, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) : ℝ) : ℂ) =
      𝓕 Φ (a • ξ) - 𝓕 Φ (b • ξ) :=
  fourier_window_of_kernel_identity ψ Φ hψ ha hab
    (finite_window_primitive _ Φ hd hΦ ha hab) ξ

private theorem tendsto_integral_Ioc_zero_left {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : ℝ → F} {μ : Measure ℝ} (hf : IntegrableOn f (Ioc 0 1) μ) :
    Tendsto (fun a => ∫ t in Ioc a 1, f t ∂μ) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in Ioc 0 1, f t ∂μ)) := by
  let ν := μ.restrict (Ioc 0 1)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν)
    (l := 𝓝[>] (0 : ℝ)) (F := fun a : ℝ => (Ioi a).indicator f) (f := f) (norm ∘ f)
    (Eventually.of_forall fun a => hf.aestronglyMeasurable.indicator measurableSet_Ioi)
    (Eventually.of_forall fun a => Eventually.of_forall fun x => norm_indicator_le_norm_self _ _)
    hf.norm (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.1)] with a ha
      exact (indicator_of_mem (show x ∈ Ioi a from ha) f).symm)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hset : Ioi a ∩ Ioc (0 : ℝ) 1 = Ioc a 1 := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ha.out.trans h.1, h.2⟩⟩
  rw [hset]

private theorem tendsto_schwartz_ray_zero (K : Kernel d) {ξ : Space d} (hξ : ξ ≠ 0) :
    Tendsto (fun t : ℝ => K (t • ξ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let C := SchwartzMap.seminorm ℝ 1 0 K / ‖ξ‖
  have hC : Tendsto (fun t : ℝ => C * t⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hC
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hb := SchwartzMap.norm_pow_mul_le_seminorm ℝ K 1 (t • ξ)
  rw [pow_one, norm_smul, Real.norm_of_nonneg ht.le] at hb
  rw [← div_eq_mul_inv, le_div_iff₀ ht, show C = _ / ‖ξ‖ from rfl,
    le_div_iff₀ (norm_pos_iff.mpr hξ)]
  convert hb using 1 <;> ring

private theorem fourier_high (ψ Φ : Kernel d) (hd : 0 < d)
    (hψ : IsNormalizedKernel ψ)
    (hΦ : (Φ : Space d → ℂ) = lowKernel (kernelConvolution ψ ψ)) (ξ : Space d)
    (hξ : ξ ≠ 0) :
    𝓕 Φ ξ = ((∫ t in Ioi 1, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) : ℝ) := by
  let f : ℝ → ℝ := fun t => ‖𝓕 ψ (t • ξ)‖ ^ 2
  have hI : Tendsto (fun b : ℝ => ∫ t in Ioc 1 b, f t ∂scaleMeasure)
      atTop (𝓝 (∫ t in Ioi 1, f t ∂scaleMeasure)) := by
    rw [← iUnion_Ioc_right (1 : ℝ)]
    apply tendsto_setIntegral_of_monotone (fun _ => measurableSet_Ioc)
      (fun _ _ h => Ioc_subset_Ioc_right h)
    exact (hψ.rayIntegrable ξ).integrableOn
  have hI' := Complex.continuous_ofReal.continuousAt.tendsto.comp hI
  have hF : Tendsto (fun t : ℝ => 𝓕 Φ ξ - 𝓕 Φ (t • ξ)) atTop (𝓝 (𝓕 Φ ξ)) := by
    simpa only [sub_zero] using (tendsto_schwartz_ray_zero (𝓕 Φ) hξ).const_sub (𝓕 Φ ξ)
  refine tendsto_nhds_unique hF (hI'.congr' ?_)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with b hb
  simpa only [one_smul, f, Function.comp_apply] using fourier_window ψ Φ hd hψ hΦ one_pos hb ξ

private theorem fourier_low_at_zero_sub (ψ Φ : Kernel d) (hd : 0 < d)
    (hψ : IsNormalizedKernel ψ)
    (hΦ : (Φ : Space d → ℂ) = lowKernel (kernelConvolution ψ ψ)) (ξ : Space d) :
    (𝓕 Φ 0) - 𝓕 Φ ξ = ((∫ t in Ioc 0 1, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) : ℝ) := by
  have hf := tendsto_integral_Ioc_zero_left (hψ.rayIntegrable ξ).integrableOn
  have hI := Complex.continuous_ofReal.continuousAt.tendsto.comp hf
  have hF : Tendsto (fun a : ℝ => 𝓕 Φ (a • ξ) - 𝓕 Φ ξ) (𝓝[>] (0 : ℝ))
      (𝓝 (𝓕 Φ 0 - 𝓕 Φ ξ)) := by
    have h0 : Tendsto (fun a : ℝ => 𝓕 Φ (a • ξ)) (𝓝[>] (0 : ℝ)) (𝓝 (𝓕 Φ 0)) := by
      have hc : Continuous (fun a : ℝ => 𝓕 Φ (a • ξ)) :=
        (𝓕 Φ).continuous.comp (continuous_id.smul continuous_const)
      have hc' : ContinuousWithinAt (fun a : ℝ => 𝓕 Φ (a • ξ)) (Ioi 0) 0 :=
        hc.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt, zero_smul] using hc'
    exact h0.sub_const _
  refine tendsto_nhds_unique hF (hI.congr' ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with a ha hb
  simpa only [one_smul, Function.comp_apply] using fourier_window ψ Φ hd hψ hΦ ha.out hb ξ

private theorem fourier_low_zero (ψ Φ : Kernel d) (hd : 0 < d)
    (hψ : IsNormalizedKernel ψ)
    (hΦ : (Φ : Space d → ℂ) = lowKernel (kernelConvolution ψ ψ)) : 𝓕 Φ 0 = 1 := by
  letI := space_nontrivial hd
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : Space d)
  have hlow := fourier_low_at_zero_sub ψ Φ hd hψ hΦ ξ
  have hhigh := fourier_high ψ Φ hd hψ hΦ ξ hξ
  have hsplit :
      (∫ t in Ioc 0 1, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) +
        (∫ t in Ioi 1, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) = 1 := by
    let f : ℝ → ℝ := fun t => ‖𝓕 ψ (t • ξ)‖ ^ 2
    have hi : Integrable f scaleMeasure := hψ.rayIntegrable ξ
    have h := integral_inter_add_sdiff (t := Ioc (0 : ℝ) 1) measurableSet_Ioc
      (hi.integrableOn (s := Ioi 0))
    have h1 : (Ioi (0 : ℝ)) ∩ Ioc 0 1 = Ioc 0 1 :=
      inter_eq_right.mpr (fun _ ht => ht.1)
    have h2 : (Ioi (0 : ℝ)) \ Ioc 0 1 = Ioi 1 := by
      ext t
      simp only [mem_diff, mem_Ioi, mem_Ioc]
      constructor
      · rintro ⟨h₁, h₂⟩
        exact lt_of_not_ge (fun h => h₂ ⟨h₁, h⟩)
      · intro h
        exact ⟨zero_lt_one.trans h, fun hh => h.not_ge hh.2⟩
    simp only [h1, h2] at h
    rw [h]
    rw [weighted_integral_on f measurableSet_Ioi (Subset.rfl), ← weighted_integral f]
    exact hψ.rayMass_one ξ hξ
  have hc := congrArg ((↑) : ℝ → ℂ) hsplit
  push_cast at hc
  linear_combination hlow + hhigh + hc


private theorem scale_pairing_tendsto (Φ u : Kernel d) (hΦ : ∫ x, Φ x = 1) :
    Tendsto (fun t => ∫ x, scale Φ t x * u x) (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) := by
  let C := SchwartzMap.seminorm ℝ 0 0 u
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure (Space d))) (l := 𝓝[>] (0 : ℝ))
    (F := fun t x => Φ x * u (t • x)) (f := fun x => Φ x * u 0)
    (fun x => ‖Φ x‖ * C)
    (Eventually.of_forall fun t => by
      exact (Φ.continuous.mul (u.continuous.comp ((continuous_const (y := t)).smul continuous_id))).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ u _) (norm_nonneg _))
    (Φ.integrable.norm.mul_const C) (Eventually.of_forall fun x => by
      have hct : Continuous (fun t : ℝ => Φ x * u (t • x)) :=
        continuous_const.mul (u.continuous.comp (continuous_id.smul continuous_const))
      have hh : ContinuousWithinAt (fun t : ℝ => Φ x * u (t • x)) (Ioi 0) 0 :=
        hct.continuousAt.continuousWithinAt
      simpa only [ContinuousWithinAt, zero_smul] using hh)
  rw [integral_mul_const, hΦ, one_mul] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (integral_scale_pair Φ ht.out u).symm

private theorem scale_pairing_integrable_near_zero (K u : Kernel d) (hK : ∫ x, K x = 0) :
    IntegrableOn (fun t => ∫ x, scale K t x * u x) (Ioc 0 1) scaleMeasure := by
  apply (weighted_integrable_on_iff measurableSet_Ioc (fun _ ht => ht.1)).mpr
  let C := SchwartzMap.seminorm ℝ 0 1 u
  let J := fun x : Space d => ‖K x‖ * ‖x‖
  have hJ : Integrable J := by simpa [J, mul_comm] using K.integrable_pow_mul volume 1
  have hM : AEStronglyMeasurable (fun t : ℝ => ∫ x, scale K t x * u x) volume := by
    have hm : Measurable (fun p : ℝ × Space d => scale K p.1 p.2 * u p.2) := by
      have hcontK := K.continuous
      have hcontu := u.continuous
      unfold scale
      fun_prop
    exact hm.aestronglyMeasurable.integral_prod_right' (μ := volume) (ν := volume)
  refine (integrableOn_const (measure_Ioc_lt_top.ne)
    (C := C * ∫ x, J x)).mono' ((measurable_id.inv.aestronglyMeasurable.smul hM).restrict) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
  have hpos : 0 < t := ht.1
  have hi : Integrable (fun x : Space d => K x * u (t • x)) :=
    K.integrable.mul_bdd
      (u.continuous.comp ((continuous_const (y := t)).smul continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun x => SchwartzMap.norm_le_seminorm ℝ u _)
  rw [integral_scale_pair K hpos, ← sub_zero (∫ x, K x * u (t • x)),
    ← zero_mul (u 0), ← hK, ← integral_mul_const, ← integral_sub hi (K.integrable.mul_const _)]
  simp_rw [← mul_sub]
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  have hb : ‖∫ x, K x * (u (t • x) - u 0)‖ ≤ (t * C) * ∫ x, J x := by
    rw [← integral_const_mul]
    apply norm_integral_le_of_norm_le (hJ.const_mul (t * C))
    filter_upwards with x
    rw [norm_mul]
    calc
      _ ≤ ‖K x‖ * (C * ‖t • x - 0‖) :=
        mul_le_mul_of_nonneg_left (schwartz_norm_sub_le u (t • x) 0) (norm_nonneg _)
      _ = _ := by simp only [J, sub_zero, norm_smul, Real.norm_of_nonneg hpos.le]; ring
  calc
    _ ≤ t⁻¹ * ((t * C) * ∫ x, J x) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hpos.le)
    _ = _ := by rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private theorem delta_of_primitive (K Φ u : Kernel d) (hd : 0 < d)
    (hK : ∫ x, K x = 0) (hΦ : (Φ : Space d → ℂ) = lowKernel K)
    (hm : ∫ x, Φ x = 1) :
    IntegrableOn (fun t => ∫ x, scale K t x * u x) (Ioc 0 1) scaleMeasure ∧
    (∫ x, Φ x * u x) =
      u 0 - ∫ t in Ioc 0 1, (∫ x, scale K t x * u x) ∂scaleMeasure := by
  have hi := scale_pairing_integrable_near_zero K u hK
  refine ⟨hi, ?_⟩
  have hL := tendsto_integral_Ioc_zero_left hi
  have hR := (scale_pairing_tendsto Φ u hm).sub_const (∫ x, Φ x * u x)
  have he : (∫ t in Ioc 0 1, (∫ x, scale K t x * u x) ∂scaleMeasure) =
      u 0 - ∫ x, Φ x * u x := by
    apply tendsto_nhds_unique hL
    apply hR.congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
      with a ha hb
    rw [scale_window_pairing K Φ hd hΦ u u.continuous.measurable
      (SchwartzMap.norm_le_seminorm ℝ u) ha.out hb]
    simp [scale]
  linear_combination he

theorem exists_reproducing_pair_of_normalized : ReproducingPairStatement := by
  intro d hd ψ hψ
  let K := kernelConvolution ψ ψ
  have hK := kernelSquare_mean_zero hψ
  have hr := kernelSquare_radial hψ.radial
  have hs := lowKernel_support K hd hr (kernelSquare_support hψ.support) hK
  have hc : HasCompactSupport (lowKernel K) :=
    (isCompact_closedBall (0 : Space d) 2).of_isClosed_subset isClosed_closure hs
  let Φ := hc.toSchwartzMap (lowKernel_smooth K)
  have hΦ : (Φ : Space d → ℂ) = lowKernel K := rfl
  have h0 := fourier_low_zero ψ Φ hd hψ hΦ
  have hmass : ∫ x, Φ x = 1 := (fourier_zero_eq_integral Φ).symm.trans h0
  refine ⟨Φ, ⟨hψ, ?_, ?_, hc, hmass, ?_, fourier_high ψ Φ hd hψ hΦ, ?_, ?_⟩⟩
  · intro x
    change Complex.imCLM (lowKernel K x) = 0
    have hI : IntervalIntegrable (fun s : ℝ => s ^ (d - 1) • K (s • x)) volume 0 1 :=
      (((continuous_id.pow _).smul
        (K.continuous.comp (continuous_id.smul continuous_const))).intervalIntegrable 0 1)
    rw [lowKernel, ← Complex.imCLM.intervalIntegral_comp_comm hI]
    have he (s : ℝ) : Complex.imCLM (s ^ (d - 1) • K (s • x)) = 0 := by
      change (s ^ (d - 1) • K (s • x)).im = 0
      simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_im,
        kernelSquare_real hψ.real (s • x), K, mul_zero, zero_mul, add_zero]
    simp only [he, intervalIntegral.integral_zero]
  · intro x
    change lowKernel K (-x) = lowKernel K x
    have he (y : Space d) : K (-y) = K y := radial_even hr y
    simp only [lowKernel, smul_neg, he]
  · intro ξ
    have hh := fourier_low_at_zero_sub ψ Φ hd hψ hΦ ξ
    rw [h0] at hh
    linear_combination -hh
  · intro a b ha hab x
    refine ⟨?_, ?_⟩
    · refine (finite_window_primitive K Φ hd hΦ ha hab x).1.congr_fun ?_ measurableSet_Ioc
      intro t ht
      exact (convolution_scale ψ ψ (ha.trans ht.1) x).symm
    · rw [← (finite_window_primitive K Φ hd hΦ ha hab x).2]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ ht => convolution_scale ψ ψ (ha.trans ht.1) x
  · intro u
    obtain ⟨hi, he⟩ := delta_of_primitive K Φ u hd hK hΦ hmass
    have eqOn : EqOn (fun t => ∫ x, scale K t x * u x)
        (fun t => ∫ x, convolution (scale ψ t) (scale ψ t) x * u x) (Ioc 0 1) := by
      intro t ht
      change (∫ x, scale K t x * u x) = _
      simp only [convolution_scale ψ ψ ht.1, K]
    exact ⟨hi.congr_fun eqOn measurableSet_Ioc,
      he.trans (congrArg (u 0 - ·) (setIntegral_congr_fun measurableSet_Ioc eqOn))⟩

theorem exists_laplacian_pair : LaplacianPairStatement := by
  intro d hd k hk b hb
  obtain ⟨c, hc, hnorm, hψ, hm⟩ := normalize_laplacian_power d hd k hk b hb
  obtain ⟨Φ, hΦ⟩ := exists_reproducing_pair_of_normalized d hd _ hψ
  exact ⟨c, Φ, hc, fun ξ hξ => (hnorm ξ hξ).2, hΦ, hm⟩

theorem exists_reproducing_pair : ReproducingExistenceStatement := by
  intro d hd
  obtain ⟨b, hb⟩ := exists_radial_bump d hd
  obtain ⟨c, Φ, _, _, h, _⟩ := exists_laplacian_pair d hd 1 one_pos b hb
  exact ⟨c • laplacianPower 1 b, Φ, h⟩


private def kernelConvolutionOp (K : Kernel d) : L2 d →L[ℂ] L2 d :=
  fourierInvCLM ℂ (L2 d) ∘L
    mulCLM.holderL volume ∞ 2 2 ((𝓕 K).toLp ∞ volume) ∘L fourierCLM ℂ (L2 d)

private theorem fourier_kernelConvolutionOp (K : Kernel d) (f : L2 d) :
    ((𝓕 (kernelConvolutionOp K f) : L2 d) : Space d → ℂ) =ᵐ[volume]
      fun ξ => 𝓕 K ξ * (𝓕 f : L2 d) ξ := by
  simp only [kernelConvolutionOp, ContinuousLinearMap.comp_apply, fourierInvCLM_apply,
    fourierCLM_apply, fourier_fourierInv_eq, ContinuousLinearMap.holderL_apply_apply]
  filter_upwards [mulCLM.coeFn_holder (r := 2) ((𝓕 K).toLp ∞ volume) (𝓕 f),
    (𝓕 K).coeFn_toLp ∞ volume] with ξ h₁ h₂
  rw [h₁, h₂]
  rfl

private theorem kernelConvolutionOp_schwartz (K g : Kernel d) :
    kernelConvolutionOp K (g.toLp 2 volume) = (kernelConvolution K g).toLp 2 volume := by
  apply (Lp.fourierTransformₗᵢ (Space d) ℂ).injective
  change (𝓕 (kernelConvolutionOp K (g.toLp 2 volume)) : L2 d) =
    𝓕 ((kernelConvolution K g).toLp 2 volume)
  rw [SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  have h := fourier_kernelConvolutionOp K (g.toLp 2 volume)
  rw [SchwartzMap.toLp_fourier_eq] at h
  filter_upwards [h, (𝓕 g).coeFn_toLp 2 volume,
    (𝓕 (kernelConvolution K g)).coeFn_toLp 2 volume] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, kernelConvolution, SchwartzMap.fourier_convolution,
    SchwartzMap.pairing_apply_apply]
  rfl

private def reflectTranslate (K : Kernel d) (x : Space d) : Kernel d :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := Space d)).toContinuousLinearEquiv
    (K.compSubConstCLM ℂ (-x))

@[simp] private theorem reflectTranslate_apply (K : Kernel d) (x y : Space d) :
    reflectTranslate K x y = K (x - y) := by
  change K (-y - -x) = _
  rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

private theorem convolution_reflected (K : Kernel d) (f : Space d → ℂ) (x : Space d) :
    convolution K f x = ∫ y, K (x - y) * f y := by
  rw [convolution_apply]
  simpa only [sub_sub_cancel] using
    integral_sub_left_eq_self (fun y => K (x - y) * f y) volume x

private theorem convolution_pointwise_continuous (K : Kernel d) (x : Space d) :
    Continuous (fun f : L2 d => convolution K f x) := by
  let g := reflectTranslate K x
  have h (f : L2 d) : convolution K f x = mulCLM.lpPairing volume 2 2 (g.toLp 2 volume) f := by
    rw [convolution_reflected, mulCLM.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [g.coeFn_toLp 2 volume] with y hy
    change _ = (g.toLp 2 volume) y * f y
    rw [hy, reflectTranslate_apply]
  simp_rw [h]
  exact (mulCLM.lpPairing volume 2 2 (g.toLp 2 volume)).continuous

private theorem convolution_congr_right (K : Kernel d) {f g : Space d → ℂ}
    (h : f =ᵐ[volume] g) (x : Space d) :
    convolution K f x = convolution K g x := by
  rw [convolution_reflected, convolution_reflected]
  exact integral_congr_ae (h.mono fun y hy => congrArg (K (x - y) * ·) hy)

private theorem convolutionOp_ae (K : Kernel d) (f : L2 d) :
    ((kernelConvolutionOp K f : L2 d) : Space d → ℂ) =ᵐ[volume] convolution K f := by
  have hrange := SchwartzMap.denseRange_toLpCLM (E := Space d) (F := ℂ)
    (p := 2) (μ := volume) ENNReal.ofNat_ne_top
  obtain ⟨g, hg, hgf⟩ := mem_closure_iff_seq_limit.mp (hrange f)
  choose u hu using hg
  have hG : Tendsto (fun n => kernelConvolutionOp K (g n)) atTop
      (𝓝 (kernelConvolutionOp K f)) :=
    (kernelConvolutionOp K).continuous.continuousAt.tendsto.comp hgf
  obtain ⟨a, ha, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  have hreg (n : ℕ) :
      ((kernelConvolutionOp K (g n) : L2 d) : Space d → ℂ) =ᵐ[volume] convolution K (g n) := by
    have hh : (u n).toLp 2 volume = g n := hu n
    rw [← hh, kernelConvolutionOp_schwartz]
    filter_upwards [(kernelConvolution K (u n)).coeFn_toLp 2 volume] with x hx
    rw [hx, kernelConvolution_apply,
      convolution_congr_right K ((u n).coeFn_toLp 2 volume) x]
  filter_upwards [hlim, ae_all_iff.mpr hreg] with x hx hgx
  have hh : Tendsto (fun n => convolution K (g (a n)) x) atTop (𝓝 (convolution K f x)) :=
    (convolution_pointwise_continuous K x).continuousAt.tendsto.comp (hgf.comp ha.tendsto_atTop)
  have hx' : Tendsto (fun n => convolution K (g (a n)) x) atTop
      (𝓝 (kernelConvolutionOp K f x)) :=
    hx.congr fun n => hgx (a n)
  exact tendsto_nhds_unique hx' hh

theorem convolution_memL2 : L2ConvolutionStatement := by
  intro d H t ht f
  have h := convolutionOp_ae (dilate H ht.ne') f
  change ((kernelConvolutionOp (dilate H ht.ne') f : L2 d) : Space d → ℂ)
    =ᵐ[volume] convolution (scale H t) f at h
  have hm := (Lp.memLp _).ae_eq h
  exact ⟨hm, by rw [convolutionL2, dif_pos hm]; exact hm.coeFn_toLp⟩

private theorem convolutionL2_eq_op (K : Kernel d) {t : ℝ} (ht : 0 < t) (f : L2 d) :
    convolutionL2 K t f = kernelConvolutionOp (dilate K ht.ne') f := by
  apply Lp.ext
  exact (convolution_memL2 d K t ht f).2.trans (convolutionOp_ae (dilate K ht.ne') f).symm

theorem fourier_convolutionL2 (K : Kernel d) {t : ℝ} (ht : 0 < t) (f : L2 d) :
    ((𝓕 (convolutionL2 K t f) : L2 d) : Space d → ℂ) =ᵐ[volume]
      fun ξ => 𝓕 K (t • ξ) * (𝓕 f : L2 d) ξ := by
  rw [convolutionL2_eq_op K ht f]
  exact (fourier_kernelConvolutionOp _ f).mono
    (fun ξ h => h.trans (congrArg (· * (𝓕 f : L2 d) ξ) (fourier_dilate K ht ξ)))


private theorem L2_norm_sq (f : L2 d) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h : Integrable (fun x : Space d => ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), MeasureTheory.L2.inner_def]
  change Complex.reCLM (∫ x : Space d, ⟪f x, f x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) f f)]
  exact integral_congr_ae (Eventually.of_forall fun x => (norm_sq_eq_re_inner (𝕜 := ℂ) (f x)).symm)

private theorem convolutionL2_fourier_square (ψ : Kernel d)
    (hψ : IsNormalizedKernel ψ) {t : ℝ} (ht : 0 < t) (f : L2 d) :
    ((𝓕 (convolutionL2 ψ t (convolutionL2 ψ t f)) : L2 d) : Space d → ℂ) =ᵐ[volume]
      fun ξ => (‖𝓕 ψ (t • ξ)‖ ^ 2 : ℝ) * (𝓕 f : L2 d) ξ := by
  filter_upwards [fourier_convolutionL2 ψ ht (convolutionL2 ψ t f),
    fourier_convolutionL2 ψ ht f] with ξ h₁ h₂
  have hsq := kernelSquare_fourier hψ.real hψ.even (t • ξ)
  rw [kernelConvolution, SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply] at hsq
  change 𝓕 ψ (t • ξ) * 𝓕 ψ (t • ξ) = _ at hsq
  rw [h₁, h₂, ← mul_assoc, hsq]

theorem square_identity_L2 : L2SquareStatement := by
  intro d hd ψ hψ f
  letI := space_nontrivial hd
  let g := (𝓕 f : L2 d)
  let F : ℝ × Space d → ℝ := fun p => ‖𝓕 ψ (p.1 • p.2)‖ ^ 2 * ‖g p.2‖ ^ 2
  have hn : ∀ p, 0 ≤ F p := fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg : Integrable (fun ξ : Space d => ‖g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hF : AEStronglyMeasurable F (scaleMeasure.prod volume) := by
    have hφ : Continuous (fun p : ℝ × Space d => ‖𝓕 ψ (p.1 • p.2)‖ ^ 2) :=
      ((𝓕 ψ).continuous.comp (continuous_fst.smul continuous_snd)).norm.pow _
    exact hφ.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_snd (μ := scaleMeasure))
  have he : ∀ᵐ ξ : Space d ∂volume, (∫ t, F (t, ξ) ∂scaleMeasure) = ‖g ξ‖ ^ 2 := by
    filter_upwards [Measure.ae_ne volume (0 : Space d)] with ξ hξ
    change (∫ t, ‖𝓕 ψ (t • ξ)‖ ^ 2 * ‖g ξ‖ ^ 2 ∂scaleMeasure) = _
    rw [integral_mul_const]
    change rayMass ψ ξ * ‖g ξ‖ ^ 2 = _
    rw [hψ.rayMass_one ξ hξ, one_mul]
  have hfin : Integrable F (scaleMeasure.prod volume) := by
    apply (integrable_prod_iff' hF).mpr
    constructor
    · apply Eventually.of_forall
      intro ξ
      change Integrable (fun t => ‖𝓕 ψ (t • ξ)‖ ^ 2 * ‖g ξ‖ ^ 2) scaleMeasure
      exact (hψ.rayIntegrable ξ).mul_const (‖g ξ‖ ^ 2)
    · exact hg.congr (he.mono fun ξ hξ => by
        simp only [Real.norm_of_nonneg (hn _)]; exact hξ.symm)
  have hpos : ∀ᵐ t ∂scaleMeasure, 0 < t := by
    unfold scaleMeasure
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hnorm : (fun t => ‖convolutionL2 ψ t f‖ ^ 2) =ᵐ[scaleMeasure]
      fun t => ∫ ξ, F (t, ξ) := by
    filter_upwards [hpos] with t ht
    rw [← Lp.norm_fourier_eq (convolutionL2 ψ t f), L2_norm_sq]
    apply integral_congr_ae
    filter_upwards [fourier_convolutionL2 ψ ht f] with ξ hξ
    change ‖(𝓕 (convolutionL2 ψ t f) : L2 d) ξ‖ ^ 2 = F (t, ξ)
    rw [hξ, norm_mul, mul_pow]
  refine ⟨hfin.integral_prod_left.congr hnorm.symm, ?_⟩
  calc
    _ = ∫ t, (∫ ξ, F (t, ξ)) ∂scaleMeasure := integral_congr_ae hnorm
    _ = ∫ ξ, (∫ t, F (t, ξ) ∂scaleMeasure) := integral_integral_swap hfin
    _ = ∫ ξ, ‖g ξ‖ ^ 2 := integral_congr_ae he
    _ = _ := by rw [← L2_norm_sq, show ‖g‖ = ‖f‖ from Lp.norm_fourier_eq f]


private theorem joint_multiplier_continuity (g : L2 d) (A : ℝ → L2 d)
    (m : ℝ → Space d → ℂ) {C : ℝ} (hC : ∀ t ξ, ‖m t ξ‖ ≤ C)
    (hm : Continuous (Function.uncurry m))
    (hA : ∀ t : ℝ, 0 < t → (A t : Space d → ℂ) =ᵐ[volume] fun ξ => m t ξ * g ξ) :
    ContinuousOn A (Ioi 0) := by
  intro s hs
  have hL : Tendsto (fun t : ℝ => ∫ ξ, ‖(m t ξ - m s ξ) * g ξ‖ ^ 2)
      (𝓝[Ioi 0] s) (𝓝 0) := by
    have hg : Integrable (fun ξ : Space d => ‖g ξ‖ ^ 2) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
    have hd := tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure (Space d))) (l := 𝓝[Ioi 0] s)
      (F := fun t ξ => ‖(m t ξ - m s ξ) * g ξ‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun ξ => (C + C) ^ 2 * ‖g ξ‖ ^ 2)
      (Eventually.of_forall fun t => by
        have h (r : ℝ) : Continuous (m r) :=
          hm.comp (continuous_const.prodMk continuous_id)
        exact (((h t).sub (h s)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).norm.pow _)
      (Eventually.of_forall fun t => Eventually.of_forall fun ξ => by
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          ((norm_sub_le _ _).trans (add_le_add (hC t ξ) (hC s ξ))) _) (sq_nonneg _))
      (hg.const_mul _) (Eventually.of_forall fun ξ => by
        have hc : Continuous (fun t => ‖(m t ξ - m s ξ) * g ξ‖ ^ 2) :=
          ((((hm.comp (continuous_id.prodMk continuous_const)).sub continuous_const).mul
            continuous_const).norm.pow _)
        have hh := (hc.continuousAt (x := s)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
        simpa only [sub_self, zero_mul, norm_zero, zero_pow (by decide : 2 ≠ 0)] using hh)
    simpa only [integral_zero] using hd
  have hsq : Tendsto (fun t => ‖A t - A s‖ ^ 2) (𝓝[Ioi 0] s) (𝓝 0) := by
    apply hL.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [L2_norm_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (A t) (A s), hA t ht.out, hA s hs.out] with ξ h₀ h₁ h₂
    change ‖(m t ξ - m s ξ) * g ξ‖ ^ 2 = ‖(A t - A s) ξ‖ ^ 2
    rw [h₀]
    simp only [Pi.sub_apply, h₁, h₂, sub_mul]
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  rw [Real.sqrt_zero] at h
  refine h.congr fun t => ?_
  exact Real.sqrt_sq (norm_nonneg _)

private theorem square_multiplier_integral (ψ Φ : Kernel d) (h : IsReproducingPair ψ Φ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (ξ : Space d) :
    (((∫ t in Ioc a b, ‖𝓕 ψ (t • ξ)‖ ^ 2 ∂scaleMeasure) : ℝ) : ℂ) =
      𝓕 Φ (a • ξ) - 𝓕 Φ (b • ξ) := by
  apply fourier_window_of_kernel_identity ψ Φ h.normalized ha hab _ ξ
  intro x
  have he : EqOn (fun t => convolution (scale ψ t) (scale ψ t) x)
      (fun t => scale (kernelConvolution ψ ψ) t x) (Ioc a b) :=
    fun _ ht => convolution_scale ψ ψ (ha.trans ht.1) x
  obtain ⟨hi, hh⟩ := h.finite_window a b ha hab x
  exact ⟨hi.congr_fun he measurableSet_Ioc,
    (setIntegral_congr_fun measurableSet_Ioc he).symm.trans hh⟩

theorem reproduce_L2_window : L2WindowStatement := by
  intro d ψ Φ h a b ha hab f
  let U := fun t => convolutionL2 ψ t (convolutionL2 ψ t f)
  let g := (𝓕 f : L2 d)
  let m : ℝ → Space d → ℂ := fun t ξ => (‖𝓕 ψ (t • ξ)‖ ^ 2 : ℝ)
  let C := (SchwartzMap.seminorm ℝ 0 0 (𝓕 ψ)) ^ 2
  have hm : Continuous (Function.uncurry m) :=
    Complex.continuous_ofReal.comp
      (((𝓕 ψ).continuous.comp (continuous_fst.smul continuous_snd)).norm.pow _)
  have hC (t : ℝ) (ξ : Space d) : ‖m t ξ‖ ≤ C := by
    change ‖((‖𝓕 ψ (t • ξ)‖ ^ 2 : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (SchwartzMap.norm_le_seminorm ℝ (𝓕 ψ) _) _
  have hU (t : ℝ) (ht : 0 < t) :
      ((𝓕 (U t) : L2 d) : Space d → ℂ) =ᵐ[volume] fun ξ => m t ξ * g ξ :=
    convolutionL2_fourier_square ψ h.normalized ht f
  have hcont := joint_multiplier_continuity g (fun t => (𝓕 (U t) : L2 d)) m hC hm hU
  have hc : ContinuousOn U (Ioi 0) := by
    have he := (fourierInvCLM ℂ (L2 d)).continuous.comp_continuousOn hcont
    simpa only [Function.comp_def, fourierInvCLM_apply, fourierInv_fourier_eq] using he
  have hi : IntegrableOn U (Ioc a b) scaleMeasure := by
    apply (weighted_integrable_on_iff measurableSet_Ioc (fun _ ht => ha.trans ht.1)).mpr
    have hinv : ContinuousOn (fun t : ℝ => t⁻¹) (Icc a b) :=
      continuousOn_id.inv₀ (fun _ ht => (ha.trans_le ht.1).ne')
    exact (hinv.smul (hc.mono (fun _ ht => ha.trans_le ht.1))).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  refine ⟨hi, ?_⟩
  apply (Lp.fourierTransformₗᵢ (Space d) ℂ).injective
  apply ext_inner_left ℂ
  intro v
  let L : L2 d →L[ℂ] ℂ := innerSL ℂ v ∘L fourierCLM ℂ (L2 d)
  change L (∫ t in Ioc a b, U t ∂scaleMeasure) =
    L (convolutionL2 Φ a f - convolutionL2 Φ b f)
  rw [← L.integral_comp_comm hi, map_sub]
  let q : Space d → ℂ := fun ξ => (starRingEnd ℂ) (v ξ) * g ξ
  let F : ℝ × Space d → ℂ := fun p => m p.1 p.2 * q p.2
  have hq : Integrable q := by
    simpa only [q, RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using
      MeasureTheory.L2.integrable_inner (𝕜 := ℂ) v g
  have hF : Integrable F ((scaleMeasure.restrict (Ioc a b)).prod volume) := by
    have hm2 : AEStronglyMeasurable F ((scaleMeasure.restrict (Ioc a b)).prod volume) :=
      hm.aestronglyMeasurable.mul (hq.aestronglyMeasurable.comp_snd)
    apply (integrable_prod_iff hm2).mpr
    have hF' (t : ℝ) : Integrable (fun ξ => F (t, ξ)) volume :=
      hq.bdd_mul (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Eventually.of_forall (hC t))
    refine ⟨Eventually.of_forall hF', ?_⟩
    apply (integrableOn_const_scaleMeasure ha hab (C * ∫ ξ, ‖q ξ‖)).mono'
      hm2.norm.integral_prod_right' ?_
    filter_upwards with t
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul]
    apply integral_mono (hF' t).norm (hq.norm.const_mul C)
    intro ξ
    simp only [F, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC t ξ) (norm_nonneg _)
  have hleft : (∫ t in Ioc a b, L (U t) ∂scaleMeasure) =
      ∫ ξ, (∫ t in Ioc a b, m t ξ ∂scaleMeasure) * q ξ := by
    rw [show (∫ ξ, (∫ t in Ioc a b, m t ξ ∂scaleMeasure) * q ξ) =
      ∫ ξ, (∫ t in Ioc a b, F (t, ξ) ∂scaleMeasure) by
        congr 1; ext ξ; rw [← integral_mul_const],
      ← integral_integral_swap hF]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change ⟪v, (𝓕 (U t) : L2 d)⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hU t (ha.trans ht.1)] with ξ hξ
    change ⟪v ξ, (𝓕 (U t) : L2 d) ξ⟫_ℂ = F (t, ξ)
    rw [hξ]
    simp only [F, q, RCLike.inner_apply]
    ring
  rw [hleft]
  have hi1 (t : ℝ) (ht : 0 < t) : L (convolutionL2 Φ t f) =
      ∫ ξ, 𝓕 Φ (t • ξ) * q ξ := by
    change ⟪v, (𝓕 (convolutionL2 Φ t f) : L2 d)⟫_ℂ = _
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [fourier_convolutionL2 Φ ht f] with ξ hξ
    change ⟪v ξ, (𝓕 (convolutionL2 Φ t f) : L2 d) ξ⟫_ℂ = _
    rw [hξ]
    simp only [q, g, RCLike.inner_apply]
    ring
  have hprod (t : ℝ) : Integrable (fun ξ => 𝓕 Φ (t • ξ) * q ξ) := by
    apply hq.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 (𝓕 Φ))
    · have hm : Continuous (fun ξ : Space d => 𝓕 Φ (t • ξ)) :=
        (𝓕 Φ).continuous.comp ((continuous_const (y := t)).smul continuous_id)
      exact hm.aestronglyMeasurable
    · exact Eventually.of_forall fun ξ => SchwartzMap.norm_le_seminorm ℝ (𝓕 Φ) _
  rw [hi1 a ha, hi1 b (ha.trans hab), ← integral_sub (hprod a) (hprod b)]
  · congr 1
    ext ξ
    have hh : IntegrableOn (fun t : ℝ => ‖𝓕 ψ (t • ξ)‖ ^ 2) (Ioc a b) scaleMeasure :=
      (h.normalized.rayIntegrable ξ).integrableOn
    change (∫ t in Ioc a b, Complex.ofRealCLM (‖𝓕 ψ (t • ξ)‖ ^ 2) ∂scaleMeasure) * q ξ = _
    rw [Complex.ofRealCLM.integral_comp_comm hh, Complex.ofRealCLM_apply,
      square_multiplier_integral ψ Φ h ha hab ξ, sub_mul]



open scoped Pointwise

private def sliceFDeriv {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (g : E × ℝ → F) (p : E × ℝ) :
    E →L[ℝ] F :=
  (fderiv ℝ g p).comp (ContinuousLinearMap.inl ℝ E ℝ)

private theorem sliceFDeriv_smooth {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (sliceFDeriv g) := by
  exact (hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_comp contDiff_const

private theorem hasFDerivAt_slice {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F}
    (hg : Differentiable ℝ g) (x : E) (s : ℝ) :
    HasFDerivAt (fun y => g (y, s)) (sliceFDeriv g (x, s)) x := by
  let A := ContinuousLinearMap.inl ℝ E ℝ
  have hA : HasFDerivAt (fun y : E => (y, s)) A x := by
    simpa only [A, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add]
      using A.hasFDerivAt.add_const (x := x) (0, s)
  exact (hg.differentiableAt (x := (x, s))).hasFDerivAt.comp x hA

private theorem smooth_iterated_slice {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : E × ℝ => iteratedFDeriv ℝ n (fun y => g (y, p.2)) p.1) := by
  induction n generalizing F with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.comp hg
  | succ n ih =>
    have hD := sliceFDeriv_smooth hg
    have he (p : E × ℝ) : fderiv ℝ (fun y => g (y, p.2)) =
        fun y => sliceFDeriv g (y, p.2) :=
      funext fun y => (hasFDerivAt_slice (hg.differentiable (by simp)) y p.2).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, he]
    exact (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv.contDiff.comp
      (ih hD)

private theorem joint_slice_integrable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E × ℝ → F} (hg : Continuous g)
    (x : E) {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b) :
    Integrable (fun t => g (x, t)) μ := by
  have hc : Continuous (fun t => g (x, t)) :=
    hg.comp (continuous_const.prodMk continuous_id)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  exact (integrable_const C).mono' hc.aestronglyMeasurable (hμ.mono fun t ht => hC t ht)

private theorem fderiv_integral_compact {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E × ℝ → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b) :
    fderiv ℝ (fun x => ∫ t, g (x, t) ∂μ) = fun x => ∫ t, sliceFDeriv g (x, t) ∂μ := by
  funext x
  have hD := sliceFDeriv_smooth hg
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_Icc : IsCompact (Icc a b))).exists_bound_of_continuousOn hD.continuous.continuousOn
  apply HasFDerivAt.fderiv
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball x 1) (bound := fun _ => C) (Metric.ball_mem_nhds x one_pos)
  · exact Eventually.of_forall fun y =>
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact joint_slice_integrable hg.continuous x hμ
  · exact (hD.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact hμ.mono fun t ht y hy => hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht⟩
  · exact integrable_const C
  · exact Eventually.of_forall fun t y _ =>
      hasFDerivAt_slice (hg.differentiable (by simp)) y t

private theorem iteratedFDeriv_integral_compact {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {g : E × ℝ → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ}
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun y => ∫ t, g (y, t) ∂μ) x =
      ∫ t, iteratedFDeriv ℝ n (fun y => g (y, t)) x ∂μ := by
  induction n generalizing F with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let L := (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.integral_comp_comm (joint_slice_integrable hg.continuous x hμ)).symm
  | succ n ih =>
    have hD := sliceFDeriv_smooth hg
    have he (t : ℝ) : fderiv ℝ (fun y => g (y, t)) = fun y => sliceFDeriv g (y, t) :=
      funext fun y => (hasFDerivAt_slice (hg.differentiable (by simp)) y t).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, he]
    rw [fderiv_integral_compact hg hμ, ih hD]
    let L := (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact (L.integral_comp_comm
      (joint_slice_integrable (smooth_iterated_slice hD n).continuous x hμ)).symm


private theorem integral_comp_simple {X Y F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (μ : Measure X) [IsFiniteMeasure μ] (s : SimpleFunc X Y) (g : Y → F) :
    (∫ t, g (s t) ∂μ) = ∑ y ∈ s.range, μ.real (s ⁻¹' {y}) • g y := by
  classical
  have he (t : X) : g (s t) =
      ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun _ => g y) t := by
    rw [Finset.sum_eq_single (s t)]
    · simp
    · intro y hy hne
      exact indicator_of_notMem (by simpa using Ne.symm hne) _
    · exact fun h => (h (s.mem_range_self t)).elim
  simp only [he]
  rw [integral_finsetSum _ (fun y _ => (integrable_const (g y)).indicator (s.measurableSet_fiber y))]
  simp only [integral_indicator_const _ (s.measurableSet_fiber _)]

local instance (d n : ℕ) (R : ℝ) :
    SeminormedAddCommGroup (Metric.closedBall (0 : Space d) R →ᵇ (Space d [×n]→L[ℝ] ℂ)) :=
  (inferInstance : NormedAddCommGroup _).toSeminormedAddCommGroup

private def restrictedDeriv (n : ℕ) (R : ℝ) :
    Kernel d →ₗ[ℝ] (Metric.closedBall (0 : Space d) R →ᵇ (Space d [×n]→L[ℝ] ℂ)) where
  toFun H := BoundedContinuousFunction.mkOfCompact ⟨fun x => iteratedFDeriv ℝ n H x,
    (H.smooth'.continuous_iteratedFDeriv (by simp)).comp continuous_subtype_val⟩
  map_add' H K := by
    ext1 x
    change iteratedFDeriv ℝ n (fun y => H y + K y) x =
      iteratedFDeriv ℝ n H x + iteratedFDeriv ℝ n K x
    exact fun_iteratedFDeriv_add_apply
      (H.smooth'.of_le (by simp)).contDiffAt (K.smooth'.of_le (by simp)).contDiffAt
  map_smul' c H := by
    ext1 x
    exact iteratedFDeriv_const_smul_apply (H.smooth'.of_le (by simp)).contDiffAt

private theorem seminorm_le_restrictedDeriv (n k : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (H : Kernel d) (hH : tsupport H ⊆ Metric.closedBall (0 : Space d) R) :
    SchwartzMap.seminorm ℝ k n H ≤ R ^ k * ‖restrictedDeriv n R H‖ := by
  apply SchwartzMap.seminorm_le_bound _ _ _ _ (by positivity)
  intro x
  by_cases hx : x ∈ Metric.closedBall (0 : Space d) R
  · have hnx : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hnx _)
      ((restrictedDeriv n R H).norm_coe_le_norm ⟨x, hx⟩) (norm_nonneg _) (pow_nonneg hR _)
  · have hz : iteratedFDeriv ℝ n H x = 0 := by
      by_contra h
      apply hx
      exact hH (tsupport_iteratedFDeriv_subset n (subset_tsupport _ h))
    simp only [hz, norm_zero, mul_zero]
    positivity

private theorem tendsto_schwartz_of_restrictedDeriv {X : Type*}
    {l : Filter X} {F : X → Kernel d} {H : Kernel d} {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ᶠ i in l, tsupport (F i - H : Kernel d) ⊆ Metric.closedBall (0 : Space d) R)
    (h : ∀ n, Tendsto (fun i => restrictedDeriv n R (F i)) l
      (𝓝 (restrictedDeriv n R H))) :
    Tendsto F l (𝓝 H) := by
  rw [(schwartz_withSeminorms ℝ (Space d) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  have h₁ := ((h n).sub_const (restrictedDeriv n R H)).norm.const_mul (R ^ k)
  simp only [sub_self, norm_zero, mul_zero] at h₁
  filter_upwards [hs, h₁.eventually (Iio_mem_nhds hε)] with i hi hlt
  have hb := seminorm_le_restrictedDeriv n k hR _ hi
  rw [(restrictedDeriv n R).map_sub] at hb
  exact hb.trans_lt hlt

private theorem tsupport_subset_closedBall_of_vanishes {H : Kernel d} {R : ℝ}
    (h : ∀ x, x ∉ Metric.closedBall (0 : Space d) R → H x = 0) :
    tsupport H ⊆ Metric.closedBall (0 : Space d) R :=
  closure_minimal (fun x hx => by by_contra! hn; exact hx (h x hn)) Metric.isClosed_closedBall

private theorem vanishes_of_tsupport_subset {H : Kernel d} {R : ℝ}
    (h : tsupport H ⊆ Metric.closedBall (0 : Space d) R) {x : Space d}
    (hx : x ∉ Metric.closedBall (0 : Space d) R) : H x = 0 := by
  by_contra hh
  exact hx (h (subset_tsupport _ hh))

private theorem compact_kernel_family_integral (F : ℝ → Kernel d) (H : Kernel d)
    (g : Space d × ℝ → ℂ) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    {a b R : ℝ} (hab : a ≤ b) (hR : 0 ≤ R) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ t ∂μ, t ∈ Icc a b)
    (hF : ∀ t ∈ Icc a b, ∀ x, F t x = g (x, t))
    (hS : ∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall 0 R)
    (hH : ∀ x, H x = ∫ t, F t x ∂μ) (L : Kernel d →L[ℝ] ℂ) :
    Integrable (fun t => L (F t)) μ ∧ (∫ t, L (F t) ∂μ) = L H := by
  classical
  let s := Icc a b
  have hd (n : ℕ) (t : ℝ) (ht : t ∈ s) (x : Space d) :
      iteratedFDeriv ℝ n (F t : Space d → ℂ) x = iteratedFDeriv ℝ n (fun y => g (y, t)) x := by
    rw [funext (hF t ht)]
  have hHs : tsupport H ⊆ Metric.closedBall 0 R := by
    apply tsupport_subset_closedBall_of_vanishes
    intro x hx
    rw [hH]
    exact integral_eq_zero_of_ae (hμ.mono fun t ht => vanishes_of_tsupport_subset (hS t ht) hx)
  let Dc (n : ℕ) (t : ℝ) : C(Metric.closedBall (0 : Space d) R, Space d [×n]→L[ℝ] ℂ) :=
    ⟨fun x => iteratedFDeriv ℝ n (fun y => g (y, t)) x,
      (smooth_iterated_slice hg n).continuous.comp (continuous_subtype_val.prodMk continuous_const)⟩
  have hDcc (n : ℕ) : Continuous (Dc n) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (smooth_iterated_slice hg n).continuous.comp
      (continuous_subtype_val.comp continuous_snd |>.prodMk continuous_fst)
  let D (n : ℕ) (t : ℝ) := BoundedContinuousFunction.mkOfCompact (Dc n t)
  have hDc (n : ℕ) : Continuous (D n) :=
    (ContinuousMap.isometryEquivBoundedOfCompact _ _).continuous.comp (hDcc n)
  have hD (n : ℕ) (t : ℝ) (ht : t ∈ s) : restrictedDeriv n R (F t) = D n t := by
    ext1 x
    exact hd n t ht x
  have hcont : ContinuousOn F s := by
    intro t ht
    apply tendsto_schwartz_of_restrictedDeriv hR
    · filter_upwards [self_mem_nhdsWithin] with r hr
      apply tsupport_subset_closedBall_of_vanishes
      intro x hx
      simp only [sub_apply, vanishes_of_tsupport_subset (hS r hr) hx,
        vanishes_of_tsupport_subset (hS t ht) hx, sub_self]
    · intro n
      rw [hD n t ht]
      exact ((hDc n).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (by filter_upwards [self_mem_nhdsWithin] with r hr; exact (hD n r hr).symm)
  let S (j : ℕ) := SimpleFunc.approxOn id measurable_id s a (left_mem_Icc.mpr hab) j
  have hSm (j : ℕ) (t : ℝ) : S j t ∈ s := SimpleFunc.approxOn_mem _ _ _ _
  have hSt (t : ℝ) (ht : t ∈ s) : Tendsto (fun j => S j t) atTop (𝓝 t) :=
    SimpleFunc.tendsto_approxOn measurable_id _ (subset_closure ht)
  let A (j : ℕ) : Kernel d := ∑ t ∈ (S j).range, μ.real ((S j) ⁻¹' {t}) • F t
  have hAr (j : ℕ) : ∀ t ∈ (S j).range, t ∈ s := (S j).forall_mem_range.mpr (hSm j)
  have h_limit_jets (n : ℕ) :
      Tendsto (fun j => restrictedDeriv n R (A j)) atTop (𝓝 (restrictedDeriv n R H)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hDc n).continuousOn
    have hJI : Integrable (D n) μ :=
      (integrable_const C).mono' (hDc n).aestronglyMeasurable (hμ.mono hC)
    have hDI : restrictedDeriv n R H = ∫ t, D n t ∂μ := by
      ext1 x
      let ev := BoundedContinuousFunction.evalCLM ℝ x
        (β := Space d [×n]→L[ℝ] ℂ)
      change iteratedFDeriv ℝ n (H : Space d → ℂ) x = ev (∫ t, D n t ∂μ)
      have hev := ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (μ := μ) ev
        (φ := D n) hJI
      rw [← hev]
      have he : (H : Space d → ℂ) = fun x => ∫ t, g (x, t) ∂μ :=
        funext fun y => (hH y).trans (integral_congr_ae (hμ.mono fun t ht => hF t ht y))
      rw [he, iteratedFDeriv_integral_compact hg hμ]
      rfl
    have hsum (j : ℕ) : restrictedDeriv n R (A j) = ∫ t, D n (S j t) ∂μ := by
      rw [integral_comp_simple μ (S j) (D n)]
      dsimp only [A]
      rw [map_sum]
      exact Finset.sum_congr rfl fun t ht => by
        rw [map_smul, hD n t (hAr j t ht)]
    rw [hDI]
    have hl := tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (l := atTop) (F := fun j t => D n (S j t)) (f := D n) (fun _ => C)
      (Eventually.of_forall fun j => ((S j).map (D n)).aestronglyMeasurable)
      (Eventually.of_forall fun j => Eventually.of_forall fun t => hC _ (hSm j t))
      (integrable_const C) (hμ.mono fun t ht => (hDc n).continuousAt.tendsto.comp (hSt t ht))
    exact hl.congr (fun j => (hsum j).symm)
  have hA : Tendsto A atTop (𝓝 H) := by
    apply tendsto_schwartz_of_restrictedDeriv hR _ h_limit_jets
    apply Eventually.of_forall
    intro j
    apply tsupport_subset_closedBall_of_vanishes
    intro x hx
    simp only [A, sub_apply, sum_apply, smul_apply,
      vanishes_of_tsupport_subset hHs hx, sub_zero]
    exact Finset.sum_eq_zero fun t ht => by rw [vanishes_of_tsupport_subset (hS t (hAr j t ht)) hx, smul_zero]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (L.continuous.comp_continuousOn hcont)
  have hmeas : AEStronglyMeasurable (fun t => L (F t)) μ := by
    have h := (L.continuous.comp_continuousOn hcont).aestronglyMeasurable (μ := μ) measurableSet_Icc
    have h₁ : μ.restrict s = μ := Measure.restrict_eq_self_of_ae_mem hμ
    simpa only [h₁, Function.comp_def] using h
  refine ⟨(integrable_const C).mono' hmeas (hμ.mono hC), ?_⟩
  have hTL := tendsto_integral_filter_of_dominated_convergence
    (μ := μ) (l := atTop) (F := fun j t => L (F (S j t))) (f := fun t => L (F t)) (fun _ => C)
    (Eventually.of_forall fun j => ((S j).map (fun t => L (F t))).aestronglyMeasurable)
    (Eventually.of_forall fun j => Eventually.of_forall fun t => hC _ (hSm j t))
    (integrable_const C)
    (hμ.mono fun t ht => ((L.continuous.comp_continuousOn hcont) t ht).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hSt t ht, Eventually.of_forall (fun j => hSm j t)⟩))
  refine tendsto_nhds_unique hTL ((L.continuous.continuousAt.tendsto.comp hA).congr fun j => ?_)
  change L (A j) = ∫ t, (fun u => L (F u)) (S j t) ∂μ
  rw [integral_comp_simple μ (S j) (fun u => L (F u))]
  dsimp only [A]
  rw [map_sum]
  exact Finset.sum_congr rfl fun t ht => L.map_smul _ _


/-- A smooth positive extension of the scale parameter off a positive window. -/
private theorem exists_positive_scale_extension {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) r ∧ (∀ t, 0 < r t) ∧ (∀ t, a ≤ t → r t = t) := by
  let θ : ℝ → ℝ := fun t => Real.smoothTransition ((t - a / 2) / (a / 2))
  let r : ℝ → ℝ := fun t => (1 - θ t) * (a / 2) + θ t * t
  have hs : ContDiff ℝ (⊤ : ℕ∞) θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hhalf : 0 < a / 2 := half_pos ha
  refine ⟨r, (contDiff_const.sub hs).mul contDiff_const |>.add (hs.mul contDiff_id), ?_, ?_⟩
  · intro t
    by_cases ht : t ≤ a / 2
    · have hθ : θ t = 0 := Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hhalf.le)
      simpa [r, hθ] using hhalf
    · have hθ0 : 0 ≤ θ t := Real.smoothTransition.nonneg _
      have hθ1 : θ t ≤ 1 := Real.smoothTransition.le_one _
      have hθp : 0 ≤ θ t * (t - a / 2) := mul_nonneg hθ0 (sub_nonneg.mpr (le_of_not_ge ht))
      change 0 < (1 - θ t) * (a / 2) + θ t * t
      nlinarith
  · intro t ht
    have hθ : θ t = 1 := Real.smoothTransition.one_of_one_le
      ((one_le_div hhalf).mpr (by linarith))
    simp [r, hθ]

private def reflectionTranslation (x : Space d) : Kernel d →L[ℂ] Kernel d :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E := Space d)).toContinuousLinearEquiv ∘L
    SchwartzMap.compSubConstCLM ℂ (-x)

private theorem reflectionTranslation_apply (x : Space d) (H : Kernel d) (y : Space d) :
    reflectionTranslation x H y = H (x - y) :=
  reflectTranslate_apply H x y

/-- The dilation used in a scale integral, with a zero value at scale zero. -/
def dilateKernel (H : Kernel d) (t : ℝ) : Kernel d :=
  if ht : t ≠ 0 then dilate H ht else 0

theorem dilateKernel_apply (H : Kernel d) {t : ℝ} (ht : t ≠ 0) (x : Space d) :
    dilateKernel H t x = scale H t x := by
  simp only [dilateKernel, dite_eq_left ht, dilate_apply]

/-- The finite-window Schwartz integral, characterized by continuous linear evaluation. -/
theorem reproduce_schwartz_window {ψ Φ : Kernel d} (h : IsReproducingPair ψ Φ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (L : Kernel d →L[ℝ] ℂ) :
    IntegrableOn (fun t => L (dilateKernel (kernelConvolution ψ ψ) t)) (Ioc a b) scaleMeasure ∧
    (∫ t in Ioc a b, L (dilateKernel (kernelConvolution ψ ψ) t) ∂scaleMeasure) =
      L (dilate Φ ha.ne' - dilate Φ (ha.trans hab).ne') := by
  let K := kernelConvolution ψ ψ
  let S := dilateKernel K
  let A := dilate Φ ha.ne'
  let B := dilate Φ (ha.trans hab).ne'
  let μ := scaleMeasure.restrict (Ioc a b)
  letI : IsFiniteMeasure μ :=
    (integrable_const_iff_isFiniteMeasure (μ := μ) one_ne_zero).mp
      (integrableOn_const_scaleMeasure ha hab 1)
  have hμ : ∀ᵐ t ∂μ, t ∈ Icc a b :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  obtain ⟨r, hr, hrp, hre⟩ := exists_positive_scale_extension ha
  let g : Space d × ℝ → ℂ := fun p => scale K (r p.2) p.1
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := by
    have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun p : Space d × ℝ => r p.2) := hr.comp contDiff_snd
    have hρi := hρ.inv (fun p => (hrp p.2).ne')
    have hρd := (hρ.pow d).inv (fun p => pow_ne_zero _ (hrp p.2).ne')
    exact hρd.smul (K.smooth'.comp (hρi.smul contDiff_fst))
  have hS (t : ℝ) (ht : t ∈ Icc a b) (y : Space d) : S t y = scale K t y := by
    exact dilateKernel_apply K (ha.trans_le ht.1).ne' y
  have hSS (t : ℝ) (ht : t ∈ Icc a b) : tsupport (S t) ⊆ Metric.closedBall 0 (2 * b) := by
    apply tsupport_subset_closedBall_of_vanishes
    intro y hy
    rw [hS t ht y, scale]
    have ht0 := ha.trans_le ht.1
    have hn : 2 * b < ‖y‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hy
    have hnt : 2 < ‖t⁻¹ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le), ← div_eq_inv_mul,
        lt_div_iff₀ ht0]
      linarith [ht.2]
    have hzero := vanishes_of_tsupport_subset (kernelSquare_support h.normalized.support)
      (x := t⁻¹ • y) (by simpa [Metric.mem_closedBall, dist_zero_right] using hnt.not_ge)
    rw [hzero, smul_zero]
  have hAB (y : Space d) : (A - B : Kernel d) y = ∫ t, S t y ∂μ := by
    change scale Φ a y - scale Φ b y = _
    rw [← (h.finite_window a b ha hab y).2]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    exact (convolution_scale ψ ψ (ha.trans ht.1) y).trans
      (hS t (Ioc_subset_Icc_self ht) y).symm
  exact compact_kernel_family_integral S (A - B) g hg hab.le
    (mul_nonneg (by norm_num) (ha.trans hab).le) μ hμ
    (fun t ht y => by rw [hS t ht y]; simp only [g, hre t ht.1]) hSS hAB L

theorem reproduce_tempered_window : TemperedWindowStatement := by
  intro d ψ Φ h a b ha hab x T
  let K := kernelConvolution ψ ψ
  let A := dilate Φ ha.ne'
  let B := dilate Φ (ha.trans hab).ne'
  let L := ((show Kernel d →L[ℂ] ℂ from T) ∘L reflectionTranslation x).restrictScalars ℝ
  obtain ⟨hi, he⟩ := reproduce_schwartz_window h ha hab L
  refine ⟨fun t => reflectionTranslation x (dilateKernel K t), reflectionTranslation x A,
    reflectionTranslation x B, ?_, ?_, ?_, hi, ?_⟩
  · intro t ht y
    rw [reflectionTranslation_apply, dilateKernel_apply K (ha.trans ht.1).ne',
      convolution_scale ψ ψ (ha.trans ht.1)]
  · intro y
    exact reflectionTranslation_apply x A y
  · intro y
    exact reflectionTranslation_apply x B y
  · exact he.trans (L.map_sub A B)

end FourierAN06.Testing.Reproducing
