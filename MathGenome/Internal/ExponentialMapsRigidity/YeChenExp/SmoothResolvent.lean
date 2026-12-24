import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.SmoothResolvent
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Resolvent
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Batteries.Tactic.OpenPrivate

noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff ENNReal NNReal Topology FourierTransform ComplexInnerProductSpace SchwartzMap Real

open Specs.YeChenExp.Base (planeArea)
open Specs.YeChenExp.Beurling (L2 S translate)
open Specs.YeChenExp.Resolvent (Solves coefficientNorm)
open Specs.YeChenExp.WeakData (HasWeakPartialOn)
open Specs.YeChenExp.SmoothResolvent (WeakDerivativeChain)

namespace YeChenExp.SmoothResolvent

private theorem ae_zero_outside {b β : ℂ → ℂ} {u : L2} (hu : Solves b β u) :
    ∀ᵐ z ∂planeArea, z ∈ (tsupport b ∪ tsupport β)ᶜ → u z = 0 := by
  filter_upwards [hu] with z hz hout
  have hb : b z = 0 := image_eq_zero_of_notMem_tsupport fun h => hout (Or.inl h)
  have hβ : β z = 0 := image_eq_zero_of_notMem_tsupport fun h => hout (Or.inr h)
  rw [hz, hb, hβ, zero_mul, zero_add]

private theorem support_of_continuous_repr {b β v : ℂ → ℂ} {u : L2}
    (hu : Solves b β u) (hv : Continuous v) (hvu : v =ᵐ[planeArea] u) :
    tsupport v ⊆ tsupport b ∪ tsupport β := by
  let K := tsupport b ∪ tsupport β
  have hK : IsClosed K := (isClosed_tsupport _).union (isClosed_tsupport _)
  have hae : v =ᵐ[planeArea.restrict Kᶜ] fun _ => 0 := by
    change ∀ᵐ z ∂planeArea.restrict Kᶜ, v z = 0
    rw [ae_restrict_iff' hK.isOpen_compl.measurableSet]
    filter_upwards [hvu, ae_zero_outside hu] with z hz hzero hzK
    exact hz.trans (hzero hzK)
  have heq : EqOn v (fun _ => 0) Kᶜ :=
    Measure.eqOn_open_of_ae_eq hae hK.isOpen_compl hv.continuousOn continuousOn_const
  apply closure_minimal _ hK
  intro z hz
  by_contra hout
  exact hz (heq hout)

private theorem weakPartial_of_smooth_repr {v : ℂ → ℂ} {u : L2}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvu : v =ᵐ[planeArea] u)
    (d : ℂ) :
    ∃ w : L2, HasWeakPartialOn univ d (u : ℂ → ℂ) (w : ℂ → ℂ) ∧
      (fun z => fderiv ℝ v z d) =ᵐ[planeArea] (w : ℂ → ℂ) := by
  let dv := fun z => fderiv ℝ v z d
  have hdv : ContDiff ℝ ∞ dv :=
    (hv.fderiv_right (by simp)).clm_apply contDiff_const
  have hdvc : HasCompactSupport dv := hvc.fderiv_apply ℝ d
  have hL : MemLp dv 2 planeArea := hdv.continuous.memLp_of_hasCompactSupport hdvc
  let w := hL.toLp dv
  have hwae : (w : ℂ → ℂ) =ᵐ[planeArea] dv := hL.coeFn_toLp
  refine ⟨w, ⟨isOpen_univ, ?_, ?_, ?_⟩, hwae.symm⟩
  · rw [locallyIntegrableOn_univ]
    exact (Lp.memLp u).locallyIntegrable (by norm_num)
  · rw [locallyIntegrableOn_univ]
    exact (Lp.memLp w).locallyIntegrable (by norm_num)
  · intro φ hφ
    rcases hφ with ⟨hφ, hφc, _⟩
    have hdφ : ContDiff ℝ ∞ (fun z => fderiv ℝ φ z d) :=
      (hφ.fderiv_right (by simp)).clm_apply contDiff_const
    have hi₁ : Integrable (fun z => fderiv ℝ v z d * φ z) planeArea :=
      (hdv.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hdvc.mul_right)
    have hi₂ : Integrable (fun z => v z * fderiv ℝ φ z d) planeArea :=
      (hv.continuous.mul hdφ.continuous).integrable_of_hasCompactSupport (hvc.mul_right)
    have hi₃ : Integrable (fun z => v z * φ z) planeArea :=
      (hv.continuous.mul hφ.continuous).integrable_of_hasCompactSupport (hvc.mul_right)
    simp only [Measure.restrict_univ]
    have h₁ : ∫ z, w z * φ z ∂planeArea = ∫ z, dv z * φ z ∂planeArea :=
      integral_congr_ae (hwae.mul (EventuallyEq.rfl (f := φ)))
    have h₂ : ∫ z, u z * fderiv ℝ φ z d ∂planeArea =
        ∫ z, v z * fderiv ℝ φ z d ∂planeArea :=
      integral_congr_ae (hvu.symm.mul (EventuallyEq.rfl (f := fun z => fderiv ℝ φ z d)))
    rw [h₁, h₂]
    simpa only [mul_comm] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := planeArea)
      (f := φ) (g := v) (v := d)
      (by simpa only [mul_comm] using hi₂) (by simpa only [mul_comm] using hi₁)
      (by simpa only [mul_comm] using hi₃)
      (fun z _ => hφ.differentiable (by simp) z)
      (fun z _ => hv.differentiable (by simp) z)

private theorem weakChain_of_smooth_repr (directions : List ℂ) {v : ℂ → ℂ} {u : L2}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hvu : v =ᵐ[planeArea] u) :
    WeakDerivativeChain directions u := by
  induction directions generalizing v u with
  | nil => trivial
  | cons d ds ih =>
    obtain ⟨w, hw, hweq⟩ := weakPartial_of_smooth_repr hv hvc hvu d
    exact ⟨w, hw, ih ((hv.fderiv_right (by simp)).clm_apply contDiff_const)
      (hvc.fderiv_apply ℝ d) hweq⟩


private theorem toLp_tendsto_of_dominated {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ n, MemLp (f n) 2 planeArea) (hg : MemLp g 2 planeArea)
    {B : ℂ → ℝ} (hB : MemLp B 2 planeArea)
    (hbound : ∀ n, ∀ᵐ z ∂planeArea, ‖f n z - g z‖ ≤ ‖B z‖)
    (hlim : ∀ᵐ z ∂planeArea, Tendsto (fun n => f n z) atTop (𝓝 (g z))) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2
  have hpow : Tendsto
      (fun n => ∫⁻ z, ‖f n z - g z‖ₑ ^ (2 : ℝ) ∂planeArea) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence' (μ := planeArea)
      (F := fun n z => ‖f n z - g z‖ₑ ^ (2 : ℝ))
      (f := fun _ => 0) (fun z => ‖B z‖ₑ ^ (2 : ℝ)) ?_ ?_ ?_ ?_
    · simpa using this
    · intro n
      exact ((hf n).aestronglyMeasurable.sub hg.aestronglyMeasurable).enorm.pow_const _
    · intro n
      filter_upwards [hbound n] with z hz
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp hz)
    · exact (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num) hB.eLpNorm_lt_top).ne
    · filter_upwards [hlim] with z hz
      have hsub := hz.sub (tendsto_const_nhds (x := g z))
      have h := ENNReal.continuous_rpow_const (y := (2 : ℝ)) |>.continuousAt.tendsto.comp hsub.enorm
      simpa [Function.comp_def] using h
  have hroot := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hpow
  have he (n : ℕ) : eLpNorm (f n - g) 2 planeArea =
      (∫⁻ z, ‖f n z - g z‖ₑ ^ (2 : ℝ) ∂planeArea) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
      ((hf n).sub hg).aestronglyMeasurable]
    rfl
  simp_rw [he]
  simpa only [
    ENNReal.toReal_ofNat, eLpNorm'_eq_lintegral_enorm, Pi.sub_apply, Function.comp_def,
    ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using hroot

private theorem translate_ae (a : ℂ) (f : L2) :
    (translate a f : ℂ → ℂ) =ᵐ[planeArea] fun z => f (z + a) :=
  Lp.coeFn_compMeasurePreserving _ (measurePreserving_add_right _ a)

private theorem continuous_translate (f : L2) : Continuous fun a => translate a f := by
  let g : ℂ → C(ℂ, ℂ) := fun a => ⟨(· + a), continuous_id.add continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (measurePreserving_add_right planeArea) (by norm_num)

private def step (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

private theorem step_le_one (n : ℕ) : step n ≤ 1 := by
  unfold step
  exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem step_tendsto : Tendsto step atTop (𝓝 0) := by
  exact ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat 1)).congr (fun n => by simp [step])

private theorem step_tendsto_ne : Tendsto step atTop (𝓝[≠] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨step_tendsto, Eventually.of_forall fun n => (step_pos n).ne'⟩

private def dq (d : ℂ) (n : ℕ) (u : L2) : L2 :=
  (step n)⁻¹ • (translate (step n • d) u - u)

private def dqFun (d : ℂ) (n : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (step n)⁻¹ • (f (z + step n • d) - f z)

private theorem dq_ae (d : ℂ) (n : ℕ) (u : L2) :
    (dq d n u : ℂ → ℂ) =ᵐ[planeArea] dqFun d n u := by
  filter_upwards [Lp.coeFn_smul (step n)⁻¹ (translate (step n • d) u - u),
    Lp.coeFn_sub (translate (step n • d) u) u, translate_ae (step n • d) u]
    with z h₁ h₂ h₃
  change ((step n)⁻¹ • (translate (step n • d) u - u) : L2) z = _
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃]
  rfl

private theorem dqFun_tendsto {f : ℂ → ℂ} (hf : Differentiable ℝ f) (d z : ℂ) :
    Tendsto (fun n => dqFun d n f z) atTop (𝓝 (fderiv ℝ f z d)) := by
  have ha : HasDerivAt (fun t : ℝ => z + t • d) d 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const d |>.const_add z
  have hz : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • d) := by
    simpa using (hf z).hasFDerivAt
  have h := hz.comp_hasDerivAt 0 ha
  simpa [dqFun, Function.comp_def, slope_def_module, add_comm] using
    h.tendsto_slope.comp step_tendsto_ne

private theorem dqFun_bound {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (d : ℂ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ n z, ‖dqFun d n f z‖ ≤ M := by
  have hcompact : IsCompact (tsupport (fderiv ℝ f)) := hc.fderiv ℝ
  have hcont : Continuous (fun z => ‖fderiv ℝ f z‖) :=
    (hf.continuous_fderiv (by simp)).norm
  obtain ⟨C, hC⟩ := (hcompact.image hcont).bddAbove
  have hbound : ∀ z, ‖fderiv ℝ f z‖ ≤ (⟨max C 0, le_max_right _ _⟩ : ℝ≥0) := by
    intro z
    by_cases hz : z ∈ tsupport (fderiv ℝ f)
    · exact (hC ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_right _ _
  have hLip := lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp))
    (fun z => NNReal.coe_le_coe.mp (hbound z))
  refine ⟨max C 0 * ‖d‖, by positivity, fun n z => ?_⟩
  have hdiff := hLip.norm_sub_le (z + step n • d) z
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (step_pos n).le] at hdiff
  rw [dqFun, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (step_pos n).le)]
  calc
    _ ≤ (step n)⁻¹ * (max C 0 * (step n * ‖d‖)) :=
      mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (step_pos n).le)
    _ = _ := by field_simp [(step_pos n).ne']


private theorem dqFun_continuous {f : ℂ → ℂ} (hf : Continuous f) (d : ℂ) (n : ℕ) :
    Continuous (dqFun d n f) := by
  unfold dqFun
  exact (continuous_const (y := (step n)⁻¹)).smul
    ((hf.comp (continuous_id.add (continuous_const (y := step n • d)))).sub hf)

private theorem dqFun_smoothLp {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (d : ℂ) (hf2 : MemLp f 2 planeArea)
    (hd2 : MemLp (fun z => fderiv ℝ f z d) 2 planeArea) :
    Tendsto (fun n => dq d n (hf2.toLp f)) atTop
      (𝓝 (hd2.toLp (fun z => fderiv ℝ f z d))) := by
  obtain ⟨M, hM, hb⟩ := dqFun_bound hf hc d
  let df := fun z => fderiv ℝ f z d
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  let K := Metric.closedBall (0 : ℂ) (R + ‖d‖)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hz_out (n : ℕ) {z : ℂ} (hz : z ∉ K) : dqFun d n f z = 0 ∧ df z = 0 := by
    have hzn : R + ‖d‖ < ‖z‖ := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hz
    have hs : z ∉ tsupport f := fun h => by
      have : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR h
      linarith [norm_nonneg d]
    have hs' : z + step n • d ∉ tsupport f := fun h => by
      have hh : ‖z + step n • d‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR h
      have hsd : ‖step n • d‖ ≤ ‖d‖ := by
        rw [norm_smul, Real.norm_of_nonneg (step_pos n).le]
        nlinarith [step_le_one n, norm_nonneg d]
      have htri : ‖z‖ ≤ ‖z + step n • d‖ + ‖step n • d‖ := by
        simpa using norm_sub_le (z + step n • d) (step n • d)
      linarith
    constructor
    · rw [dqFun, image_eq_zero_of_notMem_tsupport hs',
        image_eq_zero_of_notMem_tsupport hs, sub_zero, smul_zero]
    · simp [df, fderiv_of_notMem_tsupport ℝ hs]
  have hD (z : ℂ) : ‖df z‖ ≤ M :=
    le_of_tendsto (dqFun_tendsto (hf.differentiable (by simp)) d z).norm
      (Eventually.of_forall fun n => hb n z)
  have hmem (n : ℕ) : MemLp (dqFun d n f) 2 planeArea := by
    apply (dqFun_continuous hf.continuous d n).memLp_of_hasCompactSupport
    exact hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal
      (fun z hz => by by_contra hout; exact hz (hz_out n hout).1) hK.isClosed)
  have hbound : MemLp (K.indicator (fun _ => 2 * M)) 2 planeArea :=
    memLp_indicator_const (p := 2) hK.isClosed.measurableSet.nullMeasurableSet _ (Or.inr hK.measure_lt_top.ne)
  have h := toLp_tendsto_of_dominated hmem hd2 hbound
    (fun n => Eventually.of_forall fun z => by
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, Real.norm_of_nonneg (by positivity)]
        linarith [norm_sub_le (dqFun d n f z) (df z), hb n z, hD z]
      · change ‖dqFun d n f z - df z‖ ≤ ‖K.indicator (fun _ => 2 * M) z‖
        simp only [indicator_of_notMem hz, (hz_out n hz).1, (hz_out n hz).2, sub_zero, norm_zero, le_refl])
    (Eventually.of_forall fun z => dqFun_tendsto (hf.differentiable (by simp)) d z)
  apply h.congr
  intro n
  apply Lp.ext
  have hmp := measurePreserving_add_right planeArea (step n • d)
  filter_upwards [(hmem n).coeFn_toLp, dq_ae d n (hf2.toLp f), hf2.coeFn_toLp,
    hmp.quasiMeasurePreserving.ae_eq_comp hf2.coeFn_toLp] with z h₁ h₂ h₃ h₄
  change hf2.toLp f (z + step n • d) = f (z + step n • d) at h₄
  rw [h₁, h₂, dqFun, dqFun, h₃, h₄]


open private mulLinear mul_memLp norm_mulLinear_le pert pert_ae norm_pert_le solves_iff eq_resolvent_iff
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Resolvent

private theorem mulLinear_ae {f : ℂ → ℂ} (hf : MemLp f ∞ planeArea) (u : L2) :
    (mulLinear hf u : ℂ → ℂ) =ᵐ[planeArea] fun z => f z * u z :=
  (mul_memLp hf u).coeFn_toLp

private theorem mulLinear_norm_bound {f : ℂ → ℂ} (hf : MemLp f ∞ planeArea) (u : L2)
    {M : ℝ} (hM : ∀ z, ‖f z‖ ≤ M) :
    ‖mulLinear hf u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [mulLinear_ae hf u] with z hz
  rw [hz, norm_mul]
  exact mul_le_mul_of_nonneg_right (hM z) (norm_nonneg _)

private theorem dqFun_mul_tendsto {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (d : ℂ) (u : L2)
    (hdf : MemLp (fun z => fderiv ℝ f z d) ∞ planeArea)
    (hq : ∀ n, MemLp (dqFun d n f) ∞ planeArea) :
    Tendsto (fun n => mulLinear (hq n) (translate (step n • d) u)) atTop
      (𝓝 (mulLinear hdf u)) := by
  obtain ⟨M, hM, hb⟩ := dqFun_bound hf hc d
  have hD (z : ℂ) : ‖fderiv ℝ f z d‖ ≤ M :=
    le_of_tendsto (dqFun_tendsto (hf.differentiable (by simp)) d z).norm
      (Eventually.of_forall fun n => hb n z)
  have hpoint := dqFun_tendsto (hf.differentiable (by simp)) d
  have hfixed :
      Tendsto (fun n => mulLinear (hq n) u) atTop (𝓝 (mulLinear hdf u)) := by
    apply toLp_tendsto_of_dominated (fun n => mul_memLp (hq n) u)
      (mul_memLp hdf u) ((Lp.memLp u).norm.const_mul (2 * M))
    · intro n
      filter_upwards with z
      rw [← sub_mul, norm_mul, Real.norm_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      linarith [norm_sub_le (dqFun d n f z) (fderiv ℝ f z d), hb n z, hD z]
    · exact Eventually.of_forall fun z => (hpoint z).mul tendsto_const_nhds
  have htranslate : Tendsto (fun n => translate (step n • d) u) atTop (𝓝 u) := by
    have ht := (continuous_translate u).continuousAt.tendsto.comp
      (step_tendsto.smul (tendsto_const_nhds (x := d)))
    have hzero : translate 0 u = u := by
      apply Lp.ext
      simpa using translate_ae 0 u
    simpa [hzero, Function.comp_def] using ht
  have herror : Tendsto
      (fun n => mulLinear (hq n) (translate (step n • d) u - u)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => mulLinear_norm_bound (hq n) _ (hb n))
    simpa using (tendsto_const_nhds (x := M)).mul
      ((htranslate.sub (tendsto_const_nhds (x := u))).norm)
  simpa [map_sub] using herror.add hfixed

private theorem dq_mul_eq {f : ℂ → ℂ} (hf : MemLp f ∞ planeArea) (d : ℂ) (n : ℕ)
    (hq : MemLp (dqFun d n f) ∞ planeArea) (u : L2) :
    dq d n (mulLinear hf u) =
      mulLinear hf (dq d n u) + mulLinear hq (translate (step n • d) u) := by
  apply Lp.ext
  have hmp := measurePreserving_add_right planeArea (step n • d)
  filter_upwards [dq_ae d n (mulLinear hf u), mulLinear_ae hf u,
    hmp.quasiMeasurePreserving.ae_eq_comp (mulLinear_ae hf u),
    Lp.coeFn_add (mulLinear hf (dq d n u)) (mulLinear hq (translate (step n • d) u)),
    mulLinear_ae hf (dq d n u), dq_ae d n u,
    mulLinear_ae hq (translate (step n • d) u), translate_ae (step n • d) u]
    with z h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  change mulLinear hf u (z + step n • d) = f (z + step n • d) * u (z + step n • d) at h₃
  rw [h₁, h₄, Pi.add_apply, h₅, h₆, h₇, h₈]
  simp only [dqFun, h₂, h₃]
  simp only [Complex.real_smul]
  ring

private theorem dq_add (d : ℂ) (n : ℕ) (u v : L2) :
    dq d n (u + v) = dq d n u + dq d n v := by
  change (step n)⁻¹ •
      ((Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_add_right planeArea (step n • d)))
        (u + v) - (u + v)) = _
  rw [map_add, add_sub_add_comm, smul_add]
  rfl

private theorem dq_S (d : ℂ) (n : ℕ) (u : L2) :
    dq d n (S u) = S (dq d n u) := by
  unfold dq
  rw [← YeChenExp.Beurling.commute_translate]
  change (step n)⁻¹ • (YeChenExp.Beurling.operator _ - YeChenExp.Beurling.operator _) =
    YeChenExp.Beurling.operator ((step n)⁻¹ • (_ - _))
  simp only [← algebraMap_smul ℂ (step n)⁻¹, map_smul, map_sub]

private theorem dqFun_memLp_top {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (d : ℂ) (n : ℕ) : MemLp (dqFun d n f) ∞ planeArea := by
  obtain ⟨M, _, hM⟩ := dqFun_bound hf hc d
  exact memLp_top_of_bound (dqFun_continuous hf.continuous d n).aestronglyMeasurable M
    (Eventually.of_forall (hM n))

/-- Iterated strong limits of directional difference quotients in planar L². -/
private def HasDerivatives : ℕ → L2 → Prop
  | 0, _ => True
  | n + 1, u => ∀ d : ℂ, ∃ v : L2,
      Tendsto (fun m => dq d m u) atTop (𝓝 v) ∧ HasDerivatives n v

private theorem hasDerivatives_lower (n : ℕ) {u : L2} (h : HasDerivatives (n + 1) u) :
    HasDerivatives n u := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    intro d
    obtain ⟨v, hv, hr⟩ := h d
    exact ⟨v, hv, ih hr⟩

private theorem hasDerivatives_add (n : ℕ) {u v : L2}
    (hu : HasDerivatives n u) (hv : HasDerivatives n v) : HasDerivatives n (u + v) := by
  induction n generalizing u v with
  | zero => trivial
  | succ n ih =>
    intro d
    obtain ⟨u', h₁, h₂⟩ := hu d
    obtain ⟨v', h₃, h₄⟩ := hv d
    exact ⟨u' + v', by simpa only [dq_add] using h₁.add h₃, ih h₂ h₄⟩

private theorem hasDerivatives_S (n : ℕ) {u : L2} (hu : HasDerivatives n u) :
    HasDerivatives n (S u) := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    intro d
    obtain ⟨u', h₁, h₂⟩ := hu d
    have h := (YeChenExp.Beurling.operator.continuous.tendsto u').comp h₁
    exact ⟨S u', by simpa only [Function.comp_def, YeChenExp.Beurling.operator_apply, dq_S]
      using h, ih h₂⟩

private theorem hasDerivatives_mul (n : ℕ) {u : L2} {f : ℂ → ℂ}
    (hu : HasDerivatives n u) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hfTop : MemLp f ∞ planeArea) : HasDerivatives n (mulLinear hfTop u) := by
  induction n generalizing u f with
  | zero => trivial
  | succ n ih =>
    intro d
    obtain ⟨u', h₁, h₂⟩ := hu d
    have hdf : ContDiff ℝ ∞ (fun z => fderiv ℝ f z d) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc := hc.fderiv_apply ℝ d
    have hdTop := hdf.continuous.memLp_top_of_hasCompactSupport hdc planeArea
    let hq := dqFun_memLp_top hf hc d
    let T := (mulLinear hfTop).mkContinuous (coefficientNorm f)
      (norm_mulLinear_le hfTop)
    refine ⟨mulLinear hfTop u' + mulLinear hdTop u, ?_, ?_⟩
    · have hfirst := (T.continuous.tendsto u').comp h₁
      have hsecond := dqFun_mul_tendsto hf hc d u hdTop hq
      exact (hfirst.add hsecond).congr (fun m => (dq_mul_eq hfTop d m (hq m) u).symm)
    · exact hasDerivatives_add n (ih h₂ hf hc hfTop)
        (ih (hasDerivatives_lower n hu) hdf hdc hdTop)

private theorem hasDerivatives_smooth (n : ℕ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hf2 : MemLp f 2 planeArea) :
    HasDerivatives n (hf2.toLp f) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    intro d
    have hdf : ContDiff ℝ ∞ (fun z => fderiv ℝ f z d) :=
      (hf.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc := hc.fderiv_apply ℝ d
    have hd2 := hdf.continuous.memLp_of_hasCompactSupport (μ := planeArea) (p := 2) hdc
    exact ⟨hd2.toLp _, dqFun_smoothLp hf hc d hf2 hd2, ih hdf hdc hd2⟩


private theorem pert_apply {β : ℂ → ℂ} (hβ : MemLp β ∞ planeArea) (u : L2) :
    pert hβ u = mulLinear hβ (S u) := rfl

private theorem hasDerivatives_of_resolvent (n : ℕ) {β : ℂ → ℂ}
    (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β) (hβTop : MemLp β ∞ planeArea)
    (hk : coefficientNorm β < 1) {B u : L2} (hB : HasDerivatives n B)
    (hu : u = B + pert hβTop u) : HasDerivatives n u := by
  induction n generalizing B u with
  | zero => trivial
  | succ n ih =>
    intro d
    obtain ⟨v, hv, hvn⟩ := hB d
    have hu_n : HasDerivatives n u := ih (hasDerivatives_lower n hB) hu
    have hdβ : ContDiff ℝ ∞ (fun z => fderiv ℝ β z d) :=
      (hβ.fderiv_right (by simp)).clm_apply contDiff_const
    have hdc := hc.fderiv_apply ℝ d
    have hdTop := hdβ.continuous.memLp_top_of_hasCompactSupport hdc planeArea
    let hq := dqFun_memLp_top hβ hc d
    let B' := v + mulLinear hdTop (S u)
    let A := pert hβTop
    have hA : ‖A‖ < 1 := (norm_pert_le hβTop).trans_lt hk
    let R := Ring.inverse (1 - A)
    let u' := R B'
    -- Keep the unshifted coefficient on the left of the difference equation.
    have heq (m : ℕ) : dq d m u = dq d m B + A (dq d m u) +
        mulLinear (hq m) (translate (step m • d) (S u)) := by
      calc
        dq d m u = dq d m (B + pert hβTop u) := congrArg (dq d m) hu
        _ = _ := by rw [dq_add, pert_apply, dq_mul_eq hβTop d m (hq m), dq_S,
          ← add_assoc, ← pert_apply]
    have hdq (m : ℕ) : dq d m u =
        R (dq d m B + mulLinear (hq m) (translate (step m • d) (S u))) := by
      apply (eq_resolvent_iff hA _ _).1
      change dq d m u - A (dq d m u) = _
      rw [sub_eq_iff_eq_add]
      exact (heq m).trans (add_right_comm _ _ _)
    refine ⟨u', ?_, ih (hasDerivatives_add n hvn
      (hasDerivatives_mul n (hasDerivatives_S n hu_n) hdβ hdc hdTop)) ?_⟩
    · have h := hv.add (dqFun_mul_tendsto hβ hc d (S u) hdTop hq)
      exact ((R.continuous.tendsto B').comp h).congr (fun m => (hdq m).symm)
    · have h := (eq_resolvent_iff hA B' u').2 rfl
      change u' - A u' = B' at h
      exact sub_eq_iff_eq_add.mp h

private theorem hasAllDerivatives {b β : ℂ → ℂ} {k : ℝ} {u : L2}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b)
    (hβ : ContDiff ℝ ∞ β) (hβc : HasCompactSupport β)
    (hk : coefficientNorm β ≤ k) (hk1 : k < 1) (hu : Solves b β u) :
    ∀ n, HasDerivatives n u := by
  have hb2 := hb.continuous.memLp_of_hasCompactSupport (μ := planeArea) hbc
    (p := (2 : ℝ≥0∞))
  have hβTop := hβ.continuous.memLp_top_of_hasCompactSupport hβc planeArea
  have hu' := (solves_iff hb2.coeFn_toLp (pert_ae hβTop) u).1 hu
  change u - pert hβTop u = hb2.toLp b at hu'
  intro n
  exact hasDerivatives_of_resolvent n hβ hβc hβTop (hk.trans_lt hk1)
    (hasDerivatives_smooth n hb hbc hb2) (sub_eq_iff_eq_add.mp hu')


open private translation phase phaseMul phase_norm phase_measurable fourier_translation unitMul_ae
  from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Beurling

private theorem fourier_translate_ae (a : ℂ) (f : L2) :
    (𝓕 (translate a f) : L2) =ᵐ[planeArea] fun ξ => phase a ξ * (𝓕 f) ξ := by
  change (𝓕 (translation a f) : L2) =ᵐ[planeArea] _
  rw [fourier_translation]
  exact unitMul_ae (phase a) (phase_measurable a) (phase_norm a) _

private def partialSymbol (d ξ : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ d ξ : ℝ)

private theorem fourier_dq_ae (d : ℂ) (n : ℕ) (u : L2) :
    (𝓕 (dq d n u) : L2) =ᵐ[planeArea]
      fun ξ => (step n)⁻¹ • ((phase (step n • d) ξ - 1) * (𝓕 u) ξ) := by
  let F := Lp.fourierTransformₗᵢ ℂ ℂ
  change (F (dq d n u) : ℂ → ℂ) =ᵐ[planeArea] _
  have he : F (dq d n u) = (step n)⁻¹ • (F (translate (step n • d) u) - F u) := by
    simp only [dq, ← algebraMap_smul ℂ (step n)⁻¹, map_smul, map_sub]
  rw [he]
  filter_upwards [Lp.coeFn_smul (step n)⁻¹ (F (translate (step n • d) u) - F u),
    Lp.coeFn_sub (F (translate (step n • d) u)) (F u), fourier_translate_ae (step n • d) u]
    with ξ h₁ h₂ h₃
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply]
  change F (translate (step n • d) u) ξ = _ at h₃
  rw [h₃, sub_mul, one_mul]
  rfl

private theorem phase_dq_tendsto (d ξ : ℂ) :
    Tendsto (fun n => (step n)⁻¹ • (phase (step n • d) ξ - 1))
      atTop (𝓝 (partialSymbol d ξ)) := by
  have hlin : HasDerivAt (fun t : ℝ => t • partialSymbol d ξ) (partialSymbol d ξ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (partialSymbol d ξ)
  have hExp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp 0)).restrictScalars ℝ)
      ((0 : ℝ) • partialSymbol d ξ) := by
    simpa using (Complex.hasDerivAt_exp 0).hasFDerivAt.restrictScalars ℝ
  have h := hExp.comp_hasDerivAt 0 hlin
  have hexp : HasDerivAt (fun t : ℝ => phase (t • d) ξ) (partialSymbol d ξ) 0 := by
    have he (t : ℝ) : phase (t • d) ξ = Complex.exp (t • partialSymbol d ξ) := by
      unfold phase partialSymbol
      rw [real_inner_smul_left, Real.fourierChar_apply, Complex.real_smul]
      push_cast
      ring_nf
    rw [show (fun t : ℝ => phase (t • d) ξ) =
      Complex.exp ∘ (fun t : ℝ => t • partialSymbol d ξ) from funext he]
    simpa using h
  have h := hexp.tendsto_slope.comp step_tendsto_ne
  simpa [slope_def_module, Function.comp_def, phase] using h

private theorem fourier_of_dq_tendsto {d : ℂ} {u v : L2}
    (h : Tendsto (fun n => dq d n u) atTop (𝓝 v)) :
    (𝓕 v : L2) =ᵐ[planeArea] fun ξ => partialSymbol d ξ * (𝓕 u) ξ := by
  have hf : Tendsto (fun n => 𝓕 (dq d n u)) atTop (𝓝 (𝓕 v)) :=
    (Lp.fourierTransformₗᵢ ℂ ℂ).continuous.continuousAt.tendsto.comp h
  -- The L² limit and the pointwise symbol limit agree along an a.e. convergent subsequence.
  obtain ⟨j, hj, hcon⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  filter_upwards [hcon, ae_all_iff.mpr (fourier_dq_ae d · u)] with ξ hξ hformula
  apply tendsto_nhds_unique hξ
  exact (((phase_dq_tendsto d ξ).mul_const ((𝓕 u) ξ)).comp hj.tendsto_atTop).congr
    (fun n => by rw [hformula]; simp [Complex.real_smul, mul_assoc])

private theorem fourier_memLp_pow_symbol (n : ℕ) {u : L2} (h : HasDerivatives n u) (d : ℂ) :
    MemLp (fun ξ => partialSymbol d ξ ^ n * (𝓕 u) ξ) 2 planeArea := by
  induction n generalizing u with
  | zero => simpa using Lp.memLp (𝓕 u : L2)
  | succ n ih =>
    obtain ⟨v, hv, hvn⟩ := h d
    apply MemLp.ae_eq _ (ih hvn)
    filter_upwards [fourier_of_dq_tendsto hv] with ξ hξ
    rw [hξ, pow_succ, mul_assoc]

private theorem fourier_memLp_pow_norm (u : L2) (hu : ∀ n, HasDerivatives n u) (n : ℕ) :
    MemLp (fun ξ => ‖ξ‖ ^ n * ‖(𝓕 u) ξ‖) 2 planeArea := by
  let C := (2 * (Real.pi : ℂ) * Complex.I)
  have hC : C ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hint (d : ℂ) : MemLp (fun ξ => |inner ℝ d ξ| ^ n * ‖(𝓕 u) ξ‖) 2 planeArea := by
    have h := ((fourier_memLp_pow_symbol n (hu n) d).const_mul (C ^ n)⁻¹).norm
    apply MemLp.ae_eq _ h
    filter_upwards with ξ
    change ‖(C ^ n)⁻¹ * (partialSymbol d ξ ^ n * (𝓕 u) ξ)‖ = _
    change ‖(C ^ n)⁻¹ * ((C * ((inner ℝ d ξ : ℝ) : ℂ)) ^ n * (𝓕 u) ξ)‖ = _
    rw [mul_pow C, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hC), one_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs]
  have hRe : MemLp (fun ξ => |ξ.re| ^ n * ‖(𝓕 u) ξ‖) 2 planeArea := by
    simpa only [real_inner_comm (1 : ℂ), Complex.inner, map_one, mul_one] using hint 1
  have hIm : MemLp (fun ξ => |ξ.im| ^ n * ‖(𝓕 u) ξ‖) 2 planeArea := by
    simpa [real_inner_comm Complex.I, Complex.inner, Complex.mul_re] using hint Complex.I
  apply ((hRe.add hIm).const_mul (2 ^ n)).mono'
    ((continuous_norm.pow n).aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 u : L2)).norm)
  filter_upwards with ξ
  change ‖‖ξ‖ ^ n * ‖(𝓕 u) ξ‖‖ ≤
    2 ^ n * (|ξ.re| ^ n * ‖(𝓕 u) ξ‖ + |ξ.im| ^ n * ‖(𝓕 u) ξ‖)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg ξ) _) (norm_nonneg _))]
  have hmax : ‖ξ‖ ≤ 2 * max |ξ.re| |ξ.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im ξ
    linarith [le_max_left |ξ.re| |ξ.im|, le_max_right |ξ.re| |ξ.im|]
  have hp : (max |ξ.re| |ξ.im|) ^ n ≤ |ξ.re| ^ n + |ξ.im| ^ n := by
    rcases le_total |ξ.re| |ξ.im| with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
  calc
    _ ≤ (2 * max |ξ.re| |ξ.im|) ^ n * ‖(𝓕 u) ξ‖ := by gcongr
    _ ≤ _ := by
      rw [mul_pow, mul_assoc, ← add_mul]
      gcongr

private theorem fourier_integrable_moments (u : L2) (hu : ∀ n, HasDerivatives n u)
    (n : ℕ) : Integrable (fun ξ => ‖ξ‖ ^ n * ‖(𝓕 u) ξ‖) planeArea := by
  let W := fun ξ : ℂ => (1 + ‖ξ‖ ^ 2)⁻¹
  have hWmeas : AEStronglyMeasurable W planeArea := by
    apply Continuous.aestronglyMeasurable
    unfold W
    exact (continuous_const.add (continuous_norm.pow 2)).inv₀
      (fun ξ : ℂ => ne_of_gt (show 0 < 1 + ‖ξ‖ ^ 2 by positivity))
  have hW : MemLp W 2 planeArea := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num) hWmeas]
    have hi : Integrable (fun ξ : ℂ => (1 + ‖ξ‖ ^ 2) ^ (-4 / 2 : ℝ)) planeArea :=
      integrable_rpow_neg_one_add_norm_sq (by rw [Complex.finrank_real_complex]; norm_num)
    have he : (∫⁻ ξ, ‖W ξ‖ₑ ^ (2 : ℝ≥0∞).toReal ∂planeArea) =
        ∫⁻ ξ : ℂ, ‖(1 + ‖ξ‖ ^ 2) ^ (-4 / 2 : ℝ)‖ₑ ∂planeArea := by
      congr 1
      funext ξ
      rw [show (-4 / 2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, ENNReal.toReal_ofNat, ENNReal.rpow_two, ← enorm_pow]
      change ‖(W ξ) ^ 2‖ₑ = ‖((1 + ‖ξ‖ ^ 2) ^ 2)⁻¹‖ₑ
      rw [inv_pow]
    rw [he]
    exact hasFiniteIntegral_iff_enorm.mp hi.2
  -- Cauchy–Schwarz loses two powers of frequency, which are available at every order.
  have hprod := hW.integrable_mul
    ((fourier_memLp_pow_norm u hu n).add (fourier_memLp_pow_norm u hu (n + 2)))
  apply hprod.congr
  filter_upwards with ξ
  change (1 + ‖ξ‖ ^ 2)⁻¹ *
    (‖ξ‖ ^ n * ‖(𝓕 u) ξ‖ + ‖ξ‖ ^ (n + 2) * ‖(𝓕 u) ξ‖) = _
  rw [pow_add]
  have hp : (1 + ‖ξ‖ ^ 2) ≠ 0 := by positivity
  field_simp

private theorem inverse_fourier_rep {g : L2} (hg : Integrable (g : ℂ → ℂ) planeArea)
    (hc : Continuous (𝓕⁻ (g : ℂ → ℂ))) :
    𝓕⁻ (g : ℂ → ℂ) =ᵐ[planeArea] ((𝓕⁻ g : L2) : ℂ → ℂ) := by
  let u : L2 := 𝓕⁻ g
  apply ae_eq_of_integral_contDiff_smul_eq hc.locallyIntegrable
    ((Lp.memLp u).locallyIntegrable (by norm_num))
  intro φ hφ hφc
  let ψ := (hφc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have hψ : (ψ : ℂ → ℂ) = fun z => (φ z : ℂ) := rfl
  have hd := congrArg (fun (w : 𝓢'(ℂ, ℂ)) => w ψ)
    (Lp.fourierInv_toTemperedDistribution_eq g)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hd
  have hPair :
      ∫ ξ, (𝓕⁻ (ψ : ℂ → ℂ)) ξ * g ξ ∂planeArea =
        ∫ z, ψ z * (𝓕⁻ (g : ℂ → ℂ)) z ∂planeArea := by
    have hfli : (-innerₗ ℂ).flip = -innerₗ ℂ := by
      ext x y
      exact congrArg Neg.neg (real_inner_comm x y)
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := -innerₗ ℂ) (μ := planeArea) (ν := planeArea) (e := Real.fourierChar)
      Real.continuous_fourierChar ((continuous_fst.inner continuous_snd).neg)
      (ψ.integrable (μ := planeArea)) hg
    rw [hfli] at h
    exact h
  rw [← SchwartzMap.fourierInv_coe] at hPair
  have he := hPair.symm.trans (by simpa only [smul_eq_mul] using hd)
  simpa only [hψ, Complex.real_smul] using he

theorem smooth : Specs.YeChenExp.SmoothResolvent.smooth_type := by
  intro b β k hb hbc hβ hβc hk hk1 u hu
  let g : L2 := 𝓕 u
  have hmom := fourier_integrable_moments u (hasAllDerivatives hb hbc hβ hβc hk hk1 hu)
  have hg : Integrable (g : ℂ → ℂ) planeArea := by
    apply (integrable_norm_iff (Lp.aestronglyMeasurable g)).1
    simpa [g] using hmom 0
  let v := 𝓕⁻ (g : ℂ → ℂ)
  have hv : ContDiff ℝ ∞ v := by
    have h : ContDiff ℝ ∞ (𝓕 (g : ℂ → ℂ)) :=
      Real.contDiff_fourier (fun n _ => hmom n)
    rw [show v = (𝓕 (g : ℂ → ℂ)) ∘ Neg.neg from
      funext fun z => Real.fourierInv_eq_fourier_neg _ z]
    exact h.comp contDiff_neg
  have hvu : v =ᵐ[planeArea] (u : ℂ → ℂ) := by
    simpa only [g, FourierTransform.fourierInv_fourier_eq] using inverse_fourier_rep hg hv.continuous
  have hsupp := support_of_continuous_repr hu hv.continuous hvu
  exact ⟨v, hv, (hbc.union hβc).of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp, hvu⟩

theorem all_orders : Specs.YeChenExp.SmoothResolvent.all_orders_type := by
  intro b β k hb hbc hβ hβc hk hk1 u hu directions
  obtain ⟨v, hv, hvc, _, hvu⟩ := smooth b β k hb hbc hβ hβc hk hk1 u hu
  exact weakChain_of_smooth_repr directions hv hvc hvu

end YeChenExp.SmoothResolvent
