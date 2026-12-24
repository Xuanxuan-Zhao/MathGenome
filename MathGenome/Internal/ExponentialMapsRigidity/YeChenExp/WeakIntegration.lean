import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakIntegration
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothIntegration
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.NormalizedCompactness
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass
import Batteries.Tactic.OpenPrivate

noncomputable section

open Filter MeasureTheory Set Metric Function D12Complex
open scoped ContDiff ENNReal NNReal Topology

namespace YeChenExp

open Specs.YeChenExp.WeakIntegration

abbrev SmoothBeltramiApproximation := Specs.YeChenExp.WeakIntegration.SmoothBeltramiApproximation

open private kernelLp from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Mollify
open private ae_inv ae_ne_zero chart_formula reciprocalPhase from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SphereArea

private theorem spherical_density_le_one (z : ℂ) : sphericalAreaDensity z ≤ 1 := by
  unfold sphericalAreaDensity Specs.YeChenExp.Base.sphericalAreaDensity
  apply ENNReal.ofReal_le_one.mpr
  have h : 1 / (1 + ‖z‖ ^ 2) ≤ (1 : ℝ) := div_le_one_of_le₀ (by linarith [sq_nonneg ‖z‖]) (by positivity)
  simpa using pow_le_pow_left₀ (by positivity) h 2

private theorem spherical_area_lt_top : sphericalArea univ < ⊤ := by
  let K : Set ℂ := closedBall 0 1
  have hK : IsCompact K := isCompact_closedBall _ _
  have hbound : (∫⁻ z in K, sphericalAreaDensity z ∂planeArea) ≤ planeArea K := by
    calc
      _ ≤ ∫⁻ _ in K, (1 : ℝ≥0∞) ∂planeArea :=
        lintegral_mono spherical_density_le_one
      _ = _ := by simp
  have hcover : (univ : Set Sphere) = sphereFinite '' K ∪ infinityParametrization '' K := by
    refine eq_univ_iff_forall.mpr ?_ |>.symm
    intro p
    induction p using OnePoint.rec with
    | infty => exact Or.inr ⟨0, by simp [K], infinityParametrization_zero⟩
    | coe z =>
      by_cases hz : ‖z‖ ≤ 1
      · exact Or.inl ⟨z, by simpa [K, mem_closedBall], rfl⟩
      · have hz' : z ≠ 0 := by intro h; simp [h] at hz
        refine Or.inr ⟨z⁻¹, ?_, ?_⟩
        · simpa [K, mem_closedBall, norm_inv] using inv_le_one_of_one_le₀ (le_of_not_ge hz)
        · rw [infinityParametrization_ne_zero _ (inv_ne_zero hz'), inv_inv]
          rfl
  rw [hcover]
  refine (measure_union_le _ _).trans_lt ?_
  rw [sphericalArea_finite, sphericalArea_reciprocal]
  exact (add_le_add hbound hbound).trans_lt (ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩)

private theorem norm_smoothed_le {g : ℂ → ℂ} {k : ℝ}
    (hg : ∀ᵐ z ∂planeArea, ‖g z‖ ≤ k) (r : Mollify.Radius) (x : ℂ) :
    ‖Mollify.smooth r g x‖ ≤ k := by
  have hInt : Integrable (fun z => Mollify.kernel r (x - z) * k) planeArea := by
    have h := ((Mollify.kernel_properties r).1.continuous.integrable_of_hasCompactSupport (μ := planeArea)
      (show HasCompactSupport (Mollify.kernel r) from by
        rw [HasCompactSupport, (Mollify.kernel_properties r).2.2.1]
        exact isCompact_closedBall _ _)).comp_sub_left x
    exact h.mul_const k
  have hkpos z := (Mollify.kernel_properties r).2.1 (x - z)
  apply (norm_integral_le_of_norm_le hInt ?_).trans
  · rw [integral_mul_const, integral_sub_left_eq_self,
      (Mollify.kernel_properties r).2.2.2, one_mul]
  · filter_upwards [hg] with z hz
    rw [norm_smul, Real.norm_of_nonneg (hkpos z)]
    exact mul_le_mul_of_nonneg_left hz (hkpos z)

private theorem select_smoothing {g : ℂ → ℂ} (hg : MemLp g 2 planeArea)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : Mollify.Radius, eLpNorm (Mollify.smooth r g - g) 2 planeArea < ENNReal.ofReal ε := by
  let ρ (n : ℕ) : Mollify.Radius := ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hρ : Tendsto ρ atTop Mollify.smallRadii :=
    tendsto_comap_iff.mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := (kernelLp (p := 2) (by norm_num) (by norm_num) hg).comp hρ
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  exact ⟨ρ n, hn⟩

set_option maxHeartbeats 800000 in
theorem smooth_beltrami_approximation : smooth_beltrami_approximation_type := by
  intro β k hβ hb
  have hk : 0 ≤ k := by obtain ⟨z, hz⟩ := hb.exists; exact (norm_nonneg _).trans hz
  have hloc := (beltrami_chart_locallyL2 .finite β k hβ hb)
  have hint : LocallyIntegrableOn β univ planeArea := by
    intro z _
    refine ⟨closedBall 0 (‖z‖ + 1), ?_, ?_⟩
    · rw [nhdsWithin_univ]
      refine mem_of_superset (ball_mem_nhds z zero_lt_one) fun w hw => ?_
      have hdist := dist_triangle w z 0
      rw [dist_zero_right z] at hdist
      exact mem_closedBall.mpr (by linarith [mem_ball.mp hw])
    · letI : IsFiniteMeasure (planeArea.restrict (closedBall 0 (‖z‖ + 1))) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using
          (isCompact_closedBall (0 : ℂ) (‖z‖ + 1)).measure_lt_top (μ := planeArea)⟩
      exact (hloc _ (isCompact_closedBall _ _) (subset_univ _)).integrable (by norm_num)
  let K (n : ℕ) : Set ℂ := closedBall 0 (n : ℝ)
  have hcut (n : ℕ) := Mollify.smooth_after_cutoff (𝕜 := ℂ) (U := univ) (K := K n)
    isOpen_univ hint (isCompact_closedBall _ _) (subset_univ _)
  choose χ hχ hχc _ hχ01 hχV hχsmooth _ using hcut
  let g (n : ℕ) (z : ℂ) := χ n z • β z
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) planeArea :=
    (hχ n).continuous.aestronglyMeasurable.smul hβ.aestronglyMeasurable
  have hgb (n : ℕ) : ∀ᵐ z ∂planeArea, ‖g n z‖ ≤ k := by
    filter_upwards [hb] with z hz
    change ‖χ n z • β z‖ ≤ k
    rw [norm_smul, Real.norm_of_nonneg (hχ01 n z).1]
    exact (mul_le_mul_of_nonneg_left hz (hχ01 n z).1).trans
      (mul_le_of_le_one_left hk (hχ01 n z).2)
  have hgp (n : ℕ) : MemLp (g n) 2 planeArea :=
    ((hχc n).smul_right (f' := β)).memLp_of_bound (hgm n) k (hgb n)
  choose r hr using fun n : ℕ =>
    select_smoothing (hgp n) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  let B (n : ℕ) := Mollify.smooth (r n) (g n)
  have hB n : ContDiff ℝ ∞ (B n) ∧ HasCompactSupport (B n) := hχsmooth n (r n)
  have ht : Tendsto (fun n => eLpNorm (B n - g n) 2 planeArea) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => bot_le) (fun n => (hr n).le)
  have hm : TendstoInMeasure planeArea (fun n => B n - g n) atTop (0 : ℂ → ℂ) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
      (by simpa only [sub_zero] using ht)
  obtain ⟨s, hs, hsae⟩ := hm.exists_seq_tendsto_ae
  let b n := B (s n)
  have hae : ∀ᵐ z ∂planeArea, Tendsto (fun n => b n z) atTop (𝓝 (β z)) := by
    filter_upwards [hsae] with z hz
    have hgz : ∀ᶠ n in atTop, g (s n) z = β z := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖z‖
      filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop N)] with n hn
      obtain ⟨V, _, hKV, hEq⟩ := hχV (s n)
      change χ (s n) z • β z = β z
      rw [hEq (hKV (by simpa [K, mem_closedBall] using hN.trans (Nat.cast_le.mpr hn)))]
      exact one_smul ℝ _
    simpa [b] using (hz.add (tendsto_const_nhds : Tendsto (fun _ : ℕ => β z) atTop (𝓝 (β z)))).congr'
      (hgz.mono fun n hn => by rw [Pi.sub_apply, hn, sub_add_cancel])
  refine ⟨b, (fun n => ⟨(hB _).1, (hB _).2, norm_smoothed_le (hgb _) _⟩), ?_, ?_⟩
  · intro c
    cases c with
    | finite => exact hae
    | reciprocal =>
      filter_upwards [ae_inv hae, ae_ne_zero] with z hz hz0
      simpa only [chart_formula _ hz0] using hz.mul_const (reciprocalPhase z)
  · let μ := planeArea.withDensity sphericalAreaDensity
    have he : Measurable sphereFinite := OnePoint.isOpenEmbedding_coe.measurableEmbedding.measurable
    change TendstoInMeasure (Measure.map sphereFinite μ) _ _ _
    letI : IsFiniteMeasure (Measure.map sphereFinite μ) := ⟨spherical_area_lt_top⟩
    apply tendstoInMeasure_of_tendsto_ae
    · intro n
      apply AEMeasurable.aestronglyMeasurable
      apply (OnePoint.isOpenEmbedding_coe.measurableEmbedding.aemeasurable_map_iff).mpr
      change AEMeasurable (B (s n)) μ
      exact (hB (s n)).1.continuous.aemeasurable
    · apply (OnePoint.isOpenEmbedding_coe.measurableEmbedding.ae_map_iff).mpr
      change ∀ᵐ z ∂μ, Tendsto (fun n => b n z) atTop (𝓝 (β z))
      exact (withDensity_absolutelyContinuous planeArea sphericalAreaDensity).ae_le hae


open Specs.YeChenExp.SmoothEnergy (IsSmoothSphereDiffeomorphism)
open Specs.YeChenExp.NormalizedCompactness
open Specs.YeChenExp.SmoothIntegration (SphereSmooth reciprocal PositiveDegree)
open Specs.YeChenExp.Beurling (dz dbar)
open Specs.YeChenExp.Winding (turn)
open private classical_partial_pairing from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
open private isOpen_chartMapDomain ae_classical_beltrami from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothEnergy

private theorem locallyL2_of_continuousOn {U : Set ℂ} {f : ℂ → ℂ}
    (h : ContinuousOn f U) : LocallyL2On U f := by
  intro K hK hKU
  letI : IsFiniteMeasure (planeArea.restrict K) := ⟨by
    simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top (μ := planeArea)⟩
  have hc := h.mono hKU
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
  exact (memLp_const C (μ := planeArea.restrict K) (p := 2)).mono'
    (hc.aemeasurable hK.measurableSet).aestronglyMeasurable
    ((ae_restrict_mem hK.measurableSet).mono fun z hz => hC z hz)

private theorem smooth_weak_gradient {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    HasWeakGradientOn U f (fun z => fderiv ℝ f z 1) (fun z => fderiv ℝ f z Complex.I) := by
  have hc (e : ℂ) : ContinuousOn (fun z => fderiv ℝ f z e) U :=
    ((hf.fderiv_of_isOpen hU (m := 0) (by simp)).continuousOn).clm_apply continuousOn_const
  have hp (e : ℂ) : HasWeakPartialOn U e f (fun z => fderiv ℝ f z e) := by
    refine ⟨hU, hf.continuousOn.locallyIntegrableOn hU.measurableSet, (hc e).locallyIntegrableOn hU.measurableSet, ?_⟩
    intro φ hφ
    have h1 z (hz : z ∉ tsupport φ) : φ z = 0 :=
      notMem_support.mp fun h => hz (subset_tsupport _ h)
    have h2 z (hz : z ∉ tsupport φ) : fderiv ℝ φ z e = 0 := by
      have : fderiv ℝ φ z = 0 := notMem_support.mp
        (fun h => hz ((support_fderiv_subset ℝ) h))
      simp [this]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hφ.2.2
      (fun z hz => mul_eq_zero_of_right _ (h1 z hz.2)),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hφ.2.2
      (fun z hz => mul_eq_zero_of_right _ (h2 z hz.2))]
    exact classical_partial_pairing e hU hf hφ
  exact ⟨locallyL2_of_continuousOn hf.continuousOn, locallyL2_of_continuousOn (hc 1),
    locallyL2_of_continuousOn (hc Complex.I), hp 1, hp Complex.I⟩

private theorem sphere_smooth_gradients {H : Sphere ≃ₜ Sphere}
    (hH : SmoothSphereMap H) (c d : SphereChart) :
    HasWeakGradientOn (chartMapDomain H c d) (chartMap H c d)
      (fun z => fderiv ℝ (chartMap H c d) z 1)
      (fun z => fderiv ℝ (chartMap H c d) z Complex.I) :=
  smooth_weak_gradient (isOpen_chartMapDomain H c d) (hH c d)

private def chartFactor : SphereChart → ℂ → ℂ
  | .finite => id
  | .reciprocal => Inv.inv

private theorem chartFactor_deriv (c : SphereChart) {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt (chartFactor c) (deriv (chartFactor c) z) z := by
  cases c with
  | finite => exact (hasDerivAt_id z).differentiableAt.hasDerivAt
  | reciprocal => exact (hasDerivAt_inv hz).differentiableAt.hasDerivAt

private theorem chartFactor_ne_zero (c : SphereChart) {z : ℂ} (hz : z ≠ 0) :
    chartFactor c z ≠ 0 := by
  cases c
  · exact hz
  · exact inv_ne_zero hz

private theorem chartMap_onePointCongr_ne_zero (h : ℂ ≃ₜ ℂ) (c d : SphereChart)
    {z : ℂ} (hz : z ≠ 0) :
    chartMap h.onePointCongr c d z = chartFactor d (h (chartFactor c z)) := by
  cases c <;> cases d
  · rfl
  · rfl
  · change finiteCoordinate (h.onePointCongr (infinityParametrization z)) = _
    rw [infinityParametrization_ne_zero _ hz]
    rfl
  · change infinityCoordinate (h.onePointCongr (infinityParametrization z)) = _
    rw [infinityParametrization_ne_zero _ hz]
    rfl

private theorem chartMap_finite_finite (h : ℂ ≃ₜ ℂ) :
    chartMap h.onePointCongr .finite .finite = h := rfl

private theorem chartMap_reciprocal_reciprocal (h : ℂ ≃ₜ ℂ) :
    chartMap h.onePointCongr .reciprocal .reciprocal = reciprocal h :=
  funext fun z => (reciprocal_eq_infinityChart h z).symm

private theorem onePointCongr_smooth (h : ℂ ≃ₜ ℂ) (h0 : h 0 = 0)
    (hSm : ContDiff ℝ ∞ h) (hr : ContDiffAt ℝ ∞ (reciprocal h) 0) :
    SmoothSphereMap h.onePointCongr := by
  change ∀ c d, ContDiffOn ℝ ∞ (chartMap h.onePointCongr c d)
    (chartMapDomain h.onePointCongr c d)
  intro c d z hz
  by_cases hz0 : z = 0
  · subst z
    cases c <;> cases d
    · rw [chartMap_finite_finite]
      exact hSm.contDiffAt.contDiffWithinAt
    · exfalso
      exact hz.2 (congrArg sphereFinite h0)
    · exfalso
      apply hz.2
      change h.onePointCongr (infinityParametrization 0) = sphereInfty
      rw [infinityParametrization_zero]
      rfl
    · rw [chartMap_reciprocal_reciprocal]
      exact hr.contDiffWithinAt
  · have hsc (c : SphereChart) {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (chartFactor c) w := by
      cases c
      · exact contDiff_id.contDiffAt
      · exact (contDiffAt_inv ℂ hw).restrict_scalars ℝ
    have hh : h (chartFactor c z) ≠ 0 := fun he =>
      chartFactor_ne_zero c hz0 (h.injective (he.trans h0.symm))
    have hs := (hsc d hh).comp z (hSm.contDiffAt.comp z (hsc c hz0))
    apply (hs.congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [isOpen_compl_singleton.mem_nhds hz0] with w hw
    exact chartMap_onePointCongr_ne_zero h c d (show w ≠ 0 from hw)

open private wirtinger_source wirtingerBar_source wirtinger_mul_left
  wirtingerBar_mul_left from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakCoordinates
open Specs.YeChenExp.WeakCoordinates (columns)

private theorem chartMap_wirtinger {h : ℂ ≃ₜ ℂ} (h0 : h 0 = 0)
    (hSm : ContDiff ℝ ∞ h) {b : ℂ → ℂ}
    (hEq : ∀ z, dbar h z = b z * dz h z)
    (c d : SphereChart) {z : ℂ} (hz : z ≠ 0) :
    dbar (chartMap h.onePointCongr c d) z =
      beltramiInChart c b z * dz (chartMap h.onePointCongr c d) z := by
  let u := chartFactor c z
  let A := fderiv ℝ h u
  let a := deriv (chartFactor c) z
  let t := deriv (chartFactor d) (h u)
  have hu : u ≠ 0 := chartFactor_ne_zero c hz
  have hh : h u ≠ 0 := fun he => hu (h.injective (he.trans h0.symm))
  have ha : HasDerivAt (chartFactor c) a z := chartFactor_deriv c hz
  have ht : HasDerivAt (chartFactor d) t (h u) := chartFactor_deriv d hh
  have hd : HasFDerivAt (h : ℂ → ℂ) A u := (hSm.differentiable (by simp) u).hasFDerivAt
  have heq : (chartFactor d ∘ h ∘ chartFactor c) =ᶠ[𝓝 z]
      chartMap h.onePointCongr c d := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
    exact (chartMap_onePointCongr_ne_zero h c d (show w ≠ 0 from hw)).symm
  have haR : HasFDerivAt _ _ z := ha.restrictScalars (𝕜 := ℝ)
  have htR : HasFDerivAt _ _ (h u) := ht.restrictScalars (𝕜 := ℝ)
  have hD := (htR.comp z (hd.comp z haR)).congr_of_eventuallyEq heq.symm
  have hcol (v : ℂ) : A v = columns (A 1) (A Complex.I) v := by
    rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by
      simpa [Complex.real_smul] using (Complex.re_add_im v).symm, map_add, map_smul, map_smul]
    simp [columns]
  have hf (v : ℂ) : fderiv ℝ (chartMap h.onePointCongr c d) z v =
      t * columns (A 1) (A Complex.I) (a * v) := by
    rw [hD.fderiv]
    change (A (v * a)) * t = _
    rw [show v * a = a * v by ring, hcol, mul_comm _ t]
  change wirtingerBar (fderiv ℝ _ z 1) (fderiv ℝ _ z Complex.I) =
    beltramiInChart c b z * wirtinger (fderiv ℝ _ z 1) (fderiv ℝ _ z Complex.I)
  rw [hf, hf, mul_one, wirtingerBar_mul_left, wirtingerBar_source,
    wirtinger_mul_left, wirtinger_source]
  have hb : wirtingerBar (A 1) (A Complex.I) = b u * wirtinger (A 1) (A Complex.I) := hEq u
  rw [hb]
  cases c with
  | finite =>
    have ha1 : a = 1 := (hasDerivAt_id z).deriv
    change _ = b u * _
    rw [ha1, map_one (starRingEnd ℂ)]
    ring
  | reciprocal =>
    have ha0 : a ≠ 0 := by
      change deriv (fun w : ℂ => w⁻¹) z ≠ 0
      rw [(hasDerivAt_inv hz).deriv]
      exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hz))
    rw [show beltramiInChart .reciprocal b z = _ from reciprocal_beltrami b z hz]
    have ha' : reciprocalDerivative z = a := by
      change -(z ^ 2)⁻¹ = deriv (fun w : ℂ => w⁻¹) z
      rw [(hasDerivAt_inv hz).deriv]
    rw [show Specs.YeChenExp.WeakData.reciprocalDerivative z = a from ha']
    change _ = b u * (_ / a) * _
    field_simp

private theorem onePointCongr_solves {h : ℂ ≃ₜ ℂ} (h0 : h 0 = 0)
    (hSm : SphereSmooth h) {b : ℂ → ℂ} (hEq : ∀ z, dbar h z = b z * dz h z) :
    SolvesSphereBeltrami h.onePointCongr b := by
  intro c d
  refine ⟨_, _, sphere_smooth_gradients (onePointCongr_smooth h h0 hSm.1 hSm.2.2.1) c d, ?_⟩
  filter_upwards [ae_restrict_of_ae (s := chartMapDomain h.onePointCongr c d) ae_ne_zero] with z hz
  exact chartMap_wirtinger h0 hSm.1 hEq c d hz

open scoped unitInterval
open Specs.YeChenExp.Winding (ComplexCurve)
open private winding_close winding_scale from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothIntegration
open private fderiv_chartMap_comp det_mul_of_comp_eq_id det_wirtinger
  pointwise_wirtinger_bound apply_eq_wirtinger from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.SmoothEnergy

private def chartCircle (x : ℂ) (r t : ℝ) := circleMap x r (2 * Real.pi * t)

private theorem chartCircle_mem (x : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) (t : ℝ) :
    chartCircle x r t ∈ closedBall x R := by
  rw [mem_closedBall, dist_eq_norm, chartCircle, circleMap_sub_center, norm_circleMap_zero,
    abs_of_nonneg hr]
  exact hR

private def displacementCurve {f : ℂ → ℂ} {U : Set ℂ} (hf : ContinuousOn f U)
    {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (hB : closedBall x r ⊆ U) : ComplexCurve :=
  ⟨fun t => f (chartCircle x r t) - f x,
    (hf.comp_continuous (f := fun t : I => chartCircle x r t)
      (by unfold chartCircle circleMap; fun_prop)
      (fun t => hB (chartCircle_mem x hr le_rfl t))).sub continuous_const⟩

private theorem displacement_closed {f : ℂ → ℂ} {U : Set ℂ} (hf : ContinuousOn f U)
    {x : ℂ} {r : ℝ} (hr : 0 ≤ r) (hB : closedBall x r ⊆ U) :
    displacementCurve hf hr hB 1 = displacementCurve hf hr hB 0 := by
  simp [displacementCurve, chartCircle, circleMap, Complex.exp_two_pi_mul_I]

private theorem winding_to_argument {g : ℝ → ℂ} (γ : ComplexCurve) (hγ : ∀ t, γ t = g t)
    (hc : γ 1 = γ 0) (hn : ∀ t, γ t ≠ 0) (hw : winding γ 0 = 1) :
    HasPositiveUnitWinding g := by
  obtain ⟨θ, hθ, hΔ⟩ := winding_argument γ 0 hc hn
  let Θ : ℝ → ℝ := fun t => if ht : t ∈ Icc (0 : ℝ) 1 then θ ⟨t, ht⟩ else 0
  have hΘ (t : I) : Θ t = θ t := dif_pos t.2
  refine ⟨fun t ht => hγ ⟨t, ht⟩ ▸ hn ⟨t, ht⟩,
    Θ, continuousOn_iff_continuous_domRestrict.mpr (θ.continuous.congr fun t => (hΘ t).symm), ?_, ?_⟩
  · have hd := (eq_div_iff (mul_ne_zero (by norm_num) Real.pi_ne_zero)).mp hΔ
    rw [hw, Int.cast_one, one_mul] at hd
    exact (congrArg₂ Sub.sub (hΘ 1) (hΘ 0)).trans hd.symm
  · intro t ht
    have he := hθ ⟨t, ht⟩
    rw [sub_zero, hγ] at he
    have hden : (‖g t‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hγ ⟨t, ht⟩ ▸ hn ⟨t, ht⟩))
    apply (div_eq_iff hden).mpr
    rw [hΘ ⟨t, ht⟩, mul_comm]
    exact he


private theorem argument_to_winding {g : ℝ → ℂ} (γ : ComplexCurve) (hγ : ∀ t, γ t = g t)
    (hc : γ 1 = γ 0) (hg : HasPositiveUnitWinding g) : winding γ 0 = 1 := by
  obtain ⟨hn, θ, hθ, hΔ, harg⟩ := hg
  have hpos (t : I) : 0 < ‖γ t‖ := norm_pos_iff.mpr (hγ t ▸ hn t t.2)
  let L : ComplexCurve := ⟨fun t => (Real.log ‖γ t‖ : ℂ) + (θ t : ℂ) * Complex.I,
    (Complex.continuous_ofReal.comp (γ.continuous.norm.log (fun t => (hpos t).ne'))).add
      ((Complex.continuous_ofReal.comp (continuousOn_iff_continuous_domRestrict.mp hθ)).mul
        continuous_const)⟩
  have hL (t : I) : Complex.exp (L t) = γ t - 0 := by
    have ha := harg t t.2
    rw [← hγ t, div_eq_iff (by exact_mod_cast (hpos t).ne')] at ha
    change Complex.exp ((Real.log ‖γ t‖ : ℂ) + (θ t : ℂ) * Complex.I) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (hpos t), sub_zero, mul_comm]
    exact ha.symm
  have hj := winding_log_jump γ 0 L hc hL
  have hi := congrArg Complex.im hj
  simp [L, hc, hΔ, turn, Complex.mul_im] at hi
  exact hi

private theorem smooth_orientation {H : Sphere ≃ₜ Sphere} {b : ℂ → ℂ} {k : ℝ}
    (hSm : IsSmoothSphereDiffeomorphism H) (hEq : SolvesSphereBeltrami H b)
    (hb : BeltramiBound b k) (hk : k < 1) : OrientationPreserving H := by
  intro c d x hx
  let U := chartMapDomain H c d
  let f := chartMap H c d
  let A := fderiv ℝ f x
  let p := wirtinger (A 1) (A Complex.I)
  let q := wirtingerBar (A 1) (A Complex.I)
  have hU : IsOpen U := isOpen_chartMapDomain H c d
  have hf : ContDiffOn ℝ ∞ f U := hSm.1 c d
  have hJ : A.det ≠ 0 := by
    have hi := det_mul_of_comp_eq_id (fderiv_chartMap_comp hSm hx)
    intro he
    rw [show A.det = 0 from he, mul_zero] at hi
    exact zero_ne_one hi
  have hpq : ‖q‖ ≤ k * ‖p‖ := pointwise_wirtinger_bound hSm hEq hb hx
  have hp : 0 < ‖p‖ := by
    by_contra! h
    have hp0 : ‖p‖ = 0 := le_antisymm h (norm_nonneg _)
    have hq0 : ‖q‖ = 0 := le_antisymm (by simpa [hp0] using hpq) (norm_nonneg _)
    exact hJ (by simpa [det_wirtinger, ← show ‖p‖ = ‖wirtinger (A 1) (A Complex.I)‖ from rfl,
      ← show ‖q‖ = ‖wirtingerBar (A 1) (A Complex.I)‖ from rfl, hp0, hq0])
  have hqlt : ‖q‖ < ‖p‖ := hpq.trans_lt (by nlinarith)
  let ε := (‖p‖ - ‖q‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hDiff : HasFDerivAt f A x :=
    ((hf.differentiableOn (by simp) x hx).differentiableAt (hU.mem_nhds hx)).hasFDerivAt
  have hn : ∀ᶠ y in 𝓝 x, ‖f y - f x - A (y - x)‖ ≤ ε * ‖y - x‖ :=
    Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hDiff) hε
  have hUx : ∀ᶠ y in 𝓝 x, y ∈ U := hU.mem_nhds hx
  obtain ⟨R₀, hR₀, hRball⟩ := Metric.mem_nhds_iff.mp (hUx.and hn)
  let R := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hB : closedBall x R ⊆ U := fun y hy =>
    (hRball (closedBall_subset_ball (half_lt_self hR₀) hy)).1
  refine ⟨R, hR, hB, ?_⟩
  intro r hr hrR
  let γ := displacementCurve hf.continuousOn hr.le ((closedBall_subset_closedBall hrR).trans hB)
  let η : ComplexCurve := ⟨fun t => circleMap 0 r (2 * Real.pi * (t : ℝ)), by
    unfold circleMap; fun_prop⟩
  let δ : ComplexCurve := ContinuousMap.const I p * η
  have hη : η 1 = η 0 := by simp [η, circleMap, Complex.exp_two_pi_mul_I]
  have hη0 (t : I) : η t ≠ 0 := circleMap_ne_center hr.ne'
  have hδ : δ 1 = δ 0 := by simp [δ, hη]
  have hγ : γ 1 = γ 0 := displacement_closed _ _ _
  have hclose (t : I) : ‖γ t - δ t‖ < ‖δ t‖ := by
    let y := chartCircle x r t
    have hy : y ∈ closedBall x R := chartCircle_mem x hr.le hrR t
    have herr := (hRball (closedBall_subset_ball (half_lt_self hR₀) hy)).2
    have he : y - x = η t := circleMap_sub_center _ _ _
    have hlen : ‖η t‖ = r := by rw [show η t = circleMap 0 r _ from rfl,
      norm_circleMap_zero, abs_of_pos hr]
    change ‖f y - f x - p * η t‖ < ‖p * η t‖
    rw [he] at herr
    rw [apply_eq_wirtinger] at herr
    change ‖f y - f x - (p * η t + q * starRingEnd ℂ (η t))‖ ≤ ε * ‖η t‖ at herr
    rw [show f y - f x - p * η t =
      (f y - f x - (p * η t + q * starRingEnd ℂ (η t))) + q * starRingEnd ℂ (η t) by ring]
    calc
      _ ≤ ε * r + ‖q‖ * r := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_conj, hlen]
        simpa only [hlen] using add_le_add_left herr (‖q‖ * r)
      _ < _ := by rw [norm_mul, hlen]; dsimp [ε]; nlinarith
  have hw : winding γ 0 = 1 := (winding_close δ γ hδ hγ hclose).symm.trans
    ((winding_scale η hη hη0 (norm_pos_iff.mp hp)).trans (winding_circle 0 r hr))
  apply winding_to_argument γ (fun _ => rfl) hγ
  · intro t he
    simpa [he, norm_neg] using hclose t
  · exact hw

private theorem smooth_normalized_sphere_solution {b : ℂ → ℂ} {k : ℝ}
    (hs : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (hb : ∀ z, ‖b z‖ ≤ k) (hk : k < 1) :
    ∃ H : Sphere ≃ₜ Sphere,
      IsSmoothSphereDiffeomorphism H ∧ IsNormalizedBeltramiSolution b H := by
  have hk0 := (norm_nonneg (b 0)).trans (hb 0)
  have hn : Specs.YeChenExp.Resolvent.coefficientNorm b ≤ k := by
    unfold Specs.YeChenExp.Resolvent.coefficientNorm
    have h := eLpNorm_le_of_ae_bound (p := ∞) (μ := planeArea)
      hs.continuous.aestronglyMeasurable (Eventually.of_forall hb)
    have h' : eLpNorm b ∞ planeArea ≤ ENNReal.ofReal k := by simpa using h
    simpa [ENNReal.toReal_ofReal hk0] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h'
  obtain ⟨u, v, h, H, _, _, _, _, _, _, _, hSm, _, hPos, _, _, hAna, h0, ha, _, hEq⟩ :=
    smoothIntegration b k hs hc hn hk
  have hSi : IsSmoothSphereDiffeomorphism H.onePointCongr := by
    refine ⟨onePointCongr_smooth H h0 hSm.1 hSm.2.2.1, ?_⟩
    exact onePointCongr_smooth H.symm (H.symm_apply_eq.mpr h0.symm) hSm.2.1 hSm.2.2.2
  have hBs := onePointCongr_solves h0 hSm hEq
  refine ⟨H.onePointCongr, hSi, ?_, rfl, congrArg sphereFinite h0, ?_, hBs⟩
  · exact smooth_orientation hSi hBs (Eventually.of_forall hb) hk
  · have ha' : H normalizationMark = normalizationMark := by
      simpa [normalizationMark, Specs.YeChenExp.WeakData.normalizationMark, turn] using ha
    exact congrArg sphereFinite ha'

private theorem winding_displacement_of_radii {U : Set ℂ} {g : ℂ → ℂ}
    (hg : ContinuousOn g U) (hi : InjOn g U) {x : ℂ} {r₀ r : ℝ}
    (h₀ : 0 < r₀) (h₀r : r₀ ≤ r) (hB : closedBall x r ⊆ U) :
    winding (displacementCurve hg h₀.le ((closedBall_subset_closedBall h₀r).trans hB)) 0 =
      winding (displacementCurve hg (h₀.le.trans h₀r) hB) 0 := by
  let ρ (u : I) := (1 - (u : ℝ)) * r₀ + (u : ℝ) * r
  have hρ (u : I) : 0 < ρ u ∧ ρ u ≤ r := by
    have hlo : r₀ ≤ ρ u := by dsimp [ρ]; nlinarith [mul_nonneg u.2.1 (sub_nonneg.mpr h₀r)]
    have hhi : ρ u ≤ r := by
      dsimp [ρ]
      nlinarith [mul_nonneg (sub_nonneg.mpr u.2.2) (sub_nonneg.mpr h₀r)]
    exact ⟨h₀.trans_le hlo, hhi⟩
  have hρcont : Continuous ρ :=
    ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)
  have ht : Continuous (fun a : I × I => (a.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hrad : Continuous (fun a : I × I => (ρ a.2 : ℂ)) :=
    Complex.continuous_ofReal.comp (hρcont.comp continuous_snd)
  have hang : Continuous (fun a : I × I => ((2 * Real.pi * (a.1 : ℝ) : ℝ) : ℂ) * Complex.I) :=
    (Complex.continuous_ofReal.comp (continuous_const.mul ht)).mul continuous_const
  let C : I × I → ℂ := fun a => chartCircle x (ρ a.2) a.1
  have hC : Continuous C :=
    continuous_const.add (hrad.mul (Complex.continuous_exp.comp hang))
  have hCU (a : I × I) : C a ∈ U :=
    hB (chartCircle_mem x (hρ a.2).1.le (hρ a.2).2 a.1)
  let Q : C(I × I, ℂ) :=
    ⟨fun a => g (C a) - g x, (hg.comp_continuous hC hCU).sub continuous_const⟩
  apply winding_homotopy _ _ 0 Q
  · rintro ⟨t, u⟩ he
    exact circleMap_ne_center (hρ u).1.ne'
      (hi (hB (chartCircle_mem x (hρ u).1.le (hρ u).2 t))
        (hB (mem_closedBall_self (h₀.le.trans h₀r))) (sub_eq_zero.mp he))
  · intro u
    simp [Q, C, chartCircle, circleMap, Complex.exp_two_pi_mul_I]
  · intro t
    simp [Q, C, displacementCurve, ρ]
  · intro t
    simp [Q, C, displacementCurve, ρ]

open private chart_map_continuous chart_uniform_limit from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.WeakPass

set_option maxHeartbeats 800000 in
private theorem orientation_of_uniform_limit {H : ℕ → Sphere ≃ₜ Sphere}
    {G : Sphere ≃ₜ Sphere} (hOr : ∀ n, OrientationPreserving (H n))
    (hlim : TendstoUniformlyChordal (fun n => H n) G) : OrientationPreserving G := by
  intro c d x hx
  let V := chartMapDomain G c d
  have hV : IsOpen V := isOpen_chartMapDomain G c d
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx)
  let R := s / 2
  have hR : 0 < R := half_pos hs
  have hB : closedBall x R ⊆ V := (closedBall_subset_ball (half_lt_self hs)).trans hsub
  obtain ⟨hdom, hconv, _⟩ := chart_uniform_limit (H := fun n => H n) G.continuous hlim
    c d (isCompact_closedBall x R) hB
  refine ⟨R, hR, hB, ?_⟩
  intro r hr hrR
  let f := chartMap G c d
  have hf : ContinuousOn f V := chart_map_continuous G.continuous c d
  have hBR : closedBall x r ⊆ closedBall x R := closedBall_subset_closedBall hrR
  let γ := displacementCurve hf hr.le (hBR.trans hB)
  have hγ : γ 1 = γ 0 := displacement_closed _ _ _
  have hinj (J : Sphere ≃ₜ Sphere) : InjOn (chartMap J c d) (chartMapDomain J c d) := by
    intro z hz w hw he
    exact (sphereChart c).symm.injOn hz.1 hw.1
      (J.injective ((sphereChart d).injOn hz.2 hw.2 he))
  have hγ0 (t : I) : γ t ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact circleMap_ne_center hr.ne' (hinj G (hB (chartCircle_mem x hr.le hrR _)) hx he)
  obtain ⟨t₀, _, hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty (α := I)) γ.continuous.norm.continuousOn
  let ε := ‖γ t₀‖ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity [norm_pos_iff.mpr (hγ0 t₀)]
  obtain ⟨n, hn, hεn⟩ := (hdom.and ((Metric.tendstoUniformlyOn_iff.mp hconv) ε hε)).exists
  have hBn : closedBall x R ⊆ chartMapDomain (H n) c d := hn
  have hxn : x ∈ chartMapDomain (H n) c d := hBn (mem_closedBall_self hR.le)
  let g := chartMap (H n) c d
  have hg : ContinuousOn g (chartMapDomain (H n) c d) := chart_map_continuous (H n).continuous c d
  let δ := displacementCurve hg hr.le (hBR.trans hBn)
  have hδ : δ 1 = δ 0 := displacement_closed _ _ _
  have hclose (t : I) : ‖δ t - γ t‖ < ‖γ t‖ := by
    let y := chartCircle x r t
    have hy := chartCircle_mem x hr.le hrR (t : ℝ)
    have ht := hεn y hy
    have ht' := hεn x (mem_closedBall_self hR.le)
    change dist (f y) (g y) < ε at ht
    change dist (f x) (g x) < ε at ht'
    rw [dist_comm, dist_eq_norm] at ht ht'
    change ‖(g y - g x) - (f y - f x)‖ < _
    rw [show g y - g x - (f y - f x) = (g y - f y) - (g x - f x) by ring]
    have hm : ‖γ t₀‖ ≤ ‖γ t‖ := hmin (mem_univ t)
    have hnorm := norm_sub_le (g y - f y) (g x - f x)
    dsimp [ε] at ht ht'
    have hp := norm_pos_iff.mpr (hγ0 t₀)
    linarith
  obtain ⟨S, hS, hSB, hWind⟩ := hOr n c d x hxn
  let r₀ := min r S
  have h₀ : 0 < r₀ := lt_min hr hS
  have h₀r : r₀ ≤ r := min_le_left _ _
  let δ₀ := displacementCurve hg h₀.le ((closedBall_subset_closedBall h₀r).trans (hBR.trans hBn))
  have hδ₀ : δ₀ 1 = δ₀ 0 := displacement_closed _ _ _
  have hw₀ : winding δ₀ 0 = 1 :=
    argument_to_winding δ₀ (fun _ => rfl) hδ₀ (hWind r₀ h₀ (min_le_right _ _))
  have hrad : winding δ₀ 0 = winding δ 0 :=
    winding_displacement_of_radii hg (hinj (H n)) h₀ h₀r (hBR.trans hBn)
  have hw : winding γ 0 = 1 := (winding_close γ δ hγ hδ hclose).trans
    (hrad.symm.trans hw₀)
  exact winding_to_argument γ (fun _ => rfl) hγ hγ0 hw

theorem weak_integration : weak_integration_type := by
  intro β k hβ hb hk
  obtain ⟨b, hbs, hbae, hbm⟩ := smooth_beltrami_approximation β k hβ hb
  have hm (n : ℕ) : IsMeasurableBeltrami (b n) := (hbs n).1.continuous.aemeasurable
  have hbound (n : ℕ) : BeltramiBound (b n) k := Eventually.of_forall (hbs n).2.2
  choose H hSm hSol using fun n =>
    smooth_normalized_sphere_solution (hbs n).1 (hbs n).2.1 (hbs n).2.2 hk
  let E := ENNReal.ofReal (((1 + k) / (1 - k)) + 1) * sphericalArea univ
  have hE : E < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top spherical_area_lt_top
  have hEns (n : ℕ) : smoothSphericalDirichletEnergy (H n) ≤ E ∧
      smoothSphericalDirichletEnergy (H n).symm ≤ E :=
    smooth_sphere_beltrami_energy (H n) (b n) k (hSm n) (hSol n).1 (hSol n).2.2.2.2 (hbound n) hk
  have hfixed (n : ℕ) : FixesSphereMarks (H n) :=
    ⟨(hSol n).2.2.1, (hSol n).2.2.2.1, (hSol n).2.1⟩
  obtain ⟨R, M, hR, hM, hcompact⟩ := normalized_spherical_compactness E.toNNReal
  obtain ⟨hmod, s, G, hs, hG, hlim, hlimInv, hmodG, hmodInv⟩ :=
    hcompact H hfixed hSm (by simpa [hE.ne] using hEns)
  let H' n := H (s n)
  let b' n := b (s n)
  have hb'm : TendstoInMeasure sphericalArea
      (fun n p => b' n (finiteCoordinate p)) atTop (fun p => β (finiteCoordinate p)) :=
    fun ε hε => (hbm ε hε).comp hs.tendsto_atTop
  have hEq : SolvesSphereBeltrami G β := by
    refine weak_sphere_beltrami_limit (l := atTop) (H := fun n => H' n)
      (dx := fun n c d z => fderiv ℝ (chartMap (H' n) c d) z 1)
      (dy := fun n c d z => fderiv ℝ (chartMap (H' n) c d) z Complex.I)
      (E := E) (k := k) G.continuous hlim hE ?_ hk (fun n => hm (s n)) hβ
      (fun n => hbound (s n)) hb hb'm
    exact Eventually.of_forall fun n => ⟨(H' n).continuous,
      sphere_smooth_gradients (hSm (s n)).1, (hEns (s n)).1,
      fun c d => ae_classical_beltrami (hSm (s n)) ((hSol (s n)).2.2.2.2) c d⟩
  have hOr := orientation_of_uniform_limit (fun n => (hSol (s n)).1) hlim
  refine ⟨b', H', G, R, M, ⟨fun n => hbs (s n), fun c => ?_, hb'm⟩,
    fun n => ⟨hSm (s n), hSol (s n)⟩, ⟨hOr, hG.2.2, hG.1, hG.2.1, hEq⟩,
    hlim, hlimInv, hR, hM, fun n => hmod (s n), hmodG, hmodInv, fun n => hEns (s n), ?_⟩
  · exact (hbae c).mono fun z hz => hz.comp hs.tendsto_atTop
  · have hlocal (F : ℕ → Sphere ≃ₜ Sphere) (L : Sphere ≃ₜ Sphere)
        (hF : ∀ n, SmoothSphereMap (F n))
        (hEF : ∀ n, smoothSphericalDirichletEnergy (F n) ≤ E)
        (hFL : TendstoUniformlyChordal (fun n => F n) L) :=
      spherical_chart_bounds (l := atTop) (H := fun n => F n)
        (dx := fun n c d z => fderiv ℝ (chartMap (F n) c d) z 1)
        (dy := fun n c d z => fderiv ℝ (chartMap (F n) c d) z Complex.I)
        (E := E) L.continuous hFL hE
        (Eventually.of_forall fun n => ⟨(F n).continuous, sphere_smooth_gradients (hF n), hEF n⟩)
    rintro F L (⟨hF, hL⟩ | ⟨hF, hL⟩) c d U hU hUc hsub
    · subst F
      subst L
      obtain ⟨hdom, _, hC⟩ := hlocal H' G (fun n => (hSm (s n)).1)
        (fun n => (hEns (s n)).1) hlim c d U hU hUc hsub
      exact ⟨hdom, hC⟩
    · subst F
      subst L
      obtain ⟨hdom, _, hC⟩ := hlocal (fun n => (H' n).symm) G.symm (fun n => (hSm (s n)).2)
        (fun n => (hEns (s n)).2) hlimInv c d U hU hUc hsub
      exact ⟨hdom, hC⟩

end YeChenExp
