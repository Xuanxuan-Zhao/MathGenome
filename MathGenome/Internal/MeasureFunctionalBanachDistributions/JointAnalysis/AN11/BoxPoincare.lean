import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.BoxPoincare
import MathGenome.Internal.FourierSobolev.P102.U4.SlabPoincare
import MathGenome.Internal.FourierSobolev.P102.U4.MeyersSerrin
import MathGenome.Internal.FourierSobolev.P102.Sobolev.MeanZeroPoincare
import Mathlib.MeasureTheory.Integral.Prod

/-! AN11-C04-06, rectangular boxes. For each segment parameter t we integrate
first in the endpoint with coefficient at least 1/2. The inverse Jacobian
is then at most 2^d. Convexity keeps the segment inside the domain, so
the gradient can be set to zero outside for this change of variables.
The line estimate and the estimate for subtracting the mean both use
the integral power inequality, including its linear endpoint. -/

noncomputable section
open Set TopologicalSpace MeasureTheory Filter P102.U4 SlabPoincareData SlabPoincareProof
open scoped ENNReal Topology
namespace JointAnalysis.AN11
set_option maxHeartbeats 800000
variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜] {Ω : Opens (Space d)}
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "νΩ" => volume.restrict (Ω : Set (Space d))
local notation "S" => (Ω : Set (Space d))
local notation "D" => Metric.diam S

private lemma avg_diff [IsFiniteMeasure νΩ] [NeZero νΩ] {f : Space d → 𝕜}
    (hf : Integrable f νΩ) (x : Space d) :
    f x - (⨍ y, f y ∂νΩ) = ⨍ y, f x - f y ∂νΩ := by
  simpa using (average_sub (integrable_const (f x)) hf).symm

theorem boxPoincareSup : Expected.BoxPoincareSup := by
  intro n K inst U hb hc f hf B hB hder x hx
  let ν := volume.restrict (U : Set (Space n))
  let : IsFiniteMeasure ν := ⟨by simpa [ν] using (show volume (U : Set (Space n)) < ∞ from hb.measure_lt_top)⟩
  have hv : ν univ ≠ 0 := by simpa [ν] using (U.isOpen.measure_pos volume ⟨x,hx⟩).ne'
  let : NeZero ν := ⟨fun h => hv (by rw [h]; simp)⟩
  let C := Metric.diam (U : Set (Space n)) * B
  have h : ∀ᵐ y ∂ν, ‖f x - f y‖ ≤ C := by
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with y hy
    refine (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hf.differentiableOn one_ne_zero z hz).differentiableAt
        (U.isOpen.mem_nhds hz)) hder hy hx).trans ?_
    rw [← dist_eq_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (Metric.dist_le_diam_of_mem hb hx hy) hB
  have hi : Integrable f ν := by
    refine (integrable_const (‖f x‖ + C)).mono'
      (hf.continuousOn.aestronglyMeasurable U.isOpen.measurableSet) ?_
    filter_upwards [h] with y hy
    exact (norm_sub_norm_le (f y) (f x) |>.trans
      ((norm_sub_rev _ _).le.trans hy)) |> fun a => by linarith
  rw [avg_diff hi, average_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hp : 0 < ν.real univ := ENNReal.toReal_pos hv (measure_ne_top _ _)
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le_const h)
    (inv_nonneg.mpr hp.le)).trans (by change (ν.real univ)⁻¹ * (C * ν.real univ) ≤ C; field_simp; exact le_rfl)

private lemma affine_bound (g : Space d → ℝ≥0∞) (hg : Measurable g)
    {a : ℝ} (ha : 1 / 2 ≤ a) (z : Space d) :
    (∫⁻ x, g (a • x + z) ∂νΩ) ≤ (2 : ℝ≥0∞)^d * ∫⁻ x, g x := by
  have ha' : 0 < a := by linarith
  calc
    _ ≤ ∫⁻ x, g (a • x + z) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, g (x + z) ∂Measure.map (a • ·) volume :=
      (lintegral_map (hg.comp (measurable_id.add_const z))
        (measurable_id.const_smul a)).symm
    _ ≤ _ := by
      rw [Measure.map_addHaar_smul _ ha'.ne', lintegral_smul_measure,
        lintegral_add_right_eq_self, smul_eq_mul, finrank_euclideanSpace_fin,
        abs_of_pos (by positivity), ← inv_pow, ENNReal.ofReal_pow (by positivity)]
      gcongr
      exact (ENNReal.ofReal_le_ofReal ((inv_le_iff_one_le_mul₀ ha').mpr
        (by linarith : 1 ≤ 2 * a))).trans (by norm_num)

private def path (x y : Space d) (t : ℝ) := (1-t) • x + t • y

private lemma path_bound [IsFiniteMeasure νΩ] (g : Space d → ℝ≥0∞) (hg : Measurable g)
    (t : ℝ) :
    (∫⁻ x, ∫⁻ y, g (path x y t) ∂νΩ ∂νΩ) ≤
      ((2 : ℝ≥0∞)^d * ∫⁻ x, g x) * νΩ univ := by
  rcases le_total (1/2) t with ht | ht
  · rw [← lintegral_const]
    apply lintegral_mono
    intro x
    simp only [path, add_comm ((1-t) • x)]
    exact affine_bound g hg ht _
  · rw [lintegral_lintegral_swap (f := fun x y : Space d => g (path x y t))
      (by unfold Function.uncurry path; fun_prop), ← lintegral_const]
    exact lintegral_mono fun y => affine_bound g hg (by linarith : 1/2 ≤ 1-t) _

private lemma avg_power [IsFiniteMeasure νΩ] [NeZero νΩ] {f : Space d → 𝕜}
    (hf : Integrable f νΩ) {q : ℝ} (hq : 1 ≤ q) (x : Space d) :
    ‖f x - ⨍ y, f y ∂νΩ‖ₑ ^ q * νΩ univ ≤ ∫⁻ y, ‖f x - f y‖ₑ ^ q ∂νΩ := by
  have h0 : νΩ univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne νΩ)
  have ht := measure_ne_top νΩ univ
  have hq0 : 0 ≤ q := by linarith
  rw [avg_diff hf, average_eq, enorm_smul, Real.enorm_eq_ofReal_abs,
    abs_of_nonneg (by positivity), measureReal_def, ← ENNReal.toReal_inv,
    ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h0), ENNReal.mul_rpow_of_nonneg _ _ hq0]
  refine (mul_le_mul_left (mul_le_mul_right
    ((ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hq0).trans
      (lintegral_enorm_rpow_bound ((integrable_const (f x)).sub hf).aestronglyMeasurable hq)) _) _).trans ?_
  simp only [Pi.sub_apply]
  rw [← mul_assoc, mul_right_comm, mul_assoc ((νΩ univ)⁻¹ ^ q), show νΩ univ ^ (q-1) * νΩ univ = νΩ univ ^ (q-1+1 : ℝ) by rw [ENNReal.rpow_add _ _ h0 ht, ENNReal.rpow_one],
    sub_add_cancel, ENNReal.inv_rpow, ENNReal.inv_mul_cancel (by positivity)
      (ENNReal.rpow_ne_top_of_nonneg hq0 ht), one_mul]


private def grad (f : Space d → 𝕜) (x : Space d) : EuclideanSpace 𝕜 (Fin d) :=
  WithLp.toLp 2 (fun i => fderiv ℝ f x (coordinateVector d i))

private lemma path_mem (hc : Convex ℝ S) {x y : Space d} (hx : x ∈ S) (hy : y ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : path x y t ∈ S :=
  hc hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

private lemma line_power (hb : Bornology.IsBounded S) (hc : Convex ℝ S)
    {f : Space d → 𝕜} (hf : ContDiffOn ℝ 1 f S) {q : ℝ} (hq : 1 ≤ q)
    {x y : Space d} (hx : x ∈ S) (hy : y ∈ S) :
    ‖f x - f y‖ₑ ^ q ≤ ENNReal.ofReal D ^ q *
      ∫⁻ t in Ioc (0:ℝ) 1, ‖(S).indicator (grad f) (path x y t)‖ₑ ^ q := by
  let F := fun t => fderiv ℝ f (path x y t) (y-x)
  have hF : ContinuousOn F (Icc 0 1) :=
    ((hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).comp
      (show Continuous (path x y) by unfold path; fun_prop).continuousOn
      (fun _ ht => path_mem hc hx hy ht)).clm_apply continuousOn_const
  have he : path x y = fun s : ℝ => x + s • (y-x) := by
    funext s
    unfold path
    module
  have hder (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun s => f (path x y s)) (F t) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have hm := path_mem hc hx hy ht
    have hd := (hf.differentiableOn one_ne_zero _ hm).differentiableAt (Ω.isOpen.mem_nhds hm)
    apply hd.hasFDerivAt.comp_hasDerivAt t (f := path x y)
    rw [he]
    simpa using (((hasDerivAt_id t).smul_const (y-x)).const_add x)
  have hid : (∫ t in Ioc (0:ℝ) 1, F t) = f y - f x := by
    rw [← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder
        (hF.intervalIntegrable_of_Icc zero_le_one)]
    simp [path]
  have hq0 : 0 ≤ q := by linarith
  rw [enorm_sub_rev, ← hid]
  refine (ENNReal.rpow_le_rpow (enorm_integral_le_lintegral_enorm _) hq0).trans ?_
  have ha := lintegral_enorm_rpow_bound
    ((hF.mono Ioc_subset_Icc_self).aestronglyMeasurable (μ := volume) measurableSet_Ioc) hq
  simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one,
    ENNReal.one_rpow, one_mul] at ha
  refine ha.trans ?_
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hq0 ENNReal.ofReal_ne_top)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Set.indicator_of_mem (path_mem hc hx hy (Ioc_subset_Icc_self ht)),
    ← ENNReal.mul_rpow_of_nonneg _ _ hq0]
  apply ENNReal.rpow_le_rpow _ hq0
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul Metric.diam_nonneg]
  apply ENNReal.ofReal_le_ofReal
  unfold F
  rw [fderiv_apply_eq_coordinate_sum]
  exact (norm_directional_sum_le (y-x) (grad f (path x y t))).trans
    (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hb hy hx)
      (norm_nonneg _))

private lemma path_integral [IsFiniteMeasure νΩ] (g : Space d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, ∫⁻ y, ∫⁻ t in Ioc (0:ℝ) 1, g (path x y t) ∂volume ∂νΩ ∂νΩ) ≤
      ((2 : ℝ≥0∞)^d * ∫⁻ x, g x) * νΩ univ := by
  let H := fun (z : Space d × Space d) (t : ℝ) => g (path z.1 z.2 t)
  have hm : Measurable (Function.uncurry H) := by unfold Function.uncurry H path; fun_prop
  let τ := volume.restrict (Ioc (0:ℝ) 1)
  rw [← lintegral_prod (fun z => ∫⁻ t, H z t ∂τ) hm.lintegral_prod_right.aemeasurable,
    lintegral_lintegral_swap hm.aemeasurable]
  refine (lintegral_mono (g := fun _ => ((2 : ℝ≥0∞)^d * ∫⁻ x, g x) * νΩ univ) ?_).trans ?_
  · intro t
    dsimp only
    rw [lintegral_prod _ (show Measurable (fun z => H z t) by unfold H path; fun_prop).aemeasurable]
    exact path_bound g hg t
  · simp [τ]

private lemma power_bound [IsFiniteMeasure νΩ] [NeZero νΩ]
    (hb : Bornology.IsBounded S) (hc : Convex ℝ S) {f : Space d → 𝕜}
    (hf : ContDiffOn ℝ 1 f S) (hi : Integrable f νΩ) {q : ℝ} (hq : 1 ≤ q) :
    (∫⁻ x, ‖f x - ⨍ y, f y ∂νΩ‖ₑ ^ q ∂νΩ) ≤
      ENNReal.ofReal D ^ q * ((2 : ℝ≥0∞)^d * ∫⁻ x, ‖grad f x‖ₑ ^ q ∂νΩ) := by
  classical
  have hq0 : 0 ≤ q := by linarith
  let g := fun x => ‖(S).indicator (grad f) x‖ₑ ^ q
  have hg : Measurable g := by
    have hgrad : ContinuousOn (grad f) S := by
      unfold grad
      apply Continuous.comp_continuousOn (PiLp.continuous_toLp 2 (fun _ : Fin d => 𝕜))
      apply continuousOn_pi.mpr
      intro i
      exact (hf.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).clm_apply continuousOn_const
    have hm : Measurable ((S).indicator (grad f)) :=
      hgrad.measurable_piecewise continuousOn_const Ω.isOpen.measurableSet
    exact hm.enorm.pow_const _
  have he : (∫⁻ x, g x) = ∫⁻ x, ‖grad f x‖ₑ ^ q ∂νΩ := by
    rw [← lintegral_indicator Ω.isOpen.measurableSet]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ S
    · simp [g, hx]
    · simp [g, hx, ENNReal.zero_rpow_of_pos (by linarith : 0 < q)]
  rw [← he]
  apply (ENNReal.mul_le_mul_iff_left (Measure.measure_univ_ne_zero.mpr (NeZero.ne νΩ))
    (measure_ne_top _ _)).mp
  rw [← lintegral_mul_const' _ _ (measure_ne_top _ _), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (path_integral g hg) _)
  have ht := ENNReal.rpow_ne_top_of_nonneg hq0 (ENNReal.ofReal_ne_top (r := D))
  rw [← lintegral_const_mul' _ _ ht]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
  refine (avg_power hi hq x).trans ?_
  rw [← lintegral_const_mul' _ _ ht]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
  exact line_power hb hc hf hq hx hy


private lemma smooth_bound [IsFiniteMeasure νΩ] [NeZero νΩ]
    (hb : Bornology.IsBounded S) (hc : Convex ℝ S) (hp : p ≠ ∞)
    (u : Sobolev 𝕜 Ω 1 p) {f : Space d → 𝕜} (hf : ContDiffOn ℝ 1 f S)
    (hu : RepresentsSobolevOn f u) :
    (eLpNorm (fun x => sobolevUnderlying u x - ⨍ y, sobolevUnderlying u y ∂νΩ)
      p νΩ).toReal ≤ (2:ℝ)^(d+1) * D * ‖sobolevGradient u‖ := by
  have hu0 : (sobolevUnderlying u : Space d → 𝕜) =ᵐ[νΩ] f := by
    simpa [sobolevUnderlying, zeroSobolevIndex, multiPartial, partialWord] using
      hu (zeroSobolevIndex d 1)
  have hug : (sobolevGradient u : Space d → EuclideanSpace 𝕜 (Fin d)) =ᵐ[νΩ] grad f := by
    refine (sobolevGradient_ae u).trans ?_
    filter_upwards [ae_all_iff.mpr (fun i : Fin d => hu (SlabPoincareData.firstSobolevIndex i))] with x hx
    ext i
    simpa [sobolevGradientRepresentative, grad, sobolevFirstDerivative, SlabPoincareData.firstSobolevIndex,
      multiPartial, partialWord] using hx i
  have hp1 : 1 ≤ p := Fact.out
  have hp0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp hp1
  have hq0 : 0 < p.toReal := by linarith
  have hi := ((Lp.memLp (sobolevUnderlying u)).integrable hp1).congr hu0
  have hg := (Lp.memLp (sobolevGradient u)).ae_eq hug
  have hav : (⨍ y, sobolevUnderlying u y ∂νΩ) = ⨍ y, f y ∂νΩ := by
    rw [average_eq, average_eq, integral_congr_ae hu0]
  erw [hav, eLpNorm_congr_ae (hu0.sub (EventuallyEq.rfl (f := fun _ => ⨍ y, f y ∂νΩ))),
    Lp.norm_def, eLpNorm_congr_ae hug]
  have h : eLpNorm (fun x => f x - ⨍ y, f y ∂νΩ) p νΩ ≤
      ENNReal.ofReal D * ((2:ℝ≥0∞)^d * eLpNorm (grad f) p νΩ) := by
    erw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp
      (hi.aestronglyMeasurable.sub aestronglyMeasurable_const),
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp hg.aestronglyMeasurable]
    refine (ENNReal.rpow_le_rpow (power_bound hb hc hf hi hq)
      (by positivity : 0 ≤ 1 / p.toReal)).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal),
      ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / p.toReal)]
    gcongr
    exact (ENNReal.rpow_le_rpow_of_exponent_le (by exact one_le_pow₀ (by norm_num))
      (one_div_le_one_div_of_le zero_lt_one hq)).trans (by simp)
  refine (ENNReal.toReal_mono (by have := hg.eLpNorm_lt_top.ne; finiteness) h).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal Metric.diam_nonneg,
    ENNReal.toReal_pow, ENNReal.toReal_ofNat, mul_left_comm, ← mul_assoc]
  gcongr
  norm_num
  omega

open P102.Sobolev.MeanZeroPoincare in
private lemma continuous_centered [IsFiniteMeasure νΩ] :
    Continuous (fun u : Sobolev 𝕜 Ω 1 p =>
      (eLpNorm (fun x => sobolevUnderlying u x - ⨍ y, sobolevUnderlying u y ∂νΩ)
        p νΩ).toReal) := by
  have hu : Continuous (fun u : Sobolev 𝕜 Ω 1 p => sobolevUnderlying u) :=
    (sobolevUnderlyingCLM Ω 1 p).continuous
  have hm : Continuous (fun u : Sobolev 𝕜 Ω 1 p => ⨍ y, sobolevUnderlying u y ∂νΩ) := by
    simp_rw [average_eq, ← integralLp_eq Ω p]
    exact continuous_const.smul ((integralLp Ω p).continuous.comp hu)
  have hk : Continuous (fun u : Sobolev 𝕜 Ω 1 p =>
      Lp.const p νΩ (⨍ y, sobolevUnderlying u y ∂νΩ)) :=
    (Lp.constL p νΩ 𝕜).continuous.comp hm
  apply (hu.sub hk).norm.congr
  intro u
  rw [Lp.norm_def]
  apply congrArg ENNReal.toReal
  apply eLpNorm_congr_ae
  exact (Lp.coeFn_sub _ _).trans (EventuallyEq.rfl.sub (Lp.coeFn_const _ _ _))

private lemma all_bound (hb : Bornology.IsBounded S) (hc : Convex ℝ S) (hp : p ≠ ∞)
    (u : Sobolev 𝕜 Ω 1 p) :
    (eLpNorm (fun x => sobolevUnderlying u x - ⨍ y, sobolevUnderlying u y ∂νΩ)
      p νΩ).toReal ≤ (2:ℝ)^(d+1) * D * ‖sobolevGradient u‖ := by
  let : IsFiniteMeasure νΩ := ⟨by rw [Measure.restrict_apply_univ]; exact hb.measure_lt_top⟩
  by_cases h : νΩ = 0
  · have he (g : Space d → 𝕜) : eLpNorm g p νΩ = 0 := by rw [h, eLpNorm_measure_zero]
    rw [he, ENNReal.toReal_zero]
    positivity
  let : NeZero νΩ := ⟨h⟩
  obtain ⟨f,v,hf,hv,-⟩ := meyersSerrin_smoothDensity Ω 1 p hp u
  have hg : Continuous (fun w : Sobolev 𝕜 Ω 1 p => sobolevGradient w) :=
    sobolevGradientCLM.continuous.congr (fun w => sobolevGradientCLM_apply w)
  refine le_of_tendsto_of_tendsto
    (continuous_centered.continuousAt.tendsto.comp hv)
    (tendsto_const_nhds.mul (hg.continuousAt.tendsto.comp hv).norm) ?_
  exact Eventually.of_forall fun n =>
    smooth_bound hb hc hp (v n) ((hf n).1.of_le (by simp)) (hf n).2

theorem boxPoincare : Expected.BoxPoincare := by
  intro n K inst U hb hc r hr hp u
  exact all_bound hb hc hp u

end JointAnalysis.AN11
