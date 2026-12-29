import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ChartBlowup
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.GraphAtlas
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenDifferentiation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Function Metric Filter
open scoped ENNReal NNReal Topology MeasureTheory
noncomputable section
namespace A056
namespace Chart
open private A056.Area.jac_meas from MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_AREA
variable {m n : ℕ} {K A : Set (E m)} {f : E m → E n} {L B : ℝ≥0}

private theorem param (hc : IsCompact K) (hf : LipschitzWith L f)
    (hb : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ B * dist (f x) (f y))
    (ha : A ⊆ K) (hs : NullMeasurableSet (f '' A) (H m)) :
    InjOn f K ∧ NullMeasurableSet A (euclideanVolume m) := by
  have hi : InjOn f K := by
    intro x hx y hy h
    exact dist_le_zero.mp (by simpa [h] using hb x hx y hy)
  have hg : LipschitzOnWith B (invFunOn f K) (f '' K) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy]
    exact hb x hx y hy
  have hq : QuasiMeasurePreserving f ((euclideanVolume m).restrict K) (H m) := by
    refine ⟨hf.continuous.measurable, Measure.AbsolutelyContinuous.mk ?_⟩
    intro t ht hz
    rw [Measure.map_apply hf.continuous.measurable ht,
      Measure.restrict_apply (hf.continuous.measurable ht)]
    have h := H_image_le_lipschitz (hg.mono (inter_subset_right (s := t))) (Nat.cast_nonneg m)
    rw [H_eq_euclideanVolume, measure_mono_null inter_subset_left hz, mul_zero] at h
    apply measure_mono_null _ (le_zero_iff.mp h)
    intro x hx
    exact ⟨f x,⟨hx.1,mem_image_of_mem f hx.2⟩,hi.leftInvOn_invFunOn hx.2⟩
  have h := (nullMeasurableSet_restrict hc.measurableSet.nullMeasurableSet).mp (hs.preimage hq)
  have he : f ⁻¹' (f '' A) ∩ K = A := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact hi (ha hy) hx he ▸ hy
    exact fun hx => ⟨mem_image_of_mem f hx,ha hx⟩
  exact ⟨hi,he ▸ h⟩

private theorem chartMap (hm : 1 ≤ m) (hn : m ≤ n) (hf : LipschitzWith L f)
    (hd : ∀ x ∈ A, DifferentiableAt ℝ f x ∧ Injective (fderiv ℝ f x))
    (hi : InjOn f A) (ha : NullMeasurableSet A (euclideanVolume m)) :
    (((euclideanVolume m).restrict A).withDensity (columnJacobianAtENNReal f)).map f =
      (H m).restrict (f '' A) := by
  have hl : LocallyLipschitzOn univ f := fun _ _ => ⟨L,univ,univ_mem,hf.lipschitzOnWith⟩
  ext t ht
  have hp := hf.continuous.measurable ht
  rw [Measure.map_apply hf.continuous.measurable ht, withDensity_apply _ hp,
    Measure.restrict_restrict hp, Measure.restrict_apply ht]
  let S := f ⁻¹' t ∩ A
  have hs : NullMeasurableSet S (euclideanVolume m) := hp.nullMeasurableSet.inter ha
  have h := (fullColumnArea hm hn isOpen_univ hl hs
    (fun x hx => ⟨⟨mem_univ _,(hd x hx.2).1⟩,(hd x hx.2).2⟩)).2
  have he : (fun y => ((fiber S f y).encard : ℝ≥0∞)) =
      (f '' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext y
    by_cases hy : y ∈ f '' S
    · rw [indicator_of_mem hy]
      obtain ⟨x,hx,rfl⟩ := hy
      have hu : (fiber S f (f x)).Subsingleton :=
        fun _ ha _ hb => hi ha.1.2 hb.1.2 (ha.2.trans hb.2.symm)
      rw [hu.eq_singleton_of_mem (show x ∈ fiber S f (f x) from ⟨hx,rfl⟩)]
      simp
    · rw [indicator_of_notMem hy, show fiber S f y = ∅ from
        eq_empty_of_forall_notMem fun x hx => hy ⟨x,hx.1,hx.2⟩]
      simp
  have hs' := nullMeasurableSet_image_of_lipschitzOnWith hf.lipschitzOnWith
    (subset_univ S) hs
  rw [h,he,lintegral_indicator₀ hs',setLIntegral_one]
  exact congrArg _ (image_preimage_inter f A t)

private theorem plane (D : E m →L[ℝ] E n) {φ : E n → ℝ} (hp : Continuous φ) :
    (∫ y in Set.range D, φ y ∂H m) =
    columnJacobian D * ∫ z, φ (D z) ∂euclideanVolume m := by
  have he : (H m).restrict (Set.range D) =
      (ENNReal.ofReal (columnJacobian D) • euclideanVolume m).map D := by
    ext t ht
    rw [Measure.restrict_apply ht, Measure.map_apply D.continuous.measurable ht,
      Measure.smul_apply, smul_eq_mul, ← image_preimage_eq_inter_range,
      GramVolumes.image, lebesgueVolume_apply]
  rw [he, integral_map D.continuous.measurable.aemeasurable hp.aestronglyMeasurable,
    integral_smul_measure, ENNReal.toReal_ofReal (columnJacobian_nonneg D), smul_eq_mul]

private theorem scale (a : E m) {r : ℝ} (hr : 0 < r) (R : ℝ) (g : E m → ℝ) :
    (r ^ m)⁻¹ * (∫ y in ball a (r * R), g y ∂euclideanVolume m) =
      ∫ z in ball 0 R, g (a + r • z) ∂euclideanVolume m := by
  let G := (ball a (r * R)).indicator g
  have h := Measure.integral_comp_smul_of_nonneg (euclideanVolume m)
    (fun z => G (a + z)) r (hR := hr.le)
  rw [integral_add_left_eq_self G, finrank_euclideanSpace_fin, smul_eq_mul] at h
  rw [← integral_indicator measurableSet_ball, ← h, ← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards with z
  have he : a + r • z ∈ ball a (r * R) ↔ z ∈ ball (0 : E m) R := by
    simp [mem_ball, dist_eq_norm, norm_smul, abs_of_pos hr, hr]
  by_cases hz : z ∈ ball (0 : E m) R
  · rw [show G _ = _ from indicator_of_mem (he.mpr hz) g, indicator_of_mem hz]
  · rw [show G _ = _ from indicator_of_notMem (mt he.mp hz) g, indicator_of_notMem hz]

private theorem errorLimit (hm : 1 ≤ m) (a : E m) (b : E m → ℝ)
    (hl : Tendsto (fun s => ⨍ y in ball a s, ‖b y - b a‖ ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 0)) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ *
      ∫ y in ball a (r * R), ‖b y - b a‖ ∂euclideanVolume m) (𝓝[>] 0) (𝓝 0) := by
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have ht : Tendsto (fun r : ℝ => r * R) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0))).mul_const R
    filter_upwards [self_mem_nhdsWithin] with r hr using mul_pos hr hR
  have t := (hl.comp ht).const_mul (R ^ m * (euclideanVolume m).real (ball 0 1))
  rw [mul_zero] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  simp only [comp_apply]
  rw [← measure_smul_setAverage _ measure_ball_lt_top.ne, smul_eq_mul,
    measureReal_def, measureReal_def, Measure.addHaar_ball _ _ (mul_pos hr hR).le, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_pos hr hR).le _), mul_pow]
  field_simp

private theorem frozen (a : E m) (hf : Continuous f) (hd : DifferentiableAt ℝ f a)
    {φ : E n → ℝ} (hp : Continuous φ) {C : ℝ} (hc : ∀ x, ‖φ x‖ ≤ C)
    (R : ℝ) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ *
      ∫ y in ball a (r * R), φ (r⁻¹ • (f y - f a)) ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 (∫ z in ball 0 R, φ (fderiv ℝ f a z) ∂euclideanVolume m)) := by
  have t : Tendsto (fun r : ℝ =>
      ∫ z in ball (0 : E m) R, φ (r⁻¹ • (f (a + r • z) - f a)) ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 (∫ z in ball 0 R, φ (fderiv ℝ f a z) ∂euclideanVolume m)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
      (Eventually.of_forall fun r => Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun r => Eventually.of_forall fun z => hc _)
      (integrableOn_const measure_ball_lt_top.ne) ?_
    filter_upwards with z
    exact (hp.tendsto _).comp (hd.hasFDerivAt.hasLineDerivAt z).tendsto_slope_zero_right
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (scale a hr R (fun y => φ (r⁻¹ • (f y - f a)))).symm

private theorem replaceWeight (hm : 1 ≤ m) (a : E m) {b : E m → ℝ}
    (hb : Integrable b (euclideanVolume m))
    (hl : Tendsto (fun s => ⨍ y in ball a s, ‖b y - b a‖ ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 0)) {R : ℝ} (hR : 0 < R)
    (g : ℝ → E m → ℝ) {C : ℝ} (hc : ∀ r x, ‖g r x‖ ≤ C) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ *
      ∫ y in ball a (r * R), g r y * (b y - b a) ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := (errorLimit hm a b hl hR).const_mul C
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hi : IntegrableOn (fun y => b y - b a) (ball a (r * R)) (euclideanVolume m) :=
    hb.integrableOn.sub (integrableOn_const measure_ball_lt_top.ne)
  rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)), mul_left_comm C,
    ← integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply norm_integral_le_of_norm_le (hi.norm.const_mul C)
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hc r y) (norm_nonneg _)

private theorem boundedRange (a : E m) {D : E m →L[ℝ] E n} (hi : Injective D)
    {b : E m → ℝ} (hb : ∀ y, b y ≠ 0 → dist y a ≤ B * dist (f y) (f a))
    {φ : E n → ℝ} (hs : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ (∀ z ∉ ball (0 : E m) R, φ (D z) = 0) ∧
      ∀ r : ℝ, 0 < r → ∀ y ∉ ball a (r * R), φ (r⁻¹ • (f y - f a)) * b y = 0 := by
  obtain ⟨S,hS⟩ := (isBounded_iff_subset_ball 0).mp hs.isCompact.isBounded
  have test : ∀ x, φ x ≠ 0 → ‖x‖ < S := by
    intro x hx
    simpa only [mem_ball,dist_zero_right] using hS (show x ∈ tsupport φ from
      subset_closure (show x ∈ support φ from hx))
  obtain ⟨M,_,hM⟩ := D.toLinearMap.injective_iff_antilipschitz.mp hi
  let R := max 0 (max (M * S) (B * S)) + 1
  have hm : M * S < R := lt_add_of_le_of_pos
    ((le_max_left _ _).trans (le_max_right _ _)) zero_lt_one
  have hb' : B * S < R := lt_add_of_le_of_pos
    ((le_max_right _ _).trans (le_max_right _ _)) zero_lt_one
  refine ⟨R,lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one,?_,?_⟩
  · intro z hz
    by_contra h
    apply hz
    have h' : ‖z‖ ≤ M * ‖D z‖ := by
      simpa only [dist_zero_right,map_zero,ContinuousLinearMap.coe_coe] using hM.le_mul_dist z 0
    rw [mem_ball,dist_zero_right]
    exact h'.trans_lt ((mul_le_mul_of_nonneg_left (test _ h).le M.coe_nonneg).trans_lt hm)
  intro r hr y hy
  by_contra h
  obtain ⟨hp,hw⟩ := mul_ne_zero_iff.mp h
  have ht := test _ hp
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, inv_mul_lt_iff₀ hr,
    ← dist_eq_norm] at ht
  apply hy
  rw [mem_ball]
  refine (hb y hw).trans_lt ((mul_le_mul_of_nonneg_left ht.le B.coe_nonneg).trans_lt ?_)
  rw [mul_left_comm]
  exact mul_lt_mul_of_pos_left hb' hr

private theorem atPoint (hm : 1 ≤ m) (a : E m) (hf : Continuous f)
    (hd : DifferentiableAt ℝ f a) (hi : Injective (fderiv ℝ f a))
    {b : E m → ℝ} (hb : Integrable b (euclideanVolume m))
    (hl : Tendsto (fun s => ⨍ y in ball a s, ‖b y - b a‖ ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 0))
    (hh : ∀ y, b y ≠ 0 → dist y a ≤ B * dist (f y) (f a))
    {φ : E n → ℝ} (hp : Continuous φ) (hs : HasCompactSupport φ) :
    Tendsto (fun r : ℝ => (r ^ m)⁻¹ *
      ∫ y, φ (r⁻¹ • (f y - f a)) * b y ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 ((∫ z, φ (fderiv ℝ f a z) ∂euclideanVolume m) * b a)) := by
  obtain ⟨R,hR,hz,hy⟩ := boundedRange a hi hh hs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuous hp
  let g := fun (r : ℝ) y => φ (r⁻¹ • (f y - f a))
  have hg : ∀ r, Continuous (g r) := by intro r; unfold g; fun_prop
  have t := (replaceWeight hm a hb hl hR g (C := C) (fun _ _ => hC _)).add
    ((frozen a hf hd hp hC R).mul_const (b a))
  rw [zero_add,setIntegral_eq_integral_of_forall_compl_eq_zero hz] at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have h1 : IntegrableOn (g r) (ball a (r * R)) (euclideanVolume m) :=
    ((hg r).locallyIntegrable.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have h2 : IntegrableOn (fun y => g r y * b y) (ball a (r * R)) (euclideanVolume m) :=
    (hb.bdd_mul (hg r).aestronglyMeasurable (Eventually.of_forall fun _ => hC _)).integrableOn
  change _ + ((r ^ m)⁻¹ * ∫ y in ball a (r * R), g r y ∂euclideanVolume m) * b a =
    (r ^ m)⁻¹ * ∫ y, g r y * b y ∂euclideanVolume m
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hy r hr)]
  simp_rw [mul_sub]
  rw [integral_sub h2 (h1.mul_const _),integral_mul_const]
  ring

private theorem pullback (hf : LipschitzWith L f) (ha : NullMeasurableSet A (euclideanVolume m))
    (he : (((euclideanVolume m).restrict A).withDensity (columnJacobianAtENNReal f)).map f =
      (H m).restrict (f '' A))
    {w : E n → ℝ} (hw : Integrable w ((H m).restrict (f '' A))) :
    let b := A.indicator (fun y => (columnJacobianAtENNReal f y).toReal * w (f y))
    Integrable b (euclideanVolume m) ∧
    ∀ g : E n → ℝ, Continuous g →
      (∫ y in f '' A, g y * w y ∂H m) = ∫ y, g (f y) * b y ∂euclideanVolume m := by
  have hl : LocallyLipschitzOn univ f := fun _ _ => ⟨L,univ,univ_mem,hf.lipschitzOnWith⟩
  have hj := A056.Area.jac_meas isOpen_univ hl
  rw [Measure.restrict_univ] at hj
  have hm : AEMeasurable (columnJacobianAtENNReal f) ((euclideanVolume m).restrict A) :=
    hj.ennreal_ofReal.restrict
  have ht : ∀ᵐ x ∂(euclideanVolume m).restrict A, columnJacobianAtENNReal f x < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [← he] at hw
  constructor
  · apply (integrable_indicator_iff₀ ha).mpr
    exact (integrable_withDensity_iff_integrable_smul₀' hm ht).mp
      (hw.comp_measurable hf.continuous.measurable)
  intro g hg
  rw [← he, integral_map (f := fun y => g y * w y) hf.continuous.measurable.aemeasurable
    (hg.aestronglyMeasurable.mul hw.aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul₀ hm ht, ← integral_indicator₀ ha]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ A
  · simp only [indicator_of_mem hy,smul_eq_mul]
    ring
  simp [hy]

end Chart
open Chart

theorem chartBlowup : ChartBlowupSpec.chartBlowup := by
  intro m n hm hn K A f L B hc hf hd hb ha hs w hw
  obtain ⟨hi,hA⟩ := param hc hf hb ha hs
  refine ⟨hA,?_⟩
  have he := chartMap hm hn hf (fun x hx => hd x (ha hx)) (hi.mono ha) hA
  have hw' := hw.integrableOn_isCompact (hc.image hf.continuous)
  rw [IntegrableOn, Measure.restrict_restrict (hc.image hf.continuous).measurableSet,
    inter_eq_self_of_subset_right (image_mono ha)] at hw'
  let b := A.indicator (fun y => (columnJacobianAtENNReal f y).toReal * w (f y))
  obtain ⟨hbi,changeVar⟩ := pullback hf hA he hw'
  have hl := ae_tendsto_ball_average_norm_sub hbi.locallyIntegrable
  rw [ae_iff] at hl
  have hnul := H_image_eq_zero_of_lipschitzOnWith (hf.lipschitzOnWith (s := univ))
    (subset_univ _) hl
  rw [ae_restrict_iff'₀ hs,ae_iff]
  apply measure_mono_null _ hnul
  intro x hx
  by_contra hout
  apply hx
  rintro ⟨a,ha',rfl⟩
  refine ⟨a,ha',rfl,?_⟩
  intro φ hp hφ
  obtain ⟨hd',hi'⟩ := hd a (ha ha')
  have hl' : Tendsto (fun s => ⨍ y in ball a s, ‖b y - b a‖ ∂euclideanVolume m)
      (𝓝[>] 0) (𝓝 0) := by
    by_contra hbad
    exact hout ⟨a,hbad,rfl⟩
  have hh : ∀ y, b y ≠ 0 → dist y a ≤ B * dist (f y) (f a) := by
    intro y hy
    exact hb y (ha (by by_contra h; exact hy (indicator_of_notMem h _))) a (ha ha')
  have t := atPoint hm a hf.continuous hd' hi' hbi hl' hh hp hφ
  have hba : b a = columnJacobian (fderiv ℝ f a) * w (f a) := by
    unfold b
    rw [indicator_of_mem ha',columnJacobianAtENNReal,
      ENNReal.toReal_ofReal (columnJacobianAt_nonneg _ _), columnJacobianAt, ite_eq_left hd']
  rw [plane _ hp, show w (f a) * (columnJacobian (fderiv ℝ f a) *
      ∫ z, φ (fderiv ℝ f a z) ∂euclideanVolume m) =
      (∫ z, φ (fderiv ℝ f a z) ∂euclideanVolume m) * b a by rw [hba]; ring]
  apply t.congr'
  filter_upwards with r
  exact congrArg ((r ^ m)⁻¹ * ·)
    (changeVar (fun y => φ (r⁻¹ • (y - f a))) (by fun_prop)).symm

end A056
