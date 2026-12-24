import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Weyl
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Topology

noncomputable section

namespace YeChenII.Weyl

open DiskSpec QcSpec MollifySpec

open private local_iterPartial_formula partial_reflection partial_algebraMap
  translate_kernel_test kernel_smooth from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private theorem interior_open (U : Set ℂ) (r : radius) :
    IsOpen (MollifySpec.interior U r) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨s, hrs, hs⟩
  refine ⟨(s - r.val) / 2, by linarith, ?_⟩
  intro w hw
  rw [mem_ball] at hw
  refine ⟨(s + r.val) / 2, by linarith, ?_⟩
  intro y hy
  apply hs
  rw [mem_closedBall] at hy ⊢
  linarith [dist_triangle y w z]

private theorem partial_integrable {U : Set ℂ} {u : ℂ → ℂ} {r : radius} {z : ℂ}
    (hu : LocallyIntegrableOn u U planeArea) (hz : z ∈ MollifySpec.interior U r) (e : ℂ) :
    IntegrableOn (fun w => ↑(planePartial (𝕜 := ℝ) e (kernel r) (z-w)) * u w) U planeArea := by
  obtain ⟨s, hrs, hs⟩ := hz
  let K := closedBall z s
  have hK : IsCompact K := isCompact_closedBall _ _
  have hf : Continuous (fun w : ℂ => (↑(planePartial (𝕜 := ℝ) e (kernel r) (z-w)) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((((kernel_smooth r).continuous_fderiv (by simp)).clm_apply continuous_const).comp
        (continuous_const.sub continuous_id))
  have hb : ∃ C, ∀ w ∈ K, ‖(↑(planePartial (𝕜 := ℝ) e (kernel r) (z-w)) : ℂ)‖ ≤ C :=
    hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨C, hC⟩ := hb
  have hInt := hu.integrableOn_compact_subset hs hK
  have hMul : IntegrableOn (fun w => ↑(planePartial (𝕜 := ℝ) e (kernel r) (z-w)) * u w) K planeArea :=
    hInt.bdd_mul hf.aestronglyMeasurable (ae_restrict_mem hK.measurableSet |>.mono hC)
  change Integrable _ (planeArea.restrict K) at hMul
  rw [← Measure.restrict_restrict_of_subset (show K ⊆ U from hs)] at hMul
  apply (integrable_indicator_iff hK.measurableSet).2 hMul |>.congr
  apply Eventually.of_forall
  intro w
  by_cases hw : w ∈ K
  · simp [indicator_of_mem hw]
  · have hzero : planePartial e (kernel r) (z-w) = 0 := by
      apply notMem_support.mp
      intro hn
      have hb := (Mollify.kernel_properties r).2.2.2.1
        (tsupport_fderiv_apply_subset ℝ e (subset_tsupport _ hn))
      apply hw
      have hb' : ‖w-z‖ ≤ r.val := by simpa [mem_closedBall, dist_eq_norm, norm_sub_rev w z] using hb
      exact (show dist w z ≤ s by rw [dist_eq_norm]; exact hb'.trans hrs.le)
    simp [indicator_of_notMem hw, hzero]

private theorem mollified_holomorphic {U : Set ℂ} {u : ℂ → ℂ}
    (h : HasWeakDbar U u 0) (r : radius) :
    HolomorphicOn (MollifySpec.interior U r) (localized U r u) := by
  obtain ⟨hU, hu, _, hweak⟩ := h
  have ho := interior_open U r
  refine ⟨ho, fun z hz => ?_⟩
  apply differentiableAt_complex_iff_differentiableAt_real.mpr
  refine ⟨((Mollify.smooth_locally_integrable hU hu r).differentiableOn (by simp)).differentiableAt
    (ho.mem_nhds hz), ?_⟩
  obtain ⟨φ, hφU, hφ⟩ := translate_kernel_test (𝕜 := ℂ) hz
  have hw := hweak φ hφU
  have hs : ContDiff ℝ ∞ (fun w => kernel r (z-w)) :=
    (kernel_smooth r).comp (contDiff_const.sub contDiff_id)
  simp only [planeTestPairing, Pi.zero_apply, zero_mul, integral_zero, zero_eq_neg] at hw
  simp only [planeDbar, wirtingerBar, hφ, partial_algebraMap hs,
    partial_reflection (kernel_smooth r)] at hw
  let A : ℂ → ℂ := fun w => ↑(planePartial (𝕜 := ℝ) 1 (kernel r) (z-w)) * u w
  let B : ℂ → ℂ := fun w => ↑(planePartial (𝕜 := ℝ) Complex.I (kernel r) (z-w)) * u w
  have hA : IntegrableOn A U planeArea := partial_integrable hu hz 1
  have hB : IntegrableOn B U planeArea := partial_integrable hu hz Complex.I
  have hv : (∫ w in U, -(2 : ℂ)⁻¹ * (A w + Complex.I * B w) ∂planeArea) = 0 := by
    rw [← hw]
    apply integral_congr_ae
    exact Eventually.of_forall fun w => by
      simp [A, B, div_eq_mul_inv]
      ring
  rw [integral_const_mul, integral_add hA (hB.const_mul _), integral_const_mul] at hv
  have he : (∫ w in U, A w ∂planeArea) + Complex.I * (∫ w in U, B w ∂planeArea) = 0 :=
    (mul_eq_zero.mp hv).resolve_left (by norm_num)
  change planePartial Complex.I (localized U r u) z =
    Complex.I * planePartial 1 (localized U r u) z
  change iterPartial [Complex.I] (localized U r u) z =
    Complex.I * iterPartial [1] (localized U r u) z
  rw [local_iterPartial_formula hU.measurableSet hu hz, local_iterPartial_formula hU.measurableSet hu hz]
  simp only [iterPartial, Complex.real_smul]
  change (∫ w in U, B w ∂planeArea) = Complex.I * (∫ w in U, A w ∂planeArea)
  calc
    _ = -(Complex.I * (Complex.I * (∫ w in U, B w ∂planeArea))) := by
      rw [← mul_assoc, Complex.I_mul_I]; simp
    _ = _ := by rw [← mul_neg, (eq_neg_of_add_eq_zero_left he).symm]


private theorem polar_add (a : ℂ) (p : ℝ × ℝ) :
    a + Complex.polarCoord.symm p = circleMap a p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]
  simp

private theorem integral_ball_polar {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hf : ContinuousOn f (closedBall a R)) :
    (∫ w in ball a R, f w) =
      ∫ s in Ioo 0 R, s • ∫ θ in -Real.pi..Real.pi, f (circleMap a s θ) := by
  let g : ℝ × ℝ → ℂ := fun p => p.1 • f (a + Complex.polarCoord.symm p)
  have hrect : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆
      Icc 0 R ×ˢ Icc (-Real.pi) Real.pi := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hg : IntegrableOn g (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) := by
    apply IntegrableOn.mono_set _ hrect
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply continuous_fst.continuousOn.smul
    have hc : Continuous (fun p : ℝ × ℝ => a + Complex.polarCoord.symm p) := by
      rw [show (fun p : ℝ × ℝ => a + Complex.polarCoord.symm p) =
        fun p => a + p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I) by
          funext p; rw [Complex.polarCoord_symm_apply]]
      fun_prop
    apply hf.comp hc.continuousOn
    intro p hp
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm,
      abs_of_nonneg hp.1.1]
    exact hp.1.2
  have ht := (measurePreserving_add_right (volume : Measure ℂ) a).integral_comp
    (Homeomorph.addRight a).measurableEmbedding ((ball a R).indicator f)
  rw [← integral_indicator measurableSet_ball, ← ht, ← Complex.integral_comp_polarCoord_symm]
  have hgEq : (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (ball a R).indicator f (Complex.polarCoord.symm p + a)) =
      ∫ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, g p := by
    have hi : (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) ∩
        (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi) =
        Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi :=
      inter_eq_right.mpr (prod_mono Ioo_subset_Ioi_self subset_rfl)
    have hind := setIntegral_indicator (μ := volume)
      (s := Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) (f := g)
      (measurableSet_Ioo.prod measurableSet_Ioo :
        MeasurableSet (Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi))
    rw [hi] at hind
    rw [← hind]
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hm : Complex.polarCoord.symm p + a ∈ ball a R ↔ p.1 < R := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_right, Complex.norm_polarCoord_symm,
        abs_of_pos hp.1]
    dsimp only
    by_cases h : p.1 < R
    · rw [indicator_of_mem (hm.mpr h), indicator_of_mem (show
        p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from ⟨⟨hp.1, h⟩, hp.2⟩)]
      simp only [g, add_comm a]
    · rw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem (show
        p ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi from fun hp' => h hp'.1.2), smul_zero]
  change (∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    p.1 • (ball a R).indicator f (Complex.polarCoord.symm p + a)) = _
  rw [hgEq, Measure.volume_eq_prod, setIntegral_prod g hg]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s _
  simp only [g, polar_add, integral_smul, intervalIntegral.integral_of_le
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
  rw [integral_Ioc_eq_integral_Ioo' (by simp)]

private theorem interval_circle_mean {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hR : 0 < R) (hf : ∀ w ∈ closedBall a R, DifferentiableAt ℂ f w) :
    (∫ θ in -Real.pi..Real.pi, f (circleMap a R θ)) = (2 * Real.pi) • f a := by
  have hc : Real.circleAverage f a R = f a :=
    circleAverage_of_differentiable_on_off_countable Set.countable_empty
      (by simpa [abs_of_pos hR] using (show ContinuousOn f (closedBall a R) from
        fun w hw => (hf w hw).continuousAt.continuousWithinAt))
      (fun w hw => hf w (ball_subset_closedBall (by simpa [abs_of_pos hR] using hw.1)))
  rw [Real.circleAverage_eq_integral_add (-Real.pi),
    intervalIntegral.integral_comp_add_right (fun θ => f (circleMap a R θ))] at hc
  rw [zero_add, show 2 * Real.pi + -Real.pi = Real.pi by ring] at hc
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  rw [← hc, smul_inv_smul₀ hp]

private theorem integral_ball_mean {f : ℂ → ℂ} {a : ℂ} {R : ℝ}
    (hf : ∀ w ∈ closedBall a R, DifferentiableAt ℂ f w) :
    (∫ w in ball a R, f w) = volume.real (ball a R) • f a := by
  rw [← setIntegral_const]
  rw [integral_ball_polar (fun w hw => (hf w hw).continuousAt.continuousWithinAt),
    integral_ball_polar continuousOn_const]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [interval_circle_mean hs.1 (fun w hw => hf w (closedBall_subset_closedBall hs.2.le hw)),
    intervalIntegral.integral_const]
  congr 1
  ring_nf


open private eventually_small from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Mollify

private instance : NeBot SmallRadii := by
  apply Filter.comap_neBot
  intro s hs
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨⟨δ / 2, by positivity⟩, hsub ?_⟩
  rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

private instance : SmallRadii.IsCountablyGenerated := by
  unfold SmallRadii
  infer_instance

private theorem ball_volume (x : ℂ) (δ : ℝ) :
    (volume : Measure ℂ).real (ball x δ) = (volume : Measure ℂ).real (ball 0 δ) := by
  have h := (measurePreserving_add_right (volume : Measure ℂ) x).measure_preimage
    (measurableSet_ball : MeasurableSet (ball x δ)).nullMeasurableSet
  have he : (fun w : ℂ => w + x) ⁻¹' ball x δ = ball 0 δ := by
    ext w
    simp [mem_ball, dist_eq_norm]
  rw [he] at h
  exact congrArg ENNReal.toReal h.symm

/-- Local L¹ convergence controls the uniform error through disk averages. -/
private theorem local_uniform {U : Set ℂ} {u : ℂ → ℂ}
    (h : HasWeakDbar U u 0) {x : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hK : closedBall x (2 * δ) ⊆ U) :
    TendstoUniformlyOn (fun r => localized U r u)
      (fun y => ((volume : Measure ℂ).real (ball 0 δ))⁻¹ • ∫ w in ball y δ, u w ∂planeArea)
      SmallRadii (ball x (δ / 2)) := by
  let K := closedBall x (3 * δ / 2)
  let m := (volume : Measure ℂ).real (ball 0 δ)
  have hm : 0 < m := ENNReal.toReal_pos (measure_ball_pos volume 0 hδ).ne' measure_ball_lt_top.ne
  have hkU : K ⊆ U := (closedBall_subset_closedBall (by linarith)).trans hK
  have hi := h.2.1.integrableOn_compact_subset hkU (isCompact_closedBall _ _)
  have hLp := Mollify.tendsto_local_lp (𝕜 := ℂ) (p := 1) (by simp) (by simp) h.1
    (fun L hL hLU => memLp_one_iff_integrable.mpr (h.2.1.integrableOn_compact_subset hLU hL))
    K (isCompact_closedBall _ _) hkU
  have hsmall : ∀ᶠ r in SmallRadii, K ⊆ MollifySpec.interior U r := by
    filter_upwards [eventually_small (half_pos hδ)] with r hr z hz
    refine ⟨δ / 2, hr, ?_⟩
    intro w hw
    apply hK
    rw [mem_closedBall] at hw hz ⊢
    linarith [dist_triangle w z x]
  have hbound : Tendsto
      (fun r => m⁻¹ * (eLpNorm (localized U r u - u) 1 (planeArea.restrict K)).toReal)
      SmallRadii (𝓝 0) := by
    simpa using ((ENNReal.continuousAt_toReal (by norm_num : (0 : ℝ≥0∞) ≠ (⊤ : ℝ≥0∞))).tendsto.comp
      hLp).const_mul m⁻¹
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hsmall, hbound.eventually (gt_mem_nhds hε)] with r hr he y hy
  have hyK : closedBall y δ ⊆ K := by
    intro w hw
    rw [mem_closedBall] at hw
    rw [mem_ball] at hy
    exact mem_closedBall.mpr (by linarith [dist_triangle w y x])
  have hbK := ball_subset_closedBall.trans hyK
  have hmr := mollified_holomorphic h r
  have hcont : ContinuousOn (localized U r u) K := fun z hz =>
    (hmr.2 z (hr hz)).continuousAt.continuousWithinAt
  have hri : IntegrableOn (localized U r u) K planeArea :=
    ContinuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall x (3 * δ / 2)) hcont
  have hmean := integral_ball_mean (fun w hw => hmr.2 w (hr (hyK hw)))
  rw [ball_volume] at hmean
  have hf : localized U r u y = m⁻¹ • ∫ w in ball y δ, localized U r u w ∂planeArea := by
    rw [show planeArea = volume from rfl, hmean, inv_smul_smul₀ hm.ne']
  rw [dist_comm, dist_eq_norm, hf, ← smul_sub,
    ← integral_sub (hri.mono_set hbK) (hi.mono_set hbK), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hm)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hm.le)) ?_
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hm.le)) he
  have hiDiff := hri.sub hi
  rw [eLpNorm_one_eq_lintegral_enorm hiDiff.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_enorm hiDiff.aestronglyMeasurable]
  exact setIntegral_mono_set hiDiff.norm (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall hbK)

private theorem uniform_in_measure {f : radius → ℂ → ℂ} {v : ℂ → ℂ} {V : Set ℂ}
    (hV : MeasurableSet V) (h : TendstoUniformlyOn f v SmallRadii V) :
    TendstoInMeasure (planeArea.restrict V) f SmallRadii v := by
  apply (tendstoInMeasure_iff_dist).mpr
  intro ε hε
  have he := Metric.tendstoUniformlyOn_iff.mp h ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with r hr
  rw [Measure.restrict_apply₀' hV.nullMeasurableSet]
  have hempty : {z | ε ≤ dist (f r z) (v z)} ∩ V = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    intro z hz
    exact (not_le.mpr (by simpa [dist_comm] using hr z hz.2)) hz.1
  rw [hempty, measure_empty]

theorem holomorphic_representative : WeylSpec.holomorphic_representative := by
  intro U u h
  let v (z : ℂ) := limUnder SmallRadii (fun r => localized U r u z)
  have hlocal (x : ℂ) (hx : x ∈ U) :
      ∃ V : Set ℂ, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ HolomorphicOn V v ∧
        v =ᵐ[planeArea.restrict V] u := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (h.1.mem_nhds hx)
    let δ := ρ / 3
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hK : closedBall x (2 * δ) ⊆ U := by
      apply Subset.trans _ hball
      apply closedBall_subset_ball
      dsimp [δ]
      linarith
    let V := ball x (δ / 2)
    have hVK : V ⊆ closedBall x (2 * δ) :=
      ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
    have hUV := local_uniform h hδ hK
    have ht : TendstoUniformlyOn (fun r => localized U r u) v SmallRadii V :=
      hUV.congr_right (fun y hy => (hUV.tendsto_at hy).limUnder_eq.symm)
    have hdiff : ∀ᶠ r in SmallRadii, DifferentiableOn ℂ (localized U r u) V := by
      filter_upwards [eventually_small hδ] with r hr y hy
      apply DifferentiableAt.differentiableWithinAt
      apply (mollified_holomorphic h r).2 y
      refine ⟨δ, hr, ?_⟩
      intro w hw
      apply hK
      rw [mem_closedBall] at hw ⊢
      have hy' := mem_ball.mp hy
      linarith [dist_triangle w y x]
    have hd := ht.tendstoLocallyUniformlyOn.differentiableOn hdiff isOpen_ball
    have hlp := Mollify.tendsto_local_lp (𝕜 := ℂ) (p := 1) (by simp) (by simp) h.1
      (fun L hL hLU => memLp_one_iff_integrable.mpr (h.2.1.integrableOn_compact_subset hLU hL))
      _ (isCompact_closedBall x (2 * δ)) hK
    have hmeas : TendstoInMeasure (planeArea.restrict V)
        (fun r => localized U r u) SmallRadii u := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlp
        (Eventually.of_forall fun _ => zero_le)
      exact Eventually.of_forall fun _ => eLpNorm_mono_measure _
        (Measure.restrict_mono_set _ hVK)
    exact ⟨V, isOpen_ball, mem_ball_self (half_pos hδ), hVK.trans hK,
      ⟨isOpen_ball, fun y hy => hd.differentiableAt (isOpen_ball.mem_nhds hy)⟩,
      tendstoInMeasure_ae_unique (uniform_in_measure measurableSet_ball ht) hmeas⟩
  have hv : HolomorphicOn U v := ⟨h.1, fun x hx => by
    obtain ⟨V, _, hxV, _, hhol, _⟩ := hlocal x hx
    exact hhol.2 x hxV⟩
  have hae : v =ᵐ[planeArea.restrict U] u := by
    choose! V hVo hxV hVU hVhol hVae using hlocal
    obtain ⟨t, htU, htc, hcover⟩ :=
      TopologicalSpace.countable_cover_nhdsWithin
        (fun x hx => mem_nhdsWithin_of_mem_nhds ((hVo x hx).mem_nhds (hxV x hx)))
    have he : U = ⋃ x ∈ t, V x := hcover.antisymm (iUnion₂_subset fun x hx => hVU x (htU hx))
    rw [he, ae_eq_restrict_biUnion_iff V htc]
    exact fun x hx => hVae x (htU hx)
  refine ⟨v, hv, hae, fun w hw hwu => ?_⟩
  exact Measure.eqOn_open_of_ae_eq (μ := volume) (hwu.trans hae.symm) h.1
    (fun x hx => (hw.2 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hv.2 x hx).continuousAt.continuousWithinAt)

theorem holomorphic_of_continuous : WeylSpec.holomorphic_of_continuous := by
  intro U u h hu
  obtain ⟨v, hv, hvae, _⟩ := holomorphic_representative h
  have he := Measure.eqOn_open_of_ae_eq (μ := volume) hvae h.1
    (fun x hx => (hv.2 x hx).continuousAt.continuousWithinAt) hu
  exact ⟨h.1, fun x hx => (hv.2 x hx).congr_of_eventuallyEq
    (Filter.EventuallyEq.symm (Filter.Eventually.mono (h.1.mem_nhds hx) he))⟩

end YeChenII.Weyl
