import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaIntegration
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Variation.AreaData
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Volume

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000

noncomputable section
open scoped Topology Classical
open Filter Set MeasureTheory

namespace Geo0702.Variation.AreaIntegration

open SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.MetricVolumeData SmoothManifolds.MetricVolumeResults
open P202.MetricData P202.VolumeData P202.VolumeVariationData
open Geo0702.Variation.AreaData
open Specs.Geo0702.Variation.AreaIntegration


universe u
variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N} {F : M → N}

theorem smoothInducedMetrics : SmoothInducedMetrics.{u} := by
  intro n a b M N _ _ S T F V h
  have hg := sliceMetrics_induced V h
  refine ⟨hg, ?_⟩
  intro s hs p
  obtain ⟨c, hc, d, hd, hpc, _, U, f, hU, hpU, hf, heq⟩ :=
    V.variation.joint_smooth s hs p
  obtain ⟨W, G, hW, hpW, _, hG, hval⟩ :=
    P202.Geometry.VolumeFirstVariation.induced_gram_local_extension
      V.variation h (sliceMetric V h) hg c hc d hd U f hU hf heq s hs p hpc hpU
  exact ⟨c, hc, hpc, W, G, hW, hpW, hG, fun t ht q hq => hval t ht q.val q.property hq⟩

theorem densityRatioInCoordinates : DensityRatioInCoordinates.{u} := by
  intro n a b M N _ _ S T F V h s K c hc p
  change P202.Geometry.VolumeFirstVariation.densityRatio
    (sliceMetric V h 0) (density (sliceMetric V h s)) p.val = _
  rw [P202.Geometry.VolumeFirstVariation.densityRatio_coefficient _ _ K c hc p]
  exact congrArg₂ (· / ·) (metricDensity_coefficient _ K c hc p)
    (metricDensity_coefficient _ K c hc p)

private theorem ratio_self (V : SupportedVariation S T F) (h : RiemannianMetric T) (p : M) :
    P202.Geometry.VolumeFirstVariation.densityRatio
      (sliceMetric V h 0) (density (sliceMetric V h 0)) p = 1 := by
  let e : DensityLine S p ≃ₗ[ℝ] ℝ := densityEvaluationEquiv (fiberBasis S p)
  have hn : e (density (sliceMetric V h 0) p) ≠ 0 := by
    intro hz
    exact metricDensity_nonzero (libraryMetric (sliceMetric V h 0)) p
      (e.injective (hz.trans (map_zero e).symm))
  exact div_self hn

theorem affectedAreaIntegral : AffectedAreaIntegral.{u} := by
  intro n a b M N _ _ S T F V h
  letI := S.topologicalManifold.hausdorff
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let g₀ := sliceMetric V h 0
  let μ := Specs.Geo0702.Core.Volume.measureValue g₀
  letI : IsFiniteMeasureOnCompacts μ := ⟨fun K hK => (Geo0702.Volume.measure_regular g₀).2.1 K hK⟩
  filter_upwards [areaDensityDifference_compact V h] with s hs
  obtain ⟨δ, hδ⟩ := hs
  let q := P202.Geometry.VolumeFirstVariation.scalarRepresentative g₀ δ
  have hq : (q : M → ℝ) = fun p => densityRatio V h s p - 1 := by
    funext p
    change P202.Geometry.VolumeFirstVariation.densityRatio g₀ δ.field p = _
    rw [hδ]
    change P202.Geometry.VolumeFirstVariation.densityRatio g₀
      (density (sliceMetric V h s) - density g₀) p = _
    rw [P202.Geometry.VolumeFirstVariation.densityRatio_sub, ratio_self V h]
    rfl
  refine ⟨hq ▸ q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport, ?_⟩
  change affectedArea V h s = ∫ p, (densityRatio V h s p - 1) ∂μ
  rw [← hq]
  calc
    affectedArea V h s = densityIntegral S δ := affectedArea_eq_densityIntegral V h s δ hδ
    _ = P202.VolumeData.integral g₀ q :=
      P202.Geometry.VolumeFirstVariation.densityIntegral_scalarRepresentative g₀ δ
    _ = ∫ p, q p ∂μ := ((Geo0702.Volume.measure_regular g₀).2.2 q).symm

private def timePartial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  fderiv ℝ r z (1, 0)

private theorem timePartial_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (ℝ × E)} {r : ℝ × E → ℝ} (hW : IsOpen W)
    (hr : ContDiffOn ℝ (⊤ : ℕ∞) r W) : ContDiffOn ℝ (⊤ : ℕ∞) (timePartial r) W := by
  intro z hz
  exact (((hr.contDiffAt (hW.mem_nhds hz)).fderiv_right (m := (⊤ : ℕ∞))
    (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

private theorem timePartial_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ × E → ℝ} {s : ℝ} {x : E} (hr : DifferentiableAt ℝ r (s, x)) :
    HasDerivAt (fun t => r (t, x)) (timePartial r (s, x)) s :=
  hr.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s x))

private theorem ratio_second_time (V : SupportedVariation S T F) (h : RiemannianMetric T)
    (s : ℝ) (hs : s ∈ V.variation.domain) (p : M) :
    HasDerivAt (deriv (fun t => densityRatio V h t p))
      (deriv (deriv (fun t => densityRatio V h t p)) s) s ∧
    ContinuousAt (fun z : ℝ × M =>
      deriv (deriv (fun t => densityRatio V h t z.2)) z.1) (s, p) := by
  let Q := V.variation
  let g := sliceMetric V h
  obtain ⟨c, _, O, hO, hpO, hOc, W, r, hW, hpW, hr, hval⟩ :=
    P202.Geometry.VolumeFirstVariation.variation_densityRatio_local_extension
      Q h g (sliceMetrics_induced V h) (g 0) s hs p
  have hr' := timePartial_smooth hW hr
  have hr'' := timePartial_smooth hW hr'
  have h₁ (t : ℝ) (ht : t ∈ Q.domain) (q : M) (hq : q ∈ O)
      (hqW : (t, (c q).val) ∈ W) :
      deriv (fun u => densityRatio V h u q) t = timePartial r (t, (c q).val) :=
    (P202.Geometry.VolumeFirstVariation.densityRatio_hasDerivAt_of_local_extension
      Q g (g 0) c O W r hW hr hval t ht q hq hqW).deriv
  have h₂ (t : ℝ) (ht : t ∈ Q.domain) (q : M) (hq : q ∈ O)
      (hqW : (t, (c q).val) ∈ W) :
      HasDerivAt (deriv (fun u => densityRatio V h u q))
        (timePartial (timePartial r) (t, (c q).val)) t := by
    have hpath : ContinuousAt (fun u : ℝ => (u, (c q).val)) t :=
      continuousAt_id.prodMk continuousAt_const
    apply (timePartial_hasDerivAt
      ((hr'.contDiffAt (hW.mem_nhds hqW)).differentiableAt (by simp))).congr_of_eventuallyEq
    filter_upwards [Q.open_domain.mem_nhds ht, hpath.preimage_mem_nhds (hW.mem_nhds hqW)]
      with u hu huW
    exact h₁ u hu q hq huW
  have hc : ContinuousAt (fun z : ℝ × M => (z.1, (c z.2).val)) (s, p) :=
    continuousAt_fst.prodMk
      (continuous_subtype_val.continuousAt.comp ((c.continuousAt (hOc hpO)).comp continuousAt_snd))
  have hs₂ := h₂ s hs p hpO hpW
  refine ⟨hs₂.deriv.symm ▸ hs₂, ?_⟩
  have hcomp : ContinuousAt (fun z : ℝ × M => timePartial (timePartial r) (z.1, (c z.2).val))
      (s, p) :=
    ContinuousAt.comp (g := timePartial (timePartial r))
      (f := fun z : ℝ × M => (z.1, (c z.2).val))
      ((hr''.contDiffAt (hW.mem_nhds hpW)).continuousAt) hc
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (Q.open_domain.mem_nhds hs),
    continuousAt_snd.preimage_mem_nhds (hO.mem_nhds hpO),
    hc.preimage_mem_nhds (hW.mem_nhds hpW)] with z hz hzO hzW
  exact (h₂ z.1 hz z.2 hzO hzW).deriv

private theorem integrated_time_derivative {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (D : Set ℝ) (hD : IsOpen D) (K : Set X) (hK : IsCompact K)
    (f f' : ℝ → X → ℝ)
    (hf : ∀ t ∈ D, Continuous (f t))
    (hf' : ∀ t ∈ D, ∀ p : X, ContinuousAt (Function.uncurry f') (t, p))
    (hder : ∀ t ∈ D, ∀ p, HasDerivAt (fun s => f s p) (f' t p) t)
    (hzero : ∀ t ∈ D, ∀ p ∉ K, f t p = 0) :
    ∀ t ∈ D, Integrable (f' t) μ ∧
      HasDerivAt (fun s => ∫ p, f s p ∂μ) (∫ p, f' t p ∂μ) t := by
  intro t ht
  obtain ⟨ε, hε, hεD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds ht)
  have hclosed : Metric.closedBall t (ε / 2) ⊆ D :=
    (Metric.closedBall_subset_ball (show ε / 2 < ε by linarith)).trans hεD
  have hcont : ContinuousOn (Function.uncurry f') (Metric.closedBall t (ε / 2) ×ˢ K) :=
    fun z hz => (hf' z.1 (hclosed hz.1) z.2).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t (ε / 2)).prod hK).exists_bound_of_continuousOn hcont
  let B : X → ℝ := K.indicator (fun _ => max C 0)
  have hB : Integrable B μ :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hz' (s : ℝ) (hs : s ∈ D) (p : X) (hp : p ∉ K) : f' s p = 0 := by
    have heq : (fun u => f u p) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) :=
      (show ∀ᶠ u in 𝓝 s, u ∈ D from hD.mem_nhds hs).mono fun u hu => hzero u hu p hp
    exact ((hder s hs p).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const s 0)
  have hslice : Continuous (f' t) := continuous_iff_continuousAt.mpr fun p =>
    (hf' t ht p).comp (continuousAt_const.prodMk continuousAt_id)
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t (ε / 2)) (bound := B) (Metric.ball_mem_nhds t (by linarith))
    ((show ∀ᶠ s in 𝓝 t, s ∈ D from hD.mem_nhds ht).mono fun s hs => (hf s hs).aestronglyMeasurable)
    ((hf t ht).integrable_of_hasCompactSupport (HasCompactSupport.intro hK (hzero t ht)))
    hslice.aestronglyMeasurable ?_ hB ?_
  · apply ae_of_all
    intro p s hs
    by_cases hp : p ∈ K
    · simpa only [B, indicator_of_mem hp, Function.uncurry_apply_pair] using
        (hC (s, p) ⟨Metric.ball_subset_closedBall hs, hp⟩).trans (le_max_left C 0)
    · simp [B, hp, hz' s (hclosed (Metric.ball_subset_closedBall hs)) p hp]
  · exact ae_of_all _ fun p s hs => hder s (hclosed (Metric.ball_subset_closedBall hs)) p

theorem affectedAreaSecondDerivative : AffectedAreaSecondDerivative.{u} := by
  intro n a b M N _ _ S T F V h
  letI := S.topologicalManifold.hausdorff
  letI : MeasurableSpace M := borel M
  letI : BorelSpace M := ⟨rfl⟩
  let Q := V.variation
  let g := sliceMetric V h
  let μ := Specs.Geo0702.Core.Volume.measureValue (g 0)
  letI : IsFiniteMeasureOnCompacts μ :=
    ⟨fun K hK => (Geo0702.Volume.measure_regular (g 0)).2.1 K hK⟩
  let R := densityRatio V h
  let U : ℝ → M → ℝ := fun s p => R s p - 1
  let U₁ : ℝ → M → ℝ := fun s p => deriv (fun t => R t p) s
  let U₂ : ℝ → M → ℝ := fun s p => deriv (deriv (fun t => R t p)) s
  have hg := sliceMetrics_induced V h
  obtain ⟨K, hK, _, hfixed⟩ := V.fixed
  have hzero (s : ℝ) (hs : s ∈ Q.domain) (p : M) (hp : p ∉ K) : U s p = 0 := by
    have hd : density (g s) p = density (g 0) p := by
      apply P202.Geometry.VolumeFirstVariation.density_eq_of_pairing_eq
      intro v w
      rw [hg s hs p v w, hg 0 Q.zero_mem p v w]
      apply P202.Geometry.VolumeFirstVariation.pullback_pairing_congr (initialImmersion Q).smooth
        h _ _ ((Q.immersion s hs).isDifferential p) ((initialImmersion Q).isDifferential p)
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq
      exact (hfixed s hs q hq).trans (congrFun V.initial q).symm
    change P202.Geometry.VolumeFirstVariation.densityRatio (g 0) (density (g s)) p - 1 = 0
    unfold P202.Geometry.VolumeFirstVariation.densityRatio
    rw [hd]
    exact sub_eq_zero.mpr (ratio_self V h p)
  have hcont (s : ℝ) (hs : s ∈ Q.domain) : Continuous (U s) := by
    apply (continuous_iff_continuousAt.mpr _).sub continuous_const
    intro p
    exact (P202.Geometry.VolumeFirstVariation.variation_densityRatio_continuousAt
      Q h g hg (g 0) s hs p).comp (continuousAt_const.prodMk continuousAt_id)
  have hder (s : ℝ) (hs : s ∈ Q.domain) (p : M) :
      HasDerivAt (fun t => U t p) (U₁ s p) s := by
    exact (P202.Geometry.VolumeFirstVariation.variation_densityRatio_hasDerivAt
        Q h g hg (g 0) s hs p).sub_const 1
  have hcont₁ (s : ℝ) (hs : s ∈ Q.domain) (p : M) :
      ContinuousAt (Function.uncurry U₁) (s, p) :=
    P202.Geometry.VolumeFirstVariation.variation_densityRatio_deriv_continuousAt Q h g hg (g 0) s hs p
  have hzero₁ (s : ℝ) (hs : s ∈ Q.domain) (p : M) (hp : p ∉ K) : U₁ s p = 0 := by
    have heq : (fun t => U t p) =ᶠ[𝓝 s] (fun _ => (0 : ℝ)) :=
      (show ∀ᶠ t in 𝓝 s, t ∈ Q.domain from Q.open_domain.mem_nhds hs).mono fun t ht => hzero t ht p hp
    exact ((hder s hs p).congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const s 0)
  have hfirst :=
    integrated_time_derivative μ Q.domain Q.open_domain K hK U U₁ hcont hcont₁ hder hzero
  have hsecond := integrated_time_derivative μ Q.domain Q.open_domain K hK U₁ U₂
    (fun s hs => continuous_iff_continuousAt.mpr fun p =>
      (hcont₁ s hs p).comp (continuousAt_const.prodMk continuousAt_id))
    (fun s hs p => (ratio_second_time V h s hs p).2)
    (fun s hs p => (ratio_second_time V h s hs p).1) hzero₁
  have harea : affectedArea V h =ᶠ[𝓝 (0 : ℝ)] fun s => ∫ p, U s p ∂μ :=
    (affectedAreaIntegral V h).mono fun _ hs => hs.2
  filter_upwards [Q.open_domain.mem_nhds Q.zero_mem, harea.eventually_nhds] with s hs heq
  refine ⟨(hfirst s hs).1, (hsecond s hs).1,
    (hfirst s hs).2.congr_of_eventuallyEq heq, ?_⟩
  apply (hsecond s hs).2.congr_of_eventuallyEq
  have heq' : affectedArea V h =ᶠ[𝓝 s] fun t => ∫ p, U t p ∂μ := heq
  filter_upwards [heq'.deriv, Q.open_domain.mem_nhds hs] with t ht htD
  exact ht.trans (hfirst t htD).2.deriv

end Geo0702.Variation.AreaIntegration
