import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ContinuousTime
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Escape
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.FiniteMeasure
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.VolumeContinuity
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.VolumeOrder
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.ContinuousTime

open SmoothManifolds.AtlasData
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.Relations Specs.Geo0702.Causal.TimeFunctions
open Specs.Geo0702.Causal.VolumeContinuity Specs.Geo0702.Causal.VolumeOrder
open Specs.Geo0702.Causal.ContinuousTime
open MeasureTheory Filter Set
open scoped Topology

open private continuousOn_of_compact_intervals from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Escape
open private positive_on_open from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.VolumeContinuity
open private isOpen_chronologicalPast isOpen_chronologicalFuture from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.VolumeOrder

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {c : ℝ → M} {I : Set ℝ}

private theorem reachable_along (hc : IsFutureCausalOnInterval X.timeOrientation c I)
    {a b : I} (hab : a ≤ b) : CausalReachable X (c a) (c b) :=
  ⟨a, b, c, hc.2 a b hab (hc.1.out a.property b.property), rfl, rfl⟩

private theorem future_inter_eq_empty (hX : GloballyHyperbolic X)
    (hc : IsInextendibleFutureCausal X c I) :
    (⋂ s : I, chronologicalFuture X (c s)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨a, ha⟩ := hc.1
  apply hc.2.2.1
  refine Escape.futureExtensionOfCompactTail X hX c I hc.2.1 a ha _ (hX.2 (c a) b) ?_
  intro s hs
  exact ⟨reachable_along hc.2.1 (a := ⟨a, ha⟩) (b := ⟨s, hs.1⟩) hs.2,
    Chronology.chronological_causal X (mem_iInter.mp hb ⟨s, hs.1⟩)⟩

private theorem past_inter_eq_empty (hX : GloballyHyperbolic X)
    (hc : IsInextendibleFutureCausal X c I) :
    (⋂ s : I, chronologicalPast X (c s)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro b hb
  obtain ⟨a, ha⟩ := hc.1
  apply hc.2.2.2
  refine Escape.pastExtensionOfCompactTail X hX c I hc.2.1 a ha _ (hX.2 b (c a)) ?_
  intro s hs
  exact ⟨Chronology.chronological_causal X (mem_iInter.mp hb ⟨s, hs.1⟩),
    reachable_along hc.2.1 (a := ⟨s, hs.1⟩) (b := ⟨a, ha⟩) hs.2⟩

theorem volumeEndBehavior : VolumeEndBehavior.{u} := by
  intro n M _ S X hX
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro μ _ hμ c I hc
  let : OrdConnected I := hc.2.1.1
  obtain ⟨a, ha⟩ := hc.1
  let a : I := ⟨a, ha⟩
  let F (s : I) := chronologicalFuture X (c s)
  let P (s : I) := chronologicalPast X (c s)
  have hF : Antitone F := fun _ _ h _ hz =>
    PushUp.causal_then_chronological X (reachable_along hc.2.1 h) hz
  have hP : Monotone P := fun _ _ h _ hz =>
    PushUp.chronological_then_causal X hz (reachable_along hc.2.1 h)
  have hFzero := tendsto_measure_iInter_atTop (μ := μ) (s := F)
    (fun s => (isOpen_chronologicalFuture X (c s)).measurableSet.nullMeasurableSet)
    hF ⟨a, measure_ne_top μ _⟩
  have hPzero := tendsto_measure_iInter_atBot (μ := μ) (s := P)
    (fun s => (isOpen_chronologicalPast X (c s)).measurableSet.nullMeasurableSet)
    hP ⟨a, measure_ne_top μ _⟩
  have hFi : (⋂ s, F s) = ∅ := future_inter_eq_empty hX hc
  have hPi : (⋂ s, P s) = ∅ := past_inter_eq_empty hX hc
  rw [hFi, measure_empty] at hFzero
  rw [hPi, measure_empty] at hPzero
  obtain ⟨hpos, _, _⟩ := VolumeContinuity.chronologicalVolumesContinuous X hX μ hμ
  refine ⟨?_, ?_, ⟨(μ (P a)).toReal, ?_, ?_⟩, ⟨(μ (F a)).toReal, ?_, ?_⟩⟩
  · simpa only [Function.comp_def, F, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hFzero
  · simpa only [Function.comp_def, P, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hPzero
  · exact ENNReal.toReal_pos (hpos (c a)).2.2.1.ne' (measure_ne_top μ _)
  · filter_upwards [eventually_ge_atTop a] with s hs
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hP hs))
  · exact ENNReal.toReal_pos (hpos (c a)).1.ne' (measure_ne_top μ _)
  · filter_upwards [eventually_le_atBot a] with s hs
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (hF hs))

theorem volumeCauchyTime : VolumeCauchyTime.{u} := by
  intro n M _ S X hX
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro μ _ hμ
  let : μ.IsOpenPosMeasure := ⟨fun U hU hn => (positive_on_open hμ hU hn).ne'⟩
  obtain ⟨hpos, hF, hP⟩ := VolumeContinuity.chronologicalVolumesContinuous X hX μ hμ
  let F (p : M) := (μ (chronologicalFuture X p)).toReal
  let P (p : M) := (μ (chronologicalPast X p)).toReal
  have hFp (p : M) : 0 < F p := ENNReal.toReal_pos (hpos p).1.ne' (hpos p).2.1.ne
  have hPp (p : M) : 0 < P p := ENNReal.toReal_pos (hpos p).2.2.1.ne' (hpos p).2.2.2.ne
  have ht : Continuous (logVolumeRatioValue X μ) :=
    (hP.div hF (fun p => (hFp p).ne')).log (fun p => (div_pos (hPp p) (hFp p)).ne')
  have hstrict : ∀ p q : M, CausalReachable X p q → p ≠ q →
      logVolumeRatioValue X μ p < logVolumeRatioValue X μ q :=
    fun _ _ hpq hpne => VolumeOrder.logVolumeRatioStrict X hX μ hpq hpne
  have hends (c : ℝ → M) (I : Set ℝ) (hc : IsInextendibleFutureCausal X c I) :
      Tendsto (fun s : I => logVolumeRatioValue X μ (c s)) atTop atTop ∧
      Tendsto (fun s : I => logVolumeRatioValue X μ (c s)) atBot atBot := by
    obtain ⟨hf, hp, ⟨L, hL, hlowP⟩, ⟨R, hR, hlowF⟩⟩ := volumeEndBehavior X hX μ hμ c I hc
    constructor
    · apply tendsto_atTop.mpr
      intro B
      have hsmall : ∀ᶠ s : I in atTop, F (c s) < L / Real.exp B :=
        hf.eventually (eventually_lt_nhds (div_pos hL (Real.exp_pos B)))
      filter_upwards [hsmall, hlowP] with s hs hPs
      apply le_of_lt
      change B < Real.log (P (c s) / F (c s))
      apply (Real.lt_log_iff_exp_lt (div_pos (hPp _) (hFp _))).2
      apply (lt_div_iff₀ (hFp _)).2
      exact (by simpa only [mul_comm] using (lt_div_iff₀ (Real.exp_pos B)).1 hs :
        Real.exp B * F (c s) < L).trans_le hPs
    · apply tendsto_atBot.mpr
      intro B
      have hsmall : ∀ᶠ s : I in atBot, P (c s) < Real.exp B * R :=
        hp.eventually (eventually_lt_nhds (mul_pos (Real.exp_pos B) hR))
      filter_upwards [hsmall, hlowF] with s hs hFs
      apply le_of_lt
      change Real.log (P (c s) / F (c s)) < B
      apply (Real.log_lt_iff_lt_exp (div_pos (hPp _) (hFp _))).2
      exact (div_lt_iff₀ (hFp _)).2 (hs.trans_le (mul_le_mul_of_nonneg_left hFs (Real.exp_pos B).le))
  refine ⟨⟨⟨ht, hstrict⟩, ?_⟩, hends⟩
  intro c I hc
  let : Nonempty I := hc.1.to_subtype
  let t := logVolumeRatioValue X μ
  have hcont : ContinuousOn (t ∘ c) I := by
    apply continuousOn_of_compact_intervals
    intro a ha b hb hab
    exact ht.comp_continuousOn (hc.2.1.2 a b hab (hc.2.1.1.out ha hb)).2.1.1
  obtain ⟨hup, hdown⟩ := hends c I hc
  apply eq_univ_of_forall
  intro B
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp hdown B).exists
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp hup B).exists
  exact hc.2.1.1.isPreconnected.intermediate_value a.property b.property hcont ⟨ha, hb⟩

section Density

open SmoothManifolds.ModelData SmoothManifolds.FrameData
open SmoothManifolds.MapData SmoothManifolds.TangentBundleData
open SmoothManifolds.MetricVolumeData SmoothManifolds.DensityIntegrationData
open SmoothManifolds.LocalIntegrationData SmoothManifolds.InteriorInverse
open SmoothManifolds.Flowout
open P202.MetricData P202.VolumeData
open scoped ENNReal ContDiff

private theorem smooth_chart_weight (K : FiberCoordinates S)
    (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
    {ρ : DensityField S} (hρ : IsSmoothDensity ρ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (coordinateDensity K e he ρ) (ambientChart e).target := by
  classical
  let E := ambientChart e
  intro x hx
  have hx' : (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) ∈ e.target := by
    simpa only [E, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage, SmoothManifolds.MaximalFlow.euclideanModelPoint] using hx
  let p : e.source := ⟨e.symm _, e.map_target hx'⟩
  let hne : Nonempty e.source := ⟨p⟩
  let d := e.subtypeRestr (s := ⟨e.source, e.open_source⟩) hne
  let D := ambientChart d
  have hd : d ∈ openSubsetAtlas S.smoothStructure.val e.source e.open_source :=
    ⟨hne, e, he, rfl⟩
  have ht : D.target = E.target := by
    simp only [D, E, ambient_euclidean_target]
    have hdtarget : d.target = e.target := by
      apply Subset.antisymm (e.subtypeRestr_target_subset hne)
      intro y hy
      let q : e.source := ⟨e.symm y, e.map_target hy⟩
      have h := e.map_subtype_source (s := ⟨e.source, e.open_source⟩) hne q.property
      change e (e.symm y) ∈ d.target at h
      rwa [e.right_inv hy] at h
    rw [SmoothManifolds.MaximalFlow.chartStateDomain, SmoothManifolds.MaximalFlow.chartStateDomain,
      hdtarget]
  have hxd : x ∈ D.target := by rwa [ht]
  have hDp : D.symm x = p := by
    apply Subtype.ext
    simp only [D, ambient_euclidean_symm]
    exact e.subtypeRestr_symm_apply hne (by simpa only [D, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage] using hxd)
  have hps : p ∈ d.source := by
    simp only [d, OpenPartialHomeomorph.subtypeRestr_source]
    exact p.property
  obtain ⟨W, hW, hxW, f, hf, heq⟩ := (hρ K e he p).2 d hd hps
  have hdx : (d p).val = x := by
    rw [← hDp]
    exact D.right_inv hxd
  rw [hdx] at hxW
  have hsymm : Tendsto D.symm (𝓝 x) (𝓝 p) := by
    rw [← hDp]
    exact (D.symm.continuousOn.continuousAt (D.open_target.mem_nhds hxd)).tendsto
  apply ContDiffAt.contDiffWithinAt
  apply ((hf x hxW).contDiffAt (hW.mem_nhds hxW)).congr_of_eventuallyEq
  filter_upwards [hsymm.eventually heq, D.open_target.mem_nhds hxd] with y hy hDy
  have hEy : y ∈ E.target := by rwa [← ht]
  have hy' : (⟨y, mem_univ y⟩ : ModelSpace n .euclidean) ∈ e.target := by
    simpa only [E, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage, SmoothManifolds.MaximalFlow.euclideanModelPoint] using hEy
  have hds : (D.symm y).val = e.symm (SmoothManifolds.MaximalFlow.euclideanModelPoint y) := by
    simp only [D, ambient_euclidean_symm]
    exact e.subtypeRestr_symm_apply hne (by simpa only [D, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage] using hDy)
  have hright : (d (D.symm y)).val = y := D.right_inv hDy
  have hy_eq : f y = densityCoefficient K e he (D.symm y) (ρ (D.symm y).val) :=
    (congrArg f hright).symm.trans hy
  change coordinateDensity K e he ρ y = f y
  simp only [coordinateDensity, extendModel, dite_eq_left (show y ∈ modelSet n .euclidean from mem_univ _),
    dite_eq_left hy']
  let q : e.source := ⟨e.symm _, e.map_target hy'⟩
  have hq : q = D.symm y := Subtype.ext hds.symm
  change (fun p : e.source => densityCoefficient K e he p (ρ p.val)) q = f y
  exact (congrArg (fun p : e.source => densityCoefficient K e he p (ρ p.val)) hq).trans hy_eq.symm

private theorem chart_density_of_weighted_volume
    [MeasurableSpace M] [BorelSpace M] (g : RiemannianMetric S) (w : M → ℝ)
    {μ : Measure M} (hw : ∀ p, 0 < w p)
    (hs : IsSmoothDensity (fun p => w p • density g p))
    (hp : IsPositiveDensity (fun p => w p • density g p))
    (hchart : ∀ (K : FiberCoordinates S) (e : ModelChart n .euclidean M)
      (he : e ∈ S.smoothStructure.val) (f : M → ℝ≥0∞),
        Measurable f → Function.support f ⊆ e.source →
        (∫⁻ p, f p ∂μ) =
          ∫⁻ x, chartLIntegrand g (fun p => ENNReal.ofReal (w p) * f p) K e he x) :
    HasSmoothPositiveDensity S μ := by
  classical
  intro e he
  let K := (tangentStructure S).fiberCoordinates
  let E := ambientChart e
  let ρ := coordinateDensity K e he (fun p => w p • density g p)
  have htarget : E.target = Subtype.val '' e.target := by
    rw [← E.image_source_eq_target, ← e.image_source_eq_target, image_image]
    simp only [E, ambient_euclidean_source]
    rfl
  have hout (x : Euclidean n) (hx : x ∉ E.target) : ρ x = 0 := by
    have hx' : (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) ∉ e.target := by
      simpa only [E, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage, SmoothManifolds.MaximalFlow.euclideanModelPoint] using hx
    simp only [ρ, coordinateDensity, extendModel, dite_eq_left (show x ∈ modelSet n .euclidean from mem_univ _),
      dite_eq_right hx']
  have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) ρ E.target := smooth_chart_weight K e he hs
  have hmeas : Measurable ρ := by
    have hm := hsmooth.continuousOn.measurable_piecewise
      (continuousOn_const (c := (0 : ℝ))) E.open_target.measurableSet
    convert hm using 1
    funext x
    by_cases hx : x ∈ E.target
    · simp [hx]
    · simp [hx, hout x hx]
  refine ⟨ρ, hmeas, htarget ▸ hsmooth, ?_, ?_⟩
  · intro x hx
    have hx' : (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) ∈ e.target := by
      rw [← htarget] at hx
      simpa only [E, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage, SmoothManifolds.MaximalFlow.euclideanModelPoint] using hx
    simp only [ρ, coordinateDensity, extendModel, dite_eq_left (show x ∈ modelSet n .euclidean from mem_univ _),
      dite_eq_left hx']
    exact hp _ _ (SmoothManifolds.MetricVolumeResults.coordinateVector_ne_zero K e he _)
  · intro A hA hAs
    let B := E '' A
    change μ A = ∫⁻ x in B, ENNReal.ofReal (ρ x)
    have hAs' : A ⊆ E.source := by simpa only [E, ambient_euclidean_source] using hAs
    have hB : MeasurableSet B := by
      change MeasurableSet (E '' A)
      rw [E.image_eq_target_inter_inv_preimage hAs']
      have hpre := (E.symm.continuousOn.domRestrict.measurable hA)
      change MeasurableSet (Subtype.val ⁻¹' (E.symm ⁻¹' A) : Set E.target) at hpre
      simpa only [Subtype.image_preimage_coe] using E.open_target.measurableSet.subtype_image hpre
    let f : M → ℝ≥0∞ := A.indicator 1
    have hf : Measurable f := measurable_const.indicator hA
    have hsup : Function.support f ⊆ e.source :=
      fun p hp => hAs (by_contra fun hn => hp (indicator_of_notMem hn _))
    rw [← lintegral_indicator_one hA, hchart K e he f hf hsup, ← lintegral_indicator hB]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ E.target
    · have hx' : (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) ∈ e.target := by
        simpa only [E, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage, SmoothManifolds.MaximalFlow.euclideanModelPoint] using hx
      have hmem : x ∈ B ↔ e.symm (SmoothManifolds.MaximalFlow.euclideanModelPoint x) ∈ A := by
        rw [show B = E.target ∩ E.symm ⁻¹' A from E.image_eq_target_inter_inv_preimage hAs']
        simp only [mem_inter_iff, hx, true_and, mem_preimage, E, ambient_euclidean_symm]
      change x ∈ B ↔ e.symm (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) ∈ A at hmem
      have hwformula := congrFun (Geo0702.Volume.chart_weight_formula g w K e he) x
      change ρ x = _ at hwformula
      simp only [chartIntegrand, extendModel, dite_eq_left (show x ∈ modelSet n .euclidean from mem_univ _),
        dite_eq_left hx'] at hwformula
      simp only [chartLIntegrand, dite_eq_left (show x ∈ modelSet n .euclidean from mem_univ _), dite_eq_left hx']
      by_cases h : x ∈ B
      · rw [indicator_of_mem h, hwformula]
        simp only [f, indicator_of_mem (hmem.mp h), Pi.one_apply, mul_one]
        exact (ENNReal.ofReal_mul (hw _).le).symm
      · rw [indicator_of_notMem h]
        simp only [f, indicator_of_notMem (mt hmem.mpr h), mul_zero, zero_mul]
    · have hx' : (⟨x, mem_univ x⟩ : ModelSpace n .euclidean) ∉ e.target := by
        simpa only [E, ambient_euclidean_target, SmoothManifolds.MaximalFlow.chartStateDomain,
      mem_preimage, SmoothManifolds.MaximalFlow.euclideanModelPoint] using hx
      have hn : x ∉ B := fun ⟨p, hp, hpx⟩ => hx (hpx ▸ E.map_source (hAs' hp))
      simp only [indicator_of_notMem hn, chartLIntegrand,
        dite_eq_left (show x ∈ modelSet n .euclidean from mem_univ _), dite_eq_right hx']

theorem existsVolumeCauchyTime : ExistsVolumeCauchyTime.{u} := by
  intro n M _ S X hX
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨μ, g, w, hfin, _, hw, _, hs, hp, hchart, _, _⟩ := exists_finiteSmoothMeasure S
  let : IsFiniteMeasure μ := ⟨hfin⟩
  have hμ := chart_density_of_weighted_volume g w hw hs hp hchart
  exact ⟨μ, inferInstance, hμ, (volumeCauchyTime X hX μ hμ).1⟩

end Density

end Geo0702.Causal.ContinuousTime
