import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ArcLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.EndpointCriterion
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Substitution
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.ArcLength

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.CurveData P202.CompleteExponentialData
open P202.Geometry.SmoothMetrics (tangentNorm_nonneg tangentNorm_zero tangentNorm_eq_zero_iff)
open P202.Geometry.PiecewiseCurves (speed_congr_of_eventuallyEq velocity_const hasVelocityAt_const)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.ArcLength
open Specs.Geo0702.Causal.EndpointCriterion
open Geo0702.Causal.EndpointCriterion
open Set MeasureTheory Filter
open scoped Topology ENNReal

local notation "lorentzianSpeed" => Specs.Geo0702.Causal.Conventions.lorentzianSpeed
local notation "lorentzianLength" => Specs.Geo0702.Causal.Conventions.lorentzianLength

open private lengthDistance_metric from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AuxiliaryLength
open private log_self from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.EndpointCriterion
open private zero_closed from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
open private locallyLipschitz_mono speed_reparam lorentzianSpeed_reparam
  lorentzianSpeed_congr affine_qmp locallyLipschitz_const
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {h : RiemannianMetric S} {c d : ℝ → M} {a b : ℝ}

private theorem speed_nonnegative (h : RiemannianMetric S) (c : ℝ → M) (t : ℝ) :
    0 ≤ speed h c t :=
  tangentNorm_nonneg h _ _

private theorem accumulated_sub (hi : IntervalIntegrable (speed h c) volume a b)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
    accumulatedLength h c a v - accumulatedLength h c a u = ∫ t in u..v, speed h c t := by
  have restrictIntegral {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) :
      IntervalIntegrable (speed h c) volume x y := by
    apply hi.mono_set
    rw [uIcc_of_le hxy, uIcc_of_le (hu.1.trans hu.2)]
    exact Icc_subset_Icc hx hy
  have he := intervalIntegral.integral_add_adjacent_intervals
    (restrictIntegral le_rfl hu.2 hu.1) (restrictIntegral hu.1 hv.2 huv)
  unfold accumulatedLength
  linarith

private theorem accumulated_ac (hi : IntervalIntegrable (speed h c) volume a b) :
    AbsolutelyContinuousOnInterval (accumulatedLength h c a) a b :=
  hi.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)

private theorem accumulated_hasDerivAt (hab : a ≤ b)
    (hi : IntervalIntegrable (speed h c) volume a b) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (accumulatedLength h c a) (speed h c t) t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht ht'
  exact ht (by simpa only [uIcc_of_le hab] using ht') a (by simp)

private theorem clock_image {s : ℝ → ℝ} (hs : ContinuousOn s (Icc a b))
    (hm : MonotoneOn s (Icc a b)) {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
    s '' Icc u v = Icc (s u) (s v) := by
  have hsub := Icc_subset_Icc hu hv
  have hm' := hm.mono hsub
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨hm' (left_mem_Icc.mpr huv) hx hx.1, hm' hx (right_mem_Icc.mpr huv) hx.2⟩
  · exact intermediate_value_Icc huv (hs.mono hsub)

theorem length_factorization : LengthFactorization.{u} := by
  classical
  intro n M inst S X h c a b hc
  let : ConnectedSpace M := X.connected
  let s := accumulatedLength h c a
  have hab := hc.1
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab
  have hb : b ∈ Icc a b := right_mem_Icc.mpr hab
  have hsa : s a = 0 := intervalIntegral.integral_same
  have hi := (speeds_intervalIntegrable hab hc.2.1).1 h
  have hs : ContinuousOn s (Icc a b) := by
    simpa only [uIcc_of_le hab] using (accumulated_ac hi).continuousOn
  have hm : MonotoneOn s (Icc a b) := by
    intro u hu v hv huv
    apply sub_nonneg.mp
    rw [accumulated_sub hi hu hv huv]
    exact intervalIntegral.integral_nonneg huv (fun t _ => speed_nonnegative h c t)
  have hsb : 0 ≤ s b := hsa ▸ hm ha hb hab
  obtain ⟨D, _, hD⟩ := lengthDistance_metric h
  have hbound : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      @dist M D.toDist (c u) (c v) ≤ |s u - s v| := by
    have hord (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v) :
        @dist M D.toDist (c u) (c v) ≤ |s u - s v| := by
      rw [hD, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hm hu hv huv)),
        accumulated_sub hi hu hv huv]
      exact distance_le_integral_speed h hc.2.1 u hu v hv huv
    intro u hu v hv
    rcases le_total u v with huv | hvu
    · exact hord u v hu hv huv
    · let := D
      rw [dist_comm, abs_sub_comm]
      exact hord v u hv hu hvu
  have him : s '' Icc a b = Icc 0 (s b) := by
    simpa only [hsa] using clock_image hs hm le_rfl le_rfl hab
  have hlift (σ : ℝ) (hσ : σ ∈ Icc 0 (s b)) : ∃ t ∈ Icc a b, s t = σ := by
    rwa [← him] at hσ
  let d : ℝ → M := fun σ => if hσ : σ ∈ Icc 0 (s b) then c (hlift σ hσ).choose else c a
  have hd (σ : ℝ) (hσ : σ ∈ Icc 0 (s b)) :
      ∃ t ∈ Icc a b, s t = σ ∧ d σ = c t := by
    refine ⟨(hlift σ hσ).choose, (hlift σ hσ).choose_spec.1,
      (hlift σ hσ).choose_spec.2, ?_⟩
    simp only [d, dite_eq_left hσ]
  have hfactor : EqOn c (d ∘ s) (Icc a b) := by
    intro t ht
    have hst : s t ∈ Icc 0 (s b) := him ▸ mem_image_of_mem s ht
    obtain ⟨r, hr, hrs, hdr⟩ := hd (s t) hst
    have hz := hbound t ht r hr
    rw [hrs, sub_self, abs_zero] at hz
    let := D
    exact (dist_le_zero.mp hz).trans hdr.symm
  refine ⟨d, hsb, hs, hm, hfactor, ?_, ?_⟩
  · intro u hu v hv huv
    have himuv := clock_image hs hm hu.1 hv.2 huv
    refine ⟨himuv, ?_⟩
    rw [← himuv, image_image]
    exact (hfactor.mono (Icc_subset_Icc hu.1 hv.2)).image_eq
  · intro σ hσ τ hτ
    obtain ⟨u, hu, hsu, hdu⟩ := hd σ hσ
    obtain ⟨v, hv, hsv, hdv⟩ := hd τ hτ
    rw [hdu, hdv, ← hD, ← hsu, ← hsv]
    exact hbound u hu v hv

private theorem factor_is_causal (hc : IsFutureCausalOn X.timeOrientation c a b)
    (hf : FactorsThroughLength h c d a b) :
    IsFutureCausalOn X.timeOrientation d 0 (accumulatedLength h c a b) := by
  let : ConnectedSpace M := X.connected
  let s := accumulatedLength h c a
  obtain ⟨hsb, hs, hm, he, him, hd⟩ := hf
  have hab := hc.1
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have hsa : accumulatedLength h c a a = 0 := intervalIntegral.integral_same
  have himage : s '' Icc a b = Icc 0 (s b) := by
    simpa only [hsa] using (him a ha b hb hab).1
  have hc' : IsFutureCausalOnInterval X.timeOrientation c (Icc a b) := by
    refine ⟨inferInstance, fun u v huv hsub => ?_⟩
    exact causal_restrict hc (hsub (left_mem_Icc.mpr huv)).1 huv
      (hsub (right_mem_Icc.mpr huv)).2
  have hloc := (endpoint_criterion X c (Icc a b) hc'.1 hc.2.1).mp hc'
  have hLip := (charts_iff_distance_lipschitz h d 0 (s b)).mpr
    ⟨1, zero_le_one, fun u hu v hv => by simpa only [one_mul] using hd u hu v hv⟩
  have hord : OrdConnected (Icc 0 (s b)) := inferInstance
  refine ((endpoint_criterion X d _ hord hLip).mpr ?_).2 0 (s b) hsb Subset.rfl
  intro σ hσ
  obtain ⟨t, ht, rfl⟩ := himage ▸ hσ
  obtain ⟨W, hW, C, F, U, N, hC, hmap, _⟩ := hloc t ht
  have htU := hmap (show t ∈ Icc a b ∩ W from ⟨ht, mem_of_mem_nhds hW⟩)
  have hdtU : d (s t) ∈ U := by
    rw [← (show c t = d (s t) from he ht)]
    exact htU
  have hst : s t ∈ Icc 0 (s b) := himage ▸ mem_image_of_mem s ht
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    ((hLip.1 (s t) hst).preimage_mem_nhdsWithin (N.isOpen.mem_nhds hdtU))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨Metric.ball (s t) ε, Metric.ball_mem_nhds _ hε, C, F, U, N, hC,
    fun _ hx => hsub ⟨hball hx.2, hx.1⟩, ?_⟩
  intro x hx y hy hxy
  by_cases heq : x = y
  · subst y
    rw [log_self N (hsub ⟨hball hx.2, hx.1⟩)]
    exact zero_closed X.timeOrientation (d x)
  obtain ⟨p, hp, hp'⟩ := himage ▸ hx.1
  obtain ⟨q, hq, hq'⟩ := himage ▸ hy.1
  have hpq : p ≤ q := le_of_not_gt fun hqp => (hxy.lt_of_ne heq).not_ge
    (hp' ▸ hq' ▸ hm hq hp hqp.le)
  have hmap' : MapsTo c (Icc p q) U := by
    intro r hr
    have hs' : s r ∈ Icc x y := by
      rw [← hp', ← hq', ← (him p hp q hq hpq).1]
      exact mem_image_of_mem s hr
    rw [he (Icc_subset_Icc hp.1 hq.2 hr)]
    exact hsub ⟨hball ((convex_ball (s t) ε).ordConnected.out hx.2 hy.2 hs'),
      hord.out hx.1 hy.1 hs'⟩
  have hpval : c p = d x := (he hp).trans (congrArg d hp')
  have hqval : c q = d y := (he hq).trans (congrArg d hq')
  rw [← hpval, ← hqval]
  exact closedFutureLog_of_causal X N hC c _ hc' p q hpq (Icc_subset_Icc hp.1 hq.2) hmap'

/-- A null exceptional set for the lifted speed only matters where the
derivative of the clock is positive. -/
private theorem length_transfer
    (hc : LocallyLipschitzInChartsOn S c (Icc a b)) (hab : a ≤ b)
    (hf : FactorsThroughLength h c d a b)
    {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
    (f : (ℝ → M) → ℝ → ℝ)
    (hn : ∀ e t, 0 ≤ f e t)
    (hz : ∀ {t}, velocity S c t = 0 → f c t = 0)
    (hcongr : ∀ {t e}, HasVelocityAt S c t (velocity S c t) →
      c =ᶠ[𝓝 t] e → f c t = f e t)
    (hchain : ∀ {t φ m}, HasVelocityAt S d (φ t) (velocity S d (φ t)) →
      HasDerivAt φ m t → f (d ∘ φ) t = |m| * f d (φ t))
    (hi : IntervalIntegrable (f c) volume u v)
    (hj : IntervalIntegrable (f d) volume (accumulatedLength h c a u)
      (accumulatedLength h c a v))
    (hd : LocallyLipschitzInChartsOn S d
      (Icc (accumulatedLength h c a u) (accumulatedLength h c a v))) :
    (∫ t in (accumulatedLength h c a u)..(accumulatedLength h c a v), f d t) =
      ∫ t in u..v, f c t := by
  let s := accumulatedLength h c a
  obtain ⟨_, hscont, hsmono, he, _, _⟩ := hf
  have hsuv : s u ≤ s v := hsmono hu hv huv
  have hsac := accumulated_ac ((speeds_intervalIntegrable hab hc).1 h)
  have hi' : Integrable (f c) (volume.restrict (Icc u v)) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hi.1
  have hj' : Integrable (f d) (volume.restrict (Icc (s u) (s v))) := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hj.1
  let F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (hj'.aemeasurable.mk (f d) t)
  have hF : Measurable F := hj'.aemeasurable.measurable_mk.ennreal_ofReal
  have hFa : F =ᵐ[volume.restrict (Icc (s u) (s v))] (fun t => ENNReal.ofReal (f d t)) :=
    hj'.aemeasurable.ae_eq_mk.symm.mono fun _ ht => congrArg ENNReal.ofReal ht
  have hda : ∀ᵐ t ∂volume.restrict (Icc (s u) (s v)),
      HasVelocityAt S d t (velocity S d t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (velocity_ae hd).mono fun _ ht => ht.1
  let ρ := (volume.restrict (Icc u v)).withDensity (fun t => ENNReal.ofReal (deriv s t))
  have hmap : Measure.map s ρ = volume.restrict (Icc (s u) (s v)) :=
    Substitution.mapDerivMeasure s a b u v hu.1 huv hv.2 hsac hsmono
  have hsm : AEMeasurable s ρ :=
    ((hscont.mono (Icc_subset_Icc hu.1 hv.2)).aemeasurable measurableSet_Icc).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hweighted : ∀ᵐ t ∂ρ,
      HasVelocityAt S d (s t) (velocity S d (s t)) ∧ F (s t) = ENNReal.ofReal (f d (s t)) := by
    apply ae_of_ae_map (p := fun r => HasVelocityAt S d r (velocity S d r) ∧
      F r = ENNReal.ofReal (f d r)) hsm
    rw [hmap]
    exact hda.and hFa
  have hweight : ∀ᵐ t ∂volume.restrict (Icc u v), ENNReal.ofReal (deriv s t) ≠ 0 →
      HasVelocityAt S d (s t) (velocity S d (s t)) ∧ F (s t) = ENNReal.ofReal (f d (s t)) :=
    (ae_withDensity_iff (measurable_deriv s).ennreal_ofReal).mp hweighted
  have hsa : ∀ᵐ t ∂volume.restrict (Icc u v), HasDerivAt s (speed h c t) t :=
    ae_mono (Measure.restrict_mono (Icc_subset_Icc hu.1 hv.2) le_rfl)
      (accumulated_hasDerivAt hab ((speeds_intervalIntegrable hab hc).1 h))
  have hca : ∀ᵐ t ∂volume.restrict (Icc u v), HasVelocityAt S c t (velocity S c t) := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact (velocity_ae (locallyLipschitz_mono hc
      (Icc_subset_Icc hu.1 hv.2))).mono fun _ ht => ht.1
  have hmem : ∀ᵐ t ∂volume.restrict (Icc u v), t ∈ Ioo u v := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have heq : ∀ᵐ t ∂volume.restrict (Icc u v),
      ENNReal.ofReal (f c t) = F (s t) * ENNReal.ofReal (deriv s t) := by
    filter_upwards [hsa, hca, hweight, hmem] with t hst hct hwt ht
    by_cases hzero : speed h c t = 0
    · have hvel : velocity S c t = 0 := (tangentNorm_eq_zero_iff h _ _).mp hzero
      simp [hz hvel, hst.deriv, hzero]
    · have hpos := lt_of_le_of_ne (speed_nonnegative h c t) (Ne.symm hzero)
      obtain ⟨hdt, hFt⟩ := hwt (by simpa only [hst.deriv] using
        (ENNReal.ofReal_pos.mpr hpos).ne')
      have he' : c =ᶠ[𝓝 t] d ∘ s :=
        (show ∀ᶠ r in 𝓝 t, r ∈ Icc a b from
          Icc_mem_nhds (hu.1.trans_lt ht.1) (ht.2.trans_le hv.2)).mono fun _ hr => he hr
      rw [hcongr hct he', hchain (φ := s) (t := t) hdt hst, abs_of_nonneg hpos.le,
        ENNReal.ofReal_mul hpos.le, hFt, hst.deriv, mul_comm]
  have hint {x y : ℝ} {g : ℝ → ℝ} (hxy : x ≤ y)
      (hgi : Integrable g (volume.restrict (Icc x y))) (hgn : ∀ t, 0 ≤ g t) :
      ENNReal.ofReal (∫ t in x..y, g t) = ∫⁻ t in Icc x y, ENNReal.ofReal (g t) := by
    rw [intervalIntegral.integral_of_le hxy, ← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgn)
  have hiPos : 0 ≤ ∫ t in u..v, f c t := intervalIntegral.integral_nonneg huv (fun t _ => hn c t)
  have hjPos : 0 ≤ ∫ t in (s u)..(s v), f d t :=
    intervalIntegral.integral_nonneg hsuv (fun t _ => hn d t)
  apply (ENNReal.ofReal_eq_ofReal_iff hjPos hiPos).mp
  rw [hint hsuv hj' (hn d), hint huv hi' (hn c), lintegral_congr_ae heq,
    Substitution.lintegralCompMulDeriv s a b u v hu.1 huv hv.2 hsac hsmono F hF]
  exact lintegral_congr_ae hFa.symm

theorem arc_length_reparametrization : ArcLengthReparametrization.{u} := by
  intro n M inst S X h c a b hc
  let : ConnectedSpace M := X.connected
  let s := accumulatedLength h c a
  obtain ⟨d, hf⟩ := length_factorization X h c a b hc
  have hd := factor_is_causal hc hf
  have hab := hc.1
  have hsa : accumulatedLength h c a a = 0 := intervalIntegral.integral_same
  have hends : ∀ t ∈ Icc a b, s t ∈ Icc 0 (s b) := by
    intro t ht
    have hm := hf.2.2.1
    exact ⟨hsa ▸ hm (left_mem_Icc.mpr hab) ht ht.1, hm ht (right_mem_Icc.mpr hab) ht.2⟩
  have hlengths : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      lorentzianLength X.metric.toPseudoMetric d (s u) (s v) =
        lorentzianLength X.metric.toPseudoMetric c u v ∧
      (∫ t in (s u)..(s v), speed h d t) = ∫ t in u..v, speed h c t := by
    intro u hu v hv huv
    have hsuv : s u ≤ s v := hf.2.2.1 hu hv huv
    have huvc := causal_restrict hc hu.1 huv hv.2
    have huvd := causal_restrict hd (hends u hu).1 hsuv (hends v hv).2
    have hi := speeds_intervalIntegrable huv huvc.2.1
    have hj := speeds_intervalIntegrable hsuv huvd.2.1
    constructor
    · exact length_transfer hc.2.1 hab hf hu hv huv (lorentzianSpeed X.metric.toPseudoMetric)
        (fun _ _ => Real.sqrt_nonneg _) (fun hz => by simp [Specs.Geo0702.Causal.Conventions.lorentzianSpeed, hz])
        (lorentzianSpeed_congr (g := X.metric)) (lorentzianSpeed_reparam (g := X.metric))
        (hi.2 X.metric) (hj.2 X.metric) huvd.2.1
    · exact length_transfer hc.2.1 hab hf hu hv huv (speed h) (speed_nonnegative h)
        (fun hz => by simp [speed, hz]) (speed_congr_of_eventuallyEq h) (speed_reparam h)
        (hi.1 h) (hj.1 h) huvd.2.1
  refine ⟨d, hf, hd, hlengths, ?_, ?_⟩
  · intro hnc
    refine lt_of_le_of_ne hf.1 (fun hzero => hnc ?_)
    intro t ht
    have hs0 : s t = 0 := le_antisymm (hzero ▸ (hends t ht).2) (hends t ht).1
    have het : c t = d (s t) := hf.2.2.2.1 ht
    have hea : c a = d (accumulatedLength h c a a) := hf.2.2.2.1 (left_mem_Icc.mpr hab)
    exact het.trans ((congrArg d (hs0.trans hsa.symm)).trans hea.symm)
  intro hpos
  have hbound : ∀ᵐ t ∂volume.restrict (Ioo 0 (s b)), speed h d t ≤ 1 := by
    filter_upwards [hd.2.2, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    obtain ⟨hcont, e, he, hp, hder⟩ := ht.1
    exact speed_le_distance_lipschitz h d hpos 1 zero_le_one
      (fun u hu v hv => by simpa only [one_mul] using hf.2.2.2.2.2 u hu v hv) t
      (Ioo_subset_Icc_self hmem) _ ⟨hcont.continuousWithinAt, e, he, hp, hder.hasDerivWithinAt⟩
  have hi := (speeds_intervalIntegrable hd.1 hd.2.1).1 h
  have hi' : Integrable (speed h d) (volume.restrict (Ioo 0 (s b))) := by
    rw [restrict_Ioo_eq_restrict_Ioc]
    exact hi.1
  have hone : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo 0 (s b))) :=
    integrable_const _
  apply (integral_eq_iff_of_ae_le hi' hone hbound).mp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpos.le, integral_const,
    measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hpos.le)]
  have he := (hlengths a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab).2
  change (∫ t in (accumulatedLength h c a a)..(s b), speed h d t) = s b at he
  simpa only [hsa, smul_eq_mul, mul_one, sub_zero] using he


theorem constant_speed_reparametrization : ConstantSpeedReparametrization.{u} := by
  intro n M inst S X h c a b hc
  let s := accumulatedLength h c a
  let L := s b
  obtain ⟨d, hf, hd, hlengths, _, hspeed⟩ := arc_length_reparametrization X h c a b hc
  obtain ⟨hn, _, _, he, him, hLip⟩ := hf
  have ha := left_mem_Icc.mpr hc.1
  have hb := right_mem_Icc.mpr hc.1
  have hsa : accumulatedLength h c a a = 0 := intervalIntegral.integral_same
  have h0 : d 0 = c a := by simpa only [Function.comp_apply, hsa] using (he ha).symm
  have h1 : d L = c b := (he hb).symm
  have himage : c '' Icc a b = d '' Icc 0 L := by simpa only [hsa] using (him a ha b hb hc.1).2
  have hlength : lorentzianLength X.metric.toPseudoMetric d 0 L =
      lorentzianLength X.metric.toPseudoMetric c a b := by
    simpa only [hsa] using (hlengths a ha b hb hc.1).1
  let φ : ℝ → ℝ := fun t => L * t + 0
  have hφ : Monotone φ := by
    intro x y hxy
    simpa only [φ, add_zero] using mul_le_mul_of_nonneg_left hxy hn
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = L := by simp [φ]
  have hφimage : φ '' Icc 0 1 = Icc 0 L := by
    have hcont : Continuous φ := (continuous_const.mul continuous_id).add continuous_const
    simpa only [hφ0, hφ1] using clock_image hcont.continuousOn (hφ.monotoneOn _)
      (le_refl (0 : ℝ)) (le_refl (1 : ℝ)) zero_le_one
  change 0 ≤ L at hn
  have hconst (hzero : L = 0) : d ∘ φ = fun _ => d 0 := by
    funext t
    simp [φ, hzero]
  refine ⟨d ∘ φ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hn.eq_or_lt with hzero | hpos
    · have heq := hconst hzero.symm
      rw [heq]
      refine ⟨zero_le_one, locallyLipschitz_const _ _, ?_⟩
      refine Eventually.of_forall fun t => ?_
      rw [velocity_const]
      exact ⟨hasVelocityAt_const (d 0) t, zero_closed X.timeOrientation (d 0)⟩
    · have hc' : IsFutureCausalOn X.timeOrientation d (L * 0 + 0) (L * 1 + 0) := by
        simpa only [mul_zero, mul_one, add_zero] using hd
      exact (causal_affine zero_le_one hpos hc').1
  · simpa only [Function.comp_apply, hφ0] using h0
  · simpa only [Function.comp_apply, hφ1] using h1
  · calc
      (d ∘ φ) '' Icc 0 1 = d '' (φ '' Icc 0 1) := (image_image d φ _).symm
      _ = c '' Icc a b := by rw [hφimage, himage]
  · rcases hn.eq_or_lt with hzero | hpos
    · have heq := hconst hzero.symm
      rw [heq, ← hlength, ← hzero]
      simp [Specs.Geo0702.Causal.Conventions.lorentzianLength,
        Specs.Geo0702.Causal.Conventions.lorentzianSpeed]
    · have hc' : IsFutureCausalOn X.timeOrientation d (L * 0 + 0) (L * 1 + 0) := by
        simpa only [mul_zero, mul_one, add_zero] using hd
      have h' := (causal_affine zero_le_one hpos hc').2.1
      exact (by simpa only [φ, Function.comp_def, mul_zero, mul_one, add_zero] using h' :
        lorentzianLength X.metric.toPseudoMetric (d ∘ φ) 0 1 =
          lorentzianLength X.metric.toPseudoMetric d 0 L).trans hlength
  · rcases hn.eq_or_lt with hzero | hpos
    · have heq := hconst hzero.symm
      refine Eventually.of_forall fun t => ?_
      change speed h (d ∘ φ) t = L
      rw [heq, ← hzero]
      simp [speed]
    have hmaps : MapsTo φ (Ioo 0 1) (Ioo 0 L) := by
      intro t ht
      exact ⟨by simpa [φ] using mul_pos hpos ht.1,
        by simpa [φ] using mul_lt_mul_of_pos_left ht.2 hpos⟩
    have hae := ((affine_qmp hpos.ne' 0).restrict hmaps).ae (hd.2.2.and (hspeed hpos))
    filter_upwards [hae] with t ht
    have hder : HasDerivAt φ L t := by
      simpa [φ] using ((hasDerivAt_id t).const_mul L).add_const 0
    rw [speed_reparam (φ := φ) (t := t) h ht.1.1 hder, abs_of_pos hpos, ht.2, mul_one]
  · intro u hu v hv
    have hmu : φ u ∈ Icc 0 L := hφimage ▸ mem_image_of_mem φ hu
    have hmv : φ v ∈ Icc 0 L := hφimage ▸ mem_image_of_mem φ hv
    calc
      lengthDistance h (d (φ u)) (d (φ v)) ≤ |φ u - φ v| := hLip _ hmu _ hmv
      _ = L * |u - v| := by
        rw [show φ u - φ v = L * (u - v) by dsimp [φ]; ring, abs_mul, abs_of_nonneg hn]

end Geo0702.Causal.ArcLength
