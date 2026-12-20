import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.AffineGluing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcLength
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalMaximum
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GeodesicCriticalityCorners
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.AffineGluing

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.MetricData P202.CurveData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.ArcLength
open Specs.Geo0702.Causal.NormalData Specs.Geo0702.Causal.AffineGluing
open P202.Geometry.PiecewiseCurves (speed_congr_of_eventuallyEq velocity_const velocity_eq)
open Set Filter MeasureTheory
open scoped Topology ENNReal

open private integral_congr_Ioo speed_reparam lorentzianSpeed_reparam lorentzianSpeed_congr closedFuture_smul
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules
open private speed_nonnegative accumulated_ac factor_is_causal from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcLength
open private segment_in_interval geodesic_velocity geodesic_closed closed_energy_nonpos
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {h : RiemannianMetric S} {C : Connection (tangentBundle S)}
  {d c : ℝ → M} {a b L l r : ℝ}

private theorem lengthRepresentatives_eq (hab : a ≤ b)
    (hc : FactorsThroughLength h c d a b) {e : ℝ → M}
    (he : FactorsThroughLength h c e a b) :
    EqOn d e (Icc 0 (accumulatedLength h c a b)) := by
  have ha := left_mem_Icc.mpr hab
  have hb := right_mem_Icc.mpr hab
  have himage := (hc.2.2.2.2.1 a ha b hb hab).1
  rw [show accumulatedLength h c a a = 0 from intervalIntegral.integral_same] at himage
  intro t ht
  obtain ⟨s, hs, rfl⟩ := show t ∈ accumulatedLength h c a '' Icc a b from himage ▸ ht
  exact (hc.2.2.2.1 hs).symm.trans (he.2.2.2.1 hs)

private theorem arclength_eq_interval (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ L)
    (hunit : ∀ᵐ t ∂volume.restrict (Ioo 0 L), speed h d t = 1) :
    (∫ t in l..r, speed h d t) = r - l := by
  calc
    (∫ t in l..r, speed h d t) = ∫ _ : ℝ in l..r, (1 : ℝ) :=
      integral_congr_Ioo hlr (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo hl hr) le_rfl) hunit)
    _ = r - l := by simp

/-- A positive unit-speed subarc attaining the local bound has distinct
endpoints and admits the radial affine parametrization from the equality case. -/
private theorem unitSpeed_radial (hC : IsLeviCivita X.metric.toPseudoMetric C)
    (hd : IsFutureCausalOn X.timeOrientation d 0 L)
    (hunit : ∀ᵐ t ∂volume.restrict (Ioo 0 L), speed h d t = 1)
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ L)
    {U : Set M} {F : CurveFamily (Phase S)} (N : ConvexNormalNeighborhood C F U)
    (hchart : IsInTimeChart X.timeOrientation h U)
    (hdU : MapsTo d (Icc l r) U)
    (hmax : lorentzianLength X.metric.toPseudoMetric d l r =
      Real.sqrt (-Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy N X.metric.toPseudoMetric (d l) (d r))) :
    ∃ ρ : ℝ → ℝ, AbsolutelyContinuousOnInterval ρ l r ∧
      MonotoneOn ρ (Icc l r) ∧ ρ l = 0 ∧ ρ r = 1 ∧
      EqOn d ((fun t => (F.curve ⟨d l, N.log (d l) (d r)⟩ t).1) ∘ ρ) (Icc l r) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (F.curve ⟨d l, N.log (d l) (d r)⟩ t).2 ∈ X.timeOrientation.futureCausal
          (F.curve ⟨d l, N.log (d l) (d r)⟩ t).1) := by
  have hlocal := Geo0702.Causal.causal_restrict hd hl hlr.le hr
  let p : U := ⟨d l, hdU (left_mem_Icc.mpr hlr.le)⟩
  let q : U := ⟨d r, hdU (right_mem_Icc.mpr hlr.le)⟩
  have hconn : IsFutureCausalOn X.timeOrientation d l r ∧ MapsTo d (Icc l r) U ∧
      d l = p.val ∧ d r = q.val := ⟨hlocal, hdU, rfl, rfl⟩
  obtain ⟨hreaches, _, hrigid⟩ := LocalMaximum.local_maximum N X.timeOrientation hC h hchart p q
  have hne : p.val ≠ q.val := by
    intro hpq
    have hconstant := (hrigid d l r hconn).1 hpq
    have hzero : (∫ t in l..r, speed h d t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := l) (b := r) (E := ℝ)]
      apply integral_congr_Ioo hlr.le
      filter_upwards [hlocal.2.2, ae_restrict_mem measurableSet_Ioo] with t ht htr
      have hev : d =ᶠ[𝓝 t] fun _ => p.val :=
        (show ∀ᶠ u in 𝓝 t, u ∈ Icc l r from Icc_mem_nhds htr.1 htr.2).mono fun _ hs => hconstant _ hs
      rw [speed_congr_of_eventuallyEq h ht.1 hev, speed, velocity_const,
        P202.Geometry.SmoothMetrics.tangentNorm_zero]
    rw [arclength_eq_interval hl hlr.le hr hunit] at hzero
    exact hlr.ne (sub_eq_zero.mp hzero).symm
  obtain ⟨ρ, hρac, hρmon, hρl, hρr, hρeq⟩ :=
    ((hrigid d l r hconn).2 hne).2.1.mp hmax
  let w : Phase S := ⟨p.val, N.log p q⟩
  have hw : w.2 ∈ X.timeOrientation.closedFuture w.1 := hreaches.mp ⟨d, l, r, hconn⟩
  have hI := segment_in_interval N p q
  have hg := (N.maximalFamily w).2.2.1
  refine ⟨ρ, hρac, hρmon, hρl, hρr, hρeq, fun t ht => ⟨?_, ?_⟩⟩
  · exact geodesic_closed N X.timeOrientation hw hC (hI ht)
  · intro ht0
    have he := AffineGeodesics.zero_velocity C (F.interval w) (F.curve w) hg t (hI ht) ht0
    have h0 := he (hI (show (0 : ℝ) ∈ Icc 0 1 from by norm_num))
    have h1 := he (hI (show (1 : ℝ) ∈ Icc 0 1 from by norm_num))
    exact hne ((N.segment p p.property q q.property).1.symm.trans
      ((congrArg Sigma.fst h0).trans ((congrArg Sigma.fst h1).symm.trans
        (N.segment p p.property q q.property).2.1)))

open P202.CriticalityData
open P202.Geometry.GeodesicCriticalityCorners
  (arcParameter_smooth_germ inverse_smooth_germ geodesic_velocity_smoothFieldAlongOn
    smooth_field_norm_germ)

private theorem radialSpeed_contDiff {F : CurveFamily (Phase S)} (hF : IsMaximalFamily S C F)
    (w : Phase S)
    (hne : ∀ t ∈ (F.interval w).carrier, (F.curve w t).2 ≠ 0)
    {t : ℝ} (ht : t ∈ (F.interval w).carrier) :
    ContDiffAt ℝ (⊤ : ℕ∞) (speed h (fun s => (F.curve w s).1)) t := by
  have hq := (hF w).2.2.1
  have hsmooth := geodesic_velocity_smoothFieldAlongOn C (F.interval w) (F.curve w)
    hq (J := (F.interval w).carrier) Subset.rfl
  have hpos (s : ℝ) (hs : s ∈ (F.interval w).carrier) :
      0 < tangentNorm h (F.curve w s).1 (F.curve w s).2 :=
    lt_of_le_of_ne (P202.Geometry.SmoothMetrics.tangentNorm_nonneg h _ _)
      (Ne.symm (fun hz => hne s hs ((P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff h _ _).mp hz)))
  obtain ⟨germ, hgerm, _, heq⟩ := smooth_field_norm_germ h hsmooth hpos ht
  have hnear := (F.interval w).isOpen.mem_nhds ht
  rw [nhdsWithin_eq_nhds.mpr hnear] at heq
  apply hgerm.congr_of_eventuallyEq
  filter_upwards [heq, hnear] with s hs hsI
  change tangentNorm h (F.curve w s).1 (velocity S (fun r => (F.curve w r).1) s) = germ s
  rw [velocity_eq (geodesic_velocity hq hsI)]
  exact hs

/-- The integral clock of the radial geodesic recovers the original
arclength on every prefix. The chain rule applies even on plateaus
because the radial velocity exists through both ends of its segment. -/
private theorem radialClock_eq {γ : ℝ → M} {ρ : ℝ → ℝ}
    (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ L)
    (hd : IsFutureCausalOn X.timeOrientation d 0 L)
    (hunit : ∀ᵐ t ∂volume.restrict (Ioo 0 L), speed h d t = 1)
    (hρ : AbsolutelyContinuousOnInterval ρ l r) (hmon : MonotoneOn ρ (Icc l r))
    (h0 : ρ l = 0) (h1 : ρ r = 1) (heq : EqOn d (γ ∘ ρ) (Icc l r))
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasVelocityAt S γ t (velocity S γ t))
    {H : ℝ → ℝ} (hH : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H (speed h γ t) t)
    (hHc : ContinuousOn (speed h γ) (Icc 0 1)) (hH0 : H 0 = 0) :
    ∀ s ∈ Icc l r, H (ρ s) = s - l := by
  have hmap : MapsTo ρ (Icc l r) (Icc 0 1) :=
    fun t ht => ⟨h0 ▸ hmon (left_mem_Icc.mpr hlr.le) ht ht.1,
      h1 ▸ hmon ht (right_mem_Icc.mpr hlr.le) ht.2⟩
  have hH1 : ContDiffOn ℝ 1 H (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
      ⟨
        fun t ht => (hH t ht).differentiableAt.differentiableWithinAt, by
          apply hHc.congr
          intro t ht
          exact (hH t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)⟩
  obtain ⟨K, hLip⟩ := hH1.exists_lipschitzOnWith (by decide) (convex_uIcc (𝕜 := ℝ) 0 1) isCompact_uIcc
  have hAc : AbsolutelyContinuousOnInterval (H ∘ ρ) l r :=
    hLip.comp_absolutelyContinuousOnInterval
      (by simpa only [uIcc_of_le hlr.le, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hmap) hρ
  have hDiff : ∀ᵐ t ∂volume.restrict (Ioo l r), DifferentiableAt ℝ ρ t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hρ.ae_differentiableAt] with t ht htr
    exact ht (by simpa only [uIcc_of_le hlr.le] using Ioo_subset_Icc_self htr)
  have hcausal := Geo0702.Causal.causal_restrict hd hl hlr.le hr
  have hDeriv : ∀ᵐ t ∂volume.restrict (Ioo l r), deriv (H ∘ ρ) t = speed h d t := by
    filter_upwards [hDiff, hcausal.2.2, ae_restrict_mem measurableSet_Ioo] with t ht hv htr
    have hti := Ioo_subset_Icc_self htr
    have hhρ := ht.hasDerivAt
    have hp := (hH (ρ t) (hmap hti)).comp t hhρ
    have hmono : 0 ≤ deriv ρ t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds htr.1 htr.2)]
      exact hmon.derivWithin_nonneg
    have htrace : d =ᶠ[𝓝 t] γ ∘ ρ :=
      (show ∀ᶠ u in 𝓝 t, u ∈ Icc l r from Icc_mem_nhds htr.1 htr.2).mono fun _ hu => heq hu
    rw [hp.deriv, speed_congr_of_eventuallyEq h hv.1 htrace,
      speed_reparam h (hγ (ρ t) (hmap hti)) hhρ, abs_of_nonneg hmono, mul_comm]
  intro s hs
  have hAc' : AbsolutelyContinuousOnInterval (H ∘ ρ) l s :=
    hAc.mono (by
      rw [uIcc_of_le hs.1, uIcc_of_le hlr.le]
      exact Icc_subset_Icc le_rfl hs.2)
  have hI := integral_congr_Ioo hs.1
    (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl hs.2) le_rfl) hDeriv)
  rw [hAc'.integral_deriv_eq_sub, arclength_eq_interval hl hs.1 (hs.2.trans hr) hunit] at hI
  simpa only [Function.comp_apply, h0, hH0, sub_zero] using hI

/-- Unit arclength puts each maximizing subarc on a smooth, positively
parametrized affine geodesic germ. At a compact endpoint the agreement
is relative and the clock germ itself is defined on an open neighborhood. -/
private theorem local_affine_germs (hC : IsLeviCivita X.metric.toPseudoMetric C)
    (hd : IsFutureCausalOn X.timeOrientation d 0 L)
    (hunit : ∀ᵐ t ∂volume.restrict (Ioo 0 L), speed h d t = 1)
    (hmax : LocallyMaximizesRadialLength X h C d L) :
    ∀ t ∈ Icc 0 L, ∃ (F : CurveFamily (Phase S)) (w : Phase S) (φ : ℝ → ℝ),
      IsMaximalFamily S C F ∧ φ t ∈ (F.interval w).carrier ∧
      (F.curve w (φ t)).2 ∈ X.timeOrientation.futureCausal (F.curve w (φ t)).1 ∧
      ContDiffAt ℝ (⊤ : ℕ∞) φ t ∧ 0 < deriv φ t ∧
      d =ᶠ[𝓝[Icc 0 L] t] fun s => (F.curve w (φ s)).1 := by
  intro t ht
  obtain ⟨l, r, hl, hlr, hr, hnear, U, F, N, hchart, hmap, hmax'⟩ := hmax t ht
  have htr : t ∈ Icc l r := mem_of_mem_nhdsWithin ht hnear
  obtain ⟨ρ, hac, hmon, h0, h1, heq, hfuture⟩ :=
    unitSpeed_radial hC hd hunit hl hlr hr N hchart hmap hmax'
  let p : U := ⟨d l, hmap (left_mem_Icc.mpr hlr.le)⟩
  let z : U := ⟨d r, hmap (right_mem_Icc.mpr hlr.le)⟩
  let w : Phase S := ⟨d l, N.log (d l) (d r)⟩
  let γ : ℝ → M := fun s => (F.curve w s).1
  have hI : Icc (0 : ℝ) 1 ⊆ (F.interval w).carrier := segment_in_interval N p z
  have hv {s : ℝ} (hs : s ∈ (F.interval w).carrier) :
      HasVelocityAt S γ s (F.curve w s).2 :=
    geodesic_velocity (N.maximalFamily w).2.2.1 hs
  have hnonzero (s : ℝ) (hs : s ∈ (F.interval w).carrier) : (F.curve w s).2 ≠ 0 := by
    intro hz
    have hconst := AffineGeodesics.zero_velocity C (F.interval w) (F.curve w)
      (N.maximalFamily w).2.2.1 s hs hz
    have hs0 := hconst (hI (show (0 : ℝ) ∈ Icc 0 1 from by norm_num))
    have hvel : (F.curve w 0).2 = 0 := by
      change (fun z : Phase S => z.2 = 0) (F.curve w 0)
      rw [hs0]
      rfl
    exact (hfuture 0 (by norm_num)).2 hvel
  have hsm (s : ℝ) (hs : s ∈ (F.interval w).carrier) :
      ContDiffAt ℝ (⊤ : ℕ∞) (speed h γ) s :=
    radialSpeed_contDiff N.maximalFamily w hnonzero hs
  have hcont : ContinuousOn (speed h γ) (F.interval w).carrier :=
    fun s hs => (hsm s hs).continuousAt.continuousWithinAt
  have hpos (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < speed h γ s := by
    refine lt_of_le_of_ne (speed_nonnegative h γ s) (Ne.symm ?_)
    intro hz
    have hvz := (P202.Geometry.SmoothMetrics.tangentNorm_eq_zero_iff h _ _).mp hz
    rw [velocity_eq (hv (hI hs))] at hvz
    exact hnonzero s (hI hs) hvz
  let H : ℝ → ℝ := arcParameter (speed h γ) 0
  have hdH (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt H (speed h γ s) s := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact ((hcont.mono hI).mono (uIcc_subset_Icc (left_mem_Icc.mpr zero_le_one) hs)).intervalIntegrable
    · exact hcont.stronglyMeasurableAtFilter (F.interval w).isOpen s (hI hs)
    · exact (hsm s (hI hs)).continuousAt
  have hH : ∀ s ∈ Icc l r, H (ρ s) = s - l :=
    radialClock_eq hl hlr hr hd hunit hac hmon h0 h1 heq
      (fun s hs => by rw [velocity_eq (hv (hI hs))]; exact hv (hI hs)) hdH (hcont.mono hI)
      intervalIntegral.integral_same
  have hρmap : MapsTo ρ (Icc l r) (Icc 0 1) :=
    fun s hs => ⟨h0 ▸ hmon (left_mem_Icc.mpr hlr.le) hs hs.1,
      h1 ▸ hmon hs (right_mem_Icc.mpr hlr.le) hs.2⟩
  let σ : ℝ → ℝ := fun s => H s + l
  obtain ⟨φ, hφ, hφt, hφeq, hφpos⟩ := inverse_smooth_germ
    (show ContinuousOn ρ (Icc l r) from by simpa only [uIcc_of_le hlr.le] using hac.continuousOn)
    hρmap (σ := σ) (v := speed h γ) (fun s hs => by dsimp [σ]; rw [hH s hs]; ring)
    (fun s hs => by
      obtain ⟨P, hP, hPt, hPeq, hdP⟩ :=
        arcParameter_smooth_germ (hcont.mono hI) hs
          ⟨speed h γ, hsm s (hI hs), rfl, Filter.EventuallyEq.rfl⟩
      exact ⟨fun x => P x + l, hP.add contDiffAt_const, congrArg (· + l) hPt,
        hPeq.mono (fun _ hx => congrArg (· + l) hx), hdP.add_const l⟩) hpos htr
  refine ⟨F, w, φ, N.maximalFamily, hφt ▸ hI (hρmap htr), hφt ▸ hfuture _ (hρmap htr),
    hφ, hφpos, ?_⟩
  have hfilter : 𝓝[Icc 0 L] t ≤ 𝓝[Icc l r] t :=
    le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hnear)
  filter_upwards [hnear, hφeq.filter_mono hfilter] with s hs hφs
  exact (heq hs).trans (congrArg γ hφs)

open D13Unified (OpenTimeInterval)
open SmoothManifolds.TangentData

open P202.Geometry.GeodesicIVP (affineInterval)

/-- Affine transforms of maximal geodesics that share a phase at a common
time agree on their whole time domains. The shared time gives an initial
condition even when the transformed domain does not contain zero. -/
private theorem affine_maximal_agree_at {I J : OpenTimeInterval} {q z : ℝ → Phase S}
    {w v : Phase S} (hq : IsMaximalThrough S C w I q)
    (hz : IsMaximalThrough S C v J z) {A B D E s : ℝ}
    (hA : A ≠ 0) (hD : D ≠ 0)
    (hsI : A * s + B ∈ I.carrier) (hsJ : D * s + E ∈ J.carrier)
    (hs : affineCurve S q A B s = affineCurve S z D E s) :
    affineDomain I.carrier A B = affineDomain J.carrier D E ∧
      EqOn (affineCurve S q A B) (affineCurve S z D E) (affineDomain I.carrier A B) := by
  obtain ⟨I', hI', hq'⟩ := AffineGeodesics.maximal_affine C w I q hq A (A * s + B) hA hsI
  obtain ⟨J', hJ', hz'⟩ := AffineGeodesics.maximal_affine C v J z hz D (D * s + E) hD hsJ
  have hshift (p : ℝ → Phase S) (c d t : ℝ) :
      affineCurve S p c (c * s + d) (t - s) = affineCurve S p c d t := by
    change (fun x => (⟨(p x).1, c • (p x).2⟩ : Phase S)) (c * (t - s) + (c * s + d)) =
      (fun x => (⟨(p x).1, c • (p x).2⟩ : Phase S)) (c * t + d)
    rw [show c * (t - s) + (c * s + d) = c * t + d by ring]
  have hzero : affineCurve S q A (A * s + B) 0 = affineCurve S z D (D * s + E) 0 := by
    simpa only [sub_self, hshift] using
      ((hshift q A B s).trans (hs.trans (hshift z D E s).symm))
  have hsame := AffineGeodesics.maximal_unique C (affineCurve S q A (A * s + B) 0)
    I' J' _ _ hq' (hzero.symm ▸ hz')
  have hdom (t c d : ℝ) (K K' : OpenTimeInterval)
      (hK : K'.carrier = affineDomain K.carrier c (c * s + d)) :
      t - s ∈ K'.carrier ↔ t ∈ affineDomain K.carrier c d := by
    rw [hK]
    change (c * (t - s) + (c * s + d) ∈ K.carrier) ↔ (c * t + d ∈ K.carrier)
    rw [show c * (t - s) + (c * s + d) = c * t + d by ring]
  refine ⟨Set.ext (fun t => (hdom t A B I I' hI').symm.trans
    ((by rw [hsame.1] : t - s ∈ I'.carrier ↔ t - s ∈ J'.carrier).trans
      (hdom t D E J J' hJ'))), ?_⟩
  intro t ht
  exact (hshift q A B t).symm.trans ((hsame.2 ((hdom t A B I I' hI').mpr ht)).trans
    (hshift z D E t))

/-- A shared ordinary parameter germ identifies the phase velocities scaled
by the derivatives of the two local clocks. -/
private theorem scaledPhase_eq {q z : ℝ → Phase S} {φ ψ : ℝ → ℝ} {t m k : ℝ}
    (hq : HasVelocityAt S (fun x => (q x).1) (φ t) (q (φ t)).2)
    (hz : HasVelocityAt S (fun x => (z x).1) (ψ t) (z (ψ t)).2)
    (hφ : HasDerivAt φ m t) (hψ : HasDerivAt ψ k t)
    (he : (fun s => (q (φ s)).1) =ᶠ[𝓝 t] fun s => (z (ψ s)).1) :
    (⟨(q (φ t)).1, m • (q (φ t)).2⟩ : Phase S) =
      ⟨(z (ψ t)).1, k • (z (ψ t)).2⟩ := by
  have hleft := P202.Geometry.PiecewiseCurves.HasVelocityAt.reparam hq hφ
  have hright := P202.Geometry.PiecewiseCurves.HasVelocityAt.reparam hz hψ
  have hcast := velocity_eq (P202.Geometry.PiecewiseCurves.HasVelocityAt.congr hleft he)
  refine Sigma.ext ?_ ?_
  · exact he.eq_of_nhds
  · exact (cast_heq _ _).symm.trans ((heq_of_eq hcast.symm).trans (heq_of_eq (velocity_eq hright)))

open P202.SecondVariationData

private theorem phase_position_segment {I : OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q) (hlr : l < r) (hsub : Icc l r ⊆ I.carrier) :
    IsAffineGeodesicSegment C (fun t => (q t).1) l r ∧
      ∀ t ∈ Icc l r, segmentTangent S (fun x => (q x).1) l r t = (q t).2 := by
  have htan (t : ℝ) (ht : t ∈ Icc l r) :
      segmentTangent S (fun x => (q x).1) l r t = (q t).2 :=
    P202.Geometry.IndexLemma.segmentTangent_eq_phase C I q hq hlr hsub ht
  refine ⟨(Geo0701.GeodesicSegments.affine_iff_extension C _ hlr).mpr
    ⟨I, q, hsub, hq, fun t ht => ?_⟩, htan⟩
  change q t = ⟨(q t).1, segmentTangent S (fun x => (q x).1) l r t⟩
  rw [htan t ht]

/-- A monotone absolutely continuous clock preserves the Lorentzian length
of an affine geodesic segment. Its speed in affine time is constant, so
ordinary absolute continuity FTC suffices even when the clock has pauses. -/
private theorem affine_length_of_clock {I : OpenTimeInterval} {q : ℝ → Phase S}
    (hC : IsLeviCivita X.metric.toPseudoMetric C) (hq : IsGeodesicOn S C I.carrier q)
    {T : ℝ} (hT : 0 ≤ T) (hI : Icc 0 T ⊆ I.carrier)
    (hc : IsFutureCausalOn X.timeOrientation c a b)
    {ρ : ℝ → ℝ} (hac : AbsolutelyContinuousOnInterval ρ a b) (hm : MonotoneOn ρ (Icc a b))
    (h0 : ρ a = 0) (h1 : ρ b = T)
    (he : EqOn c ((fun t => (q t).1) ∘ ρ) (Icc a b)) :
    lorentzianLength X.metric.toPseudoMetric (fun t => (q t).1) 0 T =
      lorentzianLength X.metric.toPseudoMetric c a b := by
  let g := X.metric.toPseudoMetric
  let γ : ℝ → M := fun t => (q t).1
  let A := Real.sqrt (-g.form (q 0).1 (q 0).2 (q 0).2)
  have hvelocity (t : ℝ) (ht : t ∈ Icc 0 T) : HasVelocityAt S γ t (q t).2 :=
    geodesic_velocity hq (hI ht)
  have hspeed (t : ℝ) (ht : t ∈ Icc 0 T) : lorentzianSpeed g γ t = A := by
    change Real.sqrt (-g.form (q t).1 (velocity S γ t) (velocity S γ t)) = A
    rw [velocity_eq (hvelocity t ht),
      PairingAlongMaps.constant_pairing g C hC I q hq t (hI ht) 0 (hI (left_mem_Icc.mpr hT))]
  have hlen : lorentzianLength g γ 0 T = T * A := by
    change (∫ t in (0 : ℝ)..T, lorentzianSpeed g γ t) = T * A
    rw [intervalIntegral.integral_congr (by simpa only [uIcc_of_le hT] using (show EqOn (lorentzianSpeed g γ) (fun _ => A) (Icc 0 T) from fun t ht => hspeed t ht))]
    simp
  have hmap : MapsTo ρ (Icc a b) (Icc 0 T) :=
    fun t ht => ⟨h0 ▸ hm (left_mem_Icc.mpr hc.1) ht ht.1,
      h1 ▸ hm ht (right_mem_Icc.mpr hc.1) ht.2⟩
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioo a b), DifferentiableAt ℝ ρ t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hac.ae_differentiableAt] with t ht htr
    exact ht (by simpa only [uIcc_of_le hc.1] using Ioo_subset_Icc_self htr)
  have hspeed' : ∀ᵐ t ∂volume.restrict (Ioo a b),
      lorentzianSpeed g c t = deriv ρ t * A := by
    filter_upwards [hdiff, hc.2.2, ae_restrict_mem measurableSet_Ioo] with t ht hvel htr
    have hcongr : c =ᶠ[𝓝 t] γ ∘ ρ :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Icc a b from Icc_mem_nhds htr.1 htr.2).mono fun s hs => he hs
    have ht' := hmap (Ioo_subset_Icc_self htr)
    have hvel' : HasVelocityAt S γ (ρ t) (velocity S γ (ρ t)) := by
      rw [velocity_eq (hvelocity _ ht')]
      exact hvelocity _ ht'
    have hnonneg : 0 ≤ deriv ρ t := by
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds htr.1 htr.2)]
      exact hm.derivWithin_nonneg
    change Specs.Geo0702.Causal.Conventions.lorentzianSpeed X.metric.toPseudoMetric c t = _
    rw [lorentzianSpeed_congr (g := X.metric) hvel.1 hcongr,
      lorentzianSpeed_reparam (g := X.metric) hvel' ht.hasDerivAt,
      abs_of_nonneg hnonneg]
    exact congrArg (deriv ρ t * ·) (hspeed _ ht')
  change lorentzianLength g γ 0 T = ∫ t in a..b, lorentzianSpeed g c t
  rw [hlen, integral_congr_Ioo hc.1 hspeed', intervalIntegral.integral_mul_const,
    hac.integral_deriv_eq_sub, h0, h1, sub_zero]

private theorem interval_subdivision_in_cover {ι : Type*} {V : ι → Set ℝ}
    (hL : 0 < L) (hV : ∀ i, IsOpen (V i)) (hcover : Icc 0 L ⊆ ⋃ i, V i) :
    ∃ (k : ℕ) (node : Fin (k + 2) → ℝ), StrictMono node ∧
      node 0 = 0 ∧ node (Fin.last (k + 1)) = L ∧
      ∀ i : Fin (k + 1), ∃ j, Icc (node i.castSucc) (node i.succ) ⊆ V j := by
  obtain ⟨δ, hδ, hsmall⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hV hcover
  obtain ⟨k, hk⟩ := exists_nat_gt (L / δ)
  let step : ℝ := L / (k + 1 : ℕ)
  have hden : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
  have hstep : 0 < step := div_pos hL hden
  have hmesh : step < δ := by
    have hh : L / δ < ((k + 1 : ℕ) : ℝ) := hk.trans (by push_cast; linarith)
    rw [div_lt_iff₀ hδ] at hh
    exact (div_lt_iff₀ hden).mpr (by linarith)
  let node : Fin (k + 2) → ℝ := fun i => (i.val : ℝ) * step
  have hnode : StrictMono node := fun i j hij => mul_lt_mul_of_pos_right (by exact_mod_cast hij) hstep
  have h0 : node 0 = 0 := by simp [node]
  have h1 : node (Fin.last (k + 1)) = L := by
    dsimp [node, step]
    field_simp
  refine ⟨k, node, hnode, h0, h1, fun i => ?_⟩
  have hleft : node i.castSucc ∈ Icc 0 L := by
    exact ⟨h0 ▸ hnode.monotone (Fin.zero_le _), h1 ▸ hnode.monotone (Fin.le_last _)⟩
  obtain ⟨j, hj⟩ := hsmall (node i.castSucc) hleft
  refine ⟨j, fun t ht => hj ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have hdiff : node i.succ - node i.castSucc = step := by
    simp only [node, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  linarith [ht.2]

/-- The affine germs can be taken on a finite subdivision with each whole
closed piece inside a relative open domain of a single regular clock. -/
private theorem subdivide_affine_germs (hC : IsLeviCivita X.metric.toPseudoMetric C)
    (hL : 0 < L) (hd : IsFutureCausalOn X.timeOrientation d 0 L)
    (hunit : ∀ᵐ t ∂volume.restrict (Ioo 0 L), speed h d t = 1)
    (hmax : LocallyMaximizesRadialLength X h C d L) :
    ∃ (k : ℕ) (node : Fin (k + 2) → ℝ), StrictMono node ∧
      node 0 = 0 ∧ node (Fin.last (k + 1)) = L ∧
      ∀ i : Fin (k + 1), ∃ (F : CurveFamily (Phase S)) (w : Phase S) (φ : ℝ → ℝ) (U : Set ℝ),
        IsOpen U ∧ Icc (node i.castSucc) (node i.succ) ⊆ U ∧ IsMaximalFamily S C F ∧
        ∀ t ∈ U ∩ Icc 0 L,
          φ t ∈ (F.interval w).carrier ∧
          (F.curve w (φ t)).2 ∈ X.timeOrientation.futureCausal (F.curve w (φ t)).1 ∧
          ContDiffAt ℝ 1 φ t ∧ 0 < deriv φ t ∧ d t = (F.curve w (φ t)).1 := by
  classical
  have hex (x : Icc (0 : ℝ) L) :
      ∃ (U : Set ℝ) (F : CurveFamily (Phase S)) (w : Phase S) (φ : ℝ → ℝ),
        IsOpen U ∧ x.val ∈ U ∧ IsMaximalFamily S C F ∧
        ∀ t ∈ U ∩ Icc 0 L,
          φ t ∈ (F.interval w).carrier ∧
          (F.curve w (φ t)).2 ∈ X.timeOrientation.futureCausal (F.curve w (φ t)).1 ∧
          ContDiffAt ℝ 1 φ t ∧ 0 < deriv φ t ∧ d t = (F.curve w (φ t)).1 := by
    obtain ⟨F, w, φ, hF, hxI, hxFuture, hφ, hxPos, htrace⟩ :=
      local_affine_germs hC hd hunit hmax x.val x.property
    have hdom : ∀ᶠ t in 𝓝 x.val, φ t ∈ (F.interval w).carrier :=
      hφ.continuousAt.eventually ((F.interval w).isOpen.mem_nhds hxI)
    have hφ1 : ContDiffAt ℝ 1 φ x.val := hφ.of_le (by simp)
    have hφnear : ∀ᶠ t in 𝓝 x.val, ContDiffAt ℝ 1 φ t :=
      hφ1.eventually (by simp)
    have hpos : ∀ᶠ t in 𝓝 x.val, 0 < deriv φ t :=
      (hφ.derivWithin (m := 0) (by simp)).continuousAt.eventually (lt_mem_nhds hxPos)
    obtain ⟨V, hVnear, hVtrace⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp htrace
    obtain ⟨U, hU, hUopen, hxU⟩ :=
      mem_nhds_iff.mp (inter_mem hVnear (inter_mem hdom (inter_mem hφnear hpos)))
    refine ⟨U, F, w, φ, hUopen, hxU, hF, fun t ht => ?_⟩
    obtain ⟨htV, htI, htφ, htpos⟩ := hU ht.1
    have hq := (hF w).2.2.1
    have hcausal : IsCausal X.metric.toPseudoMetric (F.curve w (φ x.val)).2 := by
      have hle := closed_energy_nonpos X.timeOrientation hxFuture.1
      exact (lt_or_eq_of_le hle).elim (fun hp => Or.inl ⟨hxFuture.2, hp⟩)
        (fun hp => Or.inr ⟨hxFuture.2, hp⟩)
    have hfut := (AffineGeodesics.causal_direction X.timeOrientation C hC (F.interval w)
      (F.curve w) hq (φ x.val) hxI hcausal (φ t) htI).2.1.mpr hxFuture
    exact ⟨htI, hfut, htφ, htpos, hVtrace ⟨htV, ht.2⟩⟩
  choose U F w φ hU hxU hF hlocal using hex
  obtain ⟨k, node, hnode, h0, h1, hpieces⟩ := interval_subdivision_in_cover hL hU
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩)
  refine ⟨k, node, hnode, h0, h1, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hpieces i
  exact ⟨F j, w j, φ j, U j, hU j, hj, hF j, hlocal j⟩

open scoped BigOperators NNReal

private theorem subdivision_covers {k : ℕ} (node : Fin (k + 2) → ℝ) :
    ∀ t ∈ Icc (node 0) (node (Fin.last (k + 1))),
      ∃ i : Fin (k + 1), t ∈ Icc (node i.castSucc) (node i.succ) := by
  have coveredThrough (i : Fin (k + 1)) : ∀ t ∈ Icc (node 0) (node i.succ),
      ∃ j : Fin (k + 1), t ∈ Icc (node j.castSucc) (node j.succ) := by
    induction i using Fin.induction with
    | zero =>
      exact fun t ht => ⟨0, ht⟩
    | succ i ih =>
      intro t ht
      by_cases h : t ≤ node i.castSucc.succ
      · exact ih t ⟨ht.1, h⟩
      · exact ⟨i.succ, ⟨(lt_of_not_ge h).le, ht.2⟩⟩
  exact coveredThrough (Fin.last k)

private theorem lipschitz_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (K : ι → ℝ≥0)
    (h : ∀ i ∈ s, LipschitzWith (K i) (f i)) :
    LipschitzWith (∑ i ∈ s, K i) (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hni ih =>
    simp only [Finset.sum_insert hni]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Integrate the affine increments on the subdivision by summing clipped
local clocks. Each clamped summand is Lipschitz and monotone on the line,
and only the current summand changes within one piece. -/
private theorem assemble_clocks {k : ℕ} (node : Fin (k + 2) → ℝ)
    (hnode : StrictMono node) (f : Fin (k + 1) → ℝ → ℝ)
    (hf : ∀ i, ContDiffOn ℝ 1 (f i) (Icc (node i.castSucc) (node i.succ)))
    (hmono : ∀ i, StrictMonoOn (f i) (Icc (node i.castSucc) (node i.succ))) :
    ∃ clock : ℝ → ℝ, (∃ K, LipschitzWith K clock) ∧ Monotone clock ∧ clock (node 0) = 0 ∧
      0 < clock (node (Fin.last (k + 1))) ∧
      ∀ i, ∀ t ∈ Icc (node i.castSucc) (node i.succ),
        clock t = clock (node i.castSucc) + (f i t - f i (node i.castSucc)) := by
  classical
  let l (i : Fin (k + 1)) := node i.castSucc
  let r (i : Fin (k + 1)) := node i.succ
  have hlt (i : Fin (k + 1)) : l i < r i := hnode Fin.castSucc_lt_succ
  let P (i : Fin (k + 1)) := projIcc (l i) (r i) (hlt i).le
  let g (i : Fin (k + 1)) (t : ℝ) := f i (P i t) - f i (l i)
  let clock (t : ℝ) := ∑ i, g i t
  have hgmono (i : Fin (k + 1)) : Monotone (g i) := by
    intro x y hxy
    exact sub_le_sub_right ((hmono i).monotoneOn (P i x).property (P i y).property
      (monotone_projIcc (a := l i) (b := r i) (h := (hlt i).le) hxy)) _
  have hClockMono : Monotone clock := fun x y hxy =>
    Finset.sum_le_sum fun i _ => hgmono i hxy
  have hleft : clock (node 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hi : node 0 ≤ l i := hnode.monotone (Fin.zero_le _)
    simp [g, P, projIcc_of_le_left _ hi]
  have hpiece (i : Fin (k + 1)) (t : ℝ) (ht : t ∈ Icc (l i) (r i)) :
      clock t = clock (l i) + (f i t - f i (l i)) := by
    have hsame (j : Fin (k + 1)) (hji : j ≠ i) : g j t = g j (l i) := by
      rcases lt_or_gt_of_ne hji with hj | hj
      · have hj' : r j ≤ l i := hnode.monotone (by
          change j.val + 1 ≤ i.val
          omega)
        simp [g, P, projIcc_of_right_le _ hj', projIcc_of_right_le _ (hj'.trans ht.1)]
      · have hj' : r i ≤ l j := hnode.monotone (by
          change i.val + 1 ≤ j.val
          omega)
        simp [g, P, projIcc_of_le_left _ (ht.2.trans hj'),
          projIcc_of_le_left _ ((hlt i).le.trans hj')]
    have heq : clock t - clock (l i) = f i t - f i (l i) := by
      dsimp only [clock]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [g, P, projIcc_of_mem _ ht]
      · intro j _ hji
        rw [hsame j hji, sub_self]
      · simp
    linarith
  have hpos : 0 < clock (node (Fin.last (k + 1))) := by
    have hr0 := hpiece 0 (r 0) (right_mem_Icc.mpr (hlt 0).le)
    have hf0 := hmono 0 (left_mem_Icc.mpr (hlt 0).le) (right_mem_Icc.mpr (hlt 0).le) (hlt 0)
    change clock (r 0) = clock (node 0) + (f 0 (r 0) - f 0 (l 0)) at hr0
    have hright : r 0 ≤ node (Fin.last (k + 1)) := hnode.monotone (Fin.le_last _)
    linarith [hClockMono hright]
  have hlip (i : Fin (k + 1)) : ∃ K, LipschitzWith K (g i) := by
    obtain ⟨K, hK⟩ := (hf i).exists_lipschitzOnWith (by decide)
      (convex_Icc _ _) isCompact_Icc
    have hcomp : LipschitzWith K (fun t => f i (P i t)) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have hpdist : dist (P i x : ℝ) (P i y : ℝ) ≤ dist x y := by
        simpa only [P, Subtype.dist_eq, NNReal.coe_one, one_mul] using
          (LipschitzWith.projIcc (hlt i).le).dist_le_mul x y
      exact (hK.dist_le_mul (P i x) (P i x).property (P i y) (P i y).property).trans
        (mul_le_mul_of_nonneg_left hpdist K.coe_nonneg)
    exact ⟨_, hcomp.sub (LipschitzWith.const _)⟩
  choose K hK using hlip
  exact ⟨clock, ⟨_, lipschitz_sum Finset.univ g K (fun i _ => hK i)⟩, hClockMono, hleft, hpos, hpiece⟩

/-- Match the affine phases in neighboring pieces by scaling their clocks
to have the same derivative in auxiliary arclength at each shared node. -/
private theorem glue_affine_germs (hC : IsLeviCivita X.metric.toPseudoMetric C)
    (hL : 0 < L) (hd : IsFutureCausalOn X.timeOrientation d 0 L)
    (hunit : ∀ᵐ t ∂volume.restrict (Ioo 0 L), speed h d t = 1)
    (hmax : LocallyMaximizesRadialLength X h C d L) :
    ∃ (clock : ℝ → ℝ) (I : OpenTimeInterval) (q : ℝ → Phase S),
      (∃ K, LipschitzWith K clock) ∧ Monotone clock ∧ clock 0 = 0 ∧ 0 < clock L ∧
      Icc 0 (clock L) ⊆ I.carrier ∧ IsGeodesicOn S C I.carrier q ∧
      (∀ t ∈ Icc 0 (clock L), (q t).2 ∈ X.timeOrientation.futureCausal (q t).1) ∧
      EqOn d ((fun t => (q t).1) ∘ clock) (Icc 0 L) := by
  classical
  obtain ⟨k, node, hnode, h0, hLnode, hp⟩ := subdivide_affine_germs hC hL hd hunit hmax
  choose F w φ U hU hsub hF hloc using hp
  let l (i : Fin (k + 1)) := node i.castSucc
  let r (i : Fin (k + 1)) := node i.succ
  let p (i : Fin (k + 1)) := (F i).curve (w i)
  let J (i : Fin (k + 1)) := (F i).interval (w i)
  have hJ (i : Fin (k + 1)) := hF i (w i)
  have hlt (i : Fin (k + 1)) : l i < r i := hnode Fin.castSucc_lt_succ
  have hnodes (i : Fin (k + 2)) : node i ∈ Icc 0 L :=
    ⟨h0 ▸ hnode.monotone (Fin.zero_le _), hLnode ▸ hnode.monotone (Fin.le_last _)⟩
  have hinside (i : Fin (k + 1)) : Icc (l i) (r i) ⊆ Icc 0 L :=
    Icc_subset_Icc (hnodes i.castSucc).1 (hnodes i.succ).2
  have hdata (i : Fin (k + 1)) (t : ℝ) (ht : t ∈ Icc (l i) (r i)) :=
    hloc i t ⟨hsub i ht, hinside i ht⟩
  have hleft (i : Fin (k + 1)) : l i ∈ Icc (l i) (r i) := left_mem_Icc.mpr (hlt i).le
  have hright (i : Fin (k + 1)) : r i ∈ Icc (l i) (r i) := right_mem_Icc.mpr (hlt i).le
  let α : Fin (k + 1) → ℝ := Fin.induction 1 (fun i a =>
    a * deriv (φ i.castSucc) (r i.castSucc) / deriv (φ i.succ) (l i.succ))
  have ha (i : Fin (k + 1)) : 0 < α i := by
    induction i using Fin.induction with
    | zero => exact zero_lt_one
    | succ i ih =>
      change 0 < α i.castSucc * deriv (φ i.castSucc) (r i.castSucc) /
        deriv (φ i.succ) (l i.succ)
      exact div_pos (mul_pos ih (hdata i.castSucc _ (hright i.castSucc)).2.2.2.1)
        (hdata i.succ _ (hleft i.succ)).2.2.2.1
  let f (i : Fin (k + 1)) (t : ℝ) := α i * φ i t
  have hf (i : Fin (k + 1)) : ContDiffOn ℝ 1 (f i) (Icc (l i) (r i)) :=
    fun t ht => (contDiffAt_const.mul (hdata i t ht).2.2.1).contDiffWithinAt
  have hm (i : Fin (k + 1)) : StrictMonoOn (f i) (Icc (l i) (r i)) := by
    have hmφ : StrictMonoOn (φ i) (Icc (l i) (r i)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (fun t ht => (hdata i t ht).2.2.1.continuousAt.continuousWithinAt)
        (fun t ht => (hdata i t (interior_subset ht)).2.2.2.1)
    exact fun t ht s hs hts => mul_lt_mul_of_pos_left (hmφ ht hs hts) (ha i)
  obtain ⟨clock, hLip, hMon, hStart, hEnd, hClockPiece⟩ := assemble_clocks node hnode f hf hm
  let β (i : Fin (k + 1)) := φ i (l i) - (α i)⁻¹ * clock (l i)
  let z (i : Fin (k + 1)) := affineCurve S (p i) (α i)⁻¹ (β i)
  have hχ (i : Fin (k + 1)) (t : ℝ) (ht : t ∈ Icc (l i) (r i)) :
      (α i)⁻¹ * clock t + β i = φ i t := by
    rw [hClockPiece i t ht]
    dsimp [β, f]
    field_simp [ne_of_gt (ha i)]
    ring
  let I (i : Fin (k + 1)) := affineInterval (J i) (α i)⁻¹ (β i)
    (inv_ne_zero (ne_of_gt (ha i)))
  have hz (i : Fin (k + 1)) : IsGeodesicOn S C (I i).carrier (z i) :=
    Geo0701.C0105.affine_geodesic S C (J i).carrier (p i) _ _ (hJ i).2.2.1
  have hmem (i : Fin (k + 1)) (t : ℝ) (ht : t ∈ Icc (l i) (r i)) : clock t ∈ (I i).carrier := by
    change (α i)⁻¹ * clock t + β i ∈ (J i).carrier
    rw [hχ i t ht]
    exact (hdata i t ht).1
  have hphaseAt (i : Fin (k + 1)) (t : ℝ) (ht : t ∈ Icc (l i) (r i)) :
      z i (clock t) = ⟨(p i (φ i t)).1, (α i)⁻¹ • (p i (φ i t)).2⟩ :=
    congrArg (fun x => (⟨(p i x).1, (α i)⁻¹ • (p i x).2⟩ : Phase S)) (hχ i t ht)
  have hjoins (j : Fin k) : z j.castSucc (clock (r j.castSucc)) = z j.succ (clock (l j.succ)) := by
    let i := j.castSucc
    let e := j.succ
    let s := r i
    have hs : s = l e := rfl
    have hsI : s ∈ Ioo 0 L := by
      refine ⟨?_, ?_⟩
      · have h := hlt i
        exact (hnodes i.castSucc).1.trans_lt h
      · rw [hs]; exact (hlt e).trans_le (hnodes e.succ).2
    have hsi : s ∈ Icc (l i) (r i) := hright i
    have hse : s ∈ Icc (l e) (r e) := hs ▸ hleft e
    have hnear : ∀ᶠ x in 𝓝 s, x ∈ U i ∩ U e ∩ Icc 0 L := inter_mem
      (inter_mem ((hU i).mem_nhds (hsub i hsi)) ((hU e).mem_nhds (hsub e hse)))
      (Icc_mem_nhds hsI.1 hsI.2)
    have htrace : (fun x => (p i (φ i x)).1) =ᶠ[𝓝 s] fun x => (p e (φ e x)).1 :=
      hnear.mono fun x hx => (hloc i x ⟨hx.1.1, hx.2⟩).2.2.2.2.symm.trans
        (hloc e x ⟨hx.1.2, hx.2⟩).2.2.2.2
    have hphase := scaledPhase_eq
      (geodesic_velocity (hJ i).2.2.1 (hdata i s hsi).1)
      (geodesic_velocity (hJ e).2.2.1 (hdata e s hse).1)
      ((hdata i s hsi).2.2.1.differentiableAt (by decide)).hasDerivAt
      ((hdata e s hse).2.2.1.differentiableAt (by decide)).hasDerivAt htrace
    have hpi := (hdata i s hsi).2.2.2.1
    have hpe := (hdata e s hse).2.2.2.1
    have haeq : α e = α i * deriv (φ i) s / deriv (φ e) s := by
      change α i * deriv (φ i) (r i) / deriv (φ e) (l e) = _
      rw [← hs]
    let m := (α i * deriv (φ i) s)⁻¹
    have heq₁ : m * deriv (φ i) s = (α i)⁻¹ := by
      dsimp [m]
      field_simp [ne_of_gt (ha i), ne_of_gt hpi]
    have heq₂ : m * deriv (φ e) s = (α e)⁻¹ := by
      rw [haeq]
      dsimp [m]
      field_simp [ne_of_gt (ha i), ne_of_gt hpi, ne_of_gt hpe]
    have hscaled := congrArg (fun v : Phase S => (⟨v.1, m • v.2⟩ : Phase S)) hphase
    change z i (clock s) = z e (clock (l e))
    rw [← hs]
    rw [hphaseAt i s hsi, hphaseAt e s hse]
    simpa only [smul_smul, heq₁, heq₂] using hscaled
  have hall (i : Fin (k + 1)) : (I 0).carrier = (I i).carrier ∧ EqOn (z 0) (z i) (I 0).carrier := by
    induction i using Fin.induction with
    | zero => exact ⟨rfl, fun _ _ => rfl⟩
    | succ j ih =>
      have hRight := hmem j.castSucc (r j.castSucc) (hright j.castSucc)
      have hLeft : clock (r j.castSucc) ∈ (I j.succ).carrier := hmem j.succ _ (hleft j.succ)
      have ht : clock (r j.castSucc) ∈ (I 0).carrier := ih.1.symm ▸ hRight
      have hmeet := (ih.2 ht).trans (hjoins j)
      exact affine_maximal_agree_at (hJ 0) (hJ j.succ)
        (inv_ne_zero (ha 0).ne') (inv_ne_zero (ha j.succ).ne') ht hLeft hmeet
  have htrace (s : ℝ) (hs : s ∈ Icc 0 L) :
      clock s ∈ (I 0).carrier ∧ d s = (z 0 (clock s)).1 ∧
      (z 0 (clock s)).2 ∈ X.timeOrientation.futureCausal (z 0 (clock s)).1 := by
    obtain ⟨i, hi⟩ := subdivision_covers node s (by simpa only [h0, hLnode] using hs)
    have hst : clock s ∈ (I 0).carrier := (hall i).1.symm ▸ hmem i s hi
    refine ⟨hst, ?_, ?_⟩
    · rw [(hall i).2 hst]
      simpa only [hphaseAt i s hi] using (hdata i s hi).2.2.2.2
    · rw [(hall i).2 hst]
      have hp := (hdata i s hi).2.1
      have hpos := inv_pos.mpr (ha i)
      change (fun v : Phase S => v.2 ∈ X.timeOrientation.futureCausal v.1) (z i (clock s))
      rw [hphaseAt i s hi]
      exact ⟨closedFuture_smul hpos.le hp.1, smul_ne_zero hpos.ne' hp.2⟩
  rw [h0] at hStart
  rw [hLnode] at hEnd
  have hsurj : SurjOn clock (Icc 0 L) (Icc 0 (clock L)) := by
    obtain ⟨_, hLip'⟩ := hLip
    change Icc 0 (clock L) ⊆ clock '' Icc 0 L
    simpa only [hStart] using intermediate_value_Icc hL.le hLip'.continuous.continuousOn
  refine ⟨clock, I 0, z 0, hLip, hMon, hStart, hEnd, ?_, hz 0, ?_,
    fun s hs => (htrace s hs).2.1⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := hsurj ht
    exact (htrace s hs).1
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := hsurj ht
    exact (htrace s hs).2.2

/-- An open affine phase with future velocity gives a future causal
position curve on each compact subinterval of its domain. -/
private theorem causal_position {I : OpenTimeInterval} {q : ℝ → Phase S}
    (hq : IsGeodesicOn S C I.carrier q)
    (hlr : l ≤ r) (hsub : Icc l r ⊆ I.carrier)
    (hf : ∀ t ∈ Icc l r, (q t).2 ∈ X.timeOrientation.closedFuture (q t).1) :
    IsFutureCausalOn X.timeOrientation (fun t => (q t).1) l r := by
  let γ := fun t => (q t).1
  have hsm := P202.Geometry.GeodesicCriticalityCorners.geodesic_position_smoothCurveOn C I q hq hsub
  refine ⟨hlr, ⟨hsm.1, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨e, he, hp, f, hs, _, heq⟩ := hsm.2 t ht
    have hs1 : ContDiffAt ℝ 1 f t := hs.of_le (by simp)
    obtain ⟨K, V, hV, hLip⟩ := hs1.exists_lipschitzOnWith
    have hsrc : ∀ᶠ s in 𝓝[Icc l r] t, γ s ∈ e.source :=
      (hsm.1 t ht).eventually (e.open_source.mem_nhds hp)
    let W := V ∩ ({s | (e (γ s)).val = f s} ∩ γ ⁻¹' e.source)
    refine ⟨e, he, hp, W, inter_mem (nhdsWithin_le_nhds hV) (inter_mem heq hsrc),
      fun s hs' => hs'.2.2, K, ?_⟩
    intro x hx y hy
    change edist (e (γ x)).val (e (γ y)).val ≤ _
    rw [hx.2.1, hy.2.1]
    exact hLip hx.1 hy.1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht' := Ioo_subset_Icc_self ht
    have hv := geodesic_velocity hq (hsub ht')
    rw [velocity_eq hv]
    exact ⟨hv, hf t ht'⟩

theorem affine_gluing : AffineGluingType.{u} := by
  intro n M _ S X h C hC c a b hc hnc hmax
  obtain ⟨d, hd, hmax⟩ := hmax
  obtain ⟨e, he, hec, _, hL, hunit⟩ := ArcLength.arc_length_reparametrization X h c a b hc
  let s := accumulatedLength h c a
  have hL' : 0 < s b := hL hnc
  have hde := lengthRepresentatives_eq hc.1 hd he
  have hdc := factor_is_causal hc hd
  have hdu : ∀ᵐ t ∂volume.restrict (Ioo 0 (s b)), speed h d t = 1 := by
    filter_upwards [hunit hL', hec.2.2, ae_restrict_mem measurableSet_Ioo] with t ht hvel hmem
    have hev : e =ᶠ[𝓝 t] d :=
      (show ∀ᶠ u in 𝓝 t, u ∈ Icc 0 (s b) from Icc_mem_nhds hmem.1 hmem.2).mono
        fun _ hu => (hde hu).symm
    exact (speed_congr_of_eventuallyEq h hvel.1 hev).symm.trans ht
  obtain ⟨clock, I, q, ⟨K, hLip⟩, hmon, h0, hpos, hsub, hq, hf, htrace⟩ :=
    glue_affine_germs hC hL' hdc hdu hmax
  let T := clock (s b)
  let γ := fun t => (q t).1
  let ρ := clock ∘ s
  have ha : s a = 0 := intervalIntegral.integral_same
  have htimes : MapsTo s (Icc a b) (Icc 0 (s b)) := fun t ht =>
    ⟨ha ▸ hd.2.2.1 (left_mem_Icc.mpr hc.1) ht ht.1,
      hd.2.2.1 ht (right_mem_Icc.mpr hc.1) ht.2⟩
  have hρ0 : ρ a = 0 := by change clock (s a) = 0; rw [ha, h0]
  have hρ1 : ρ b = T := rfl
  have hρac : AbsolutelyContinuousOnInterval ρ a b :=
    hLip.comp_absolutelyContinuousOnInterval
      (accumulated_ac ((Geo0702.Causal.speeds_intervalIntegrable hc.1 hc.2.1).1 h))
  have hρmon : MonotoneOn ρ (Icc a b) := fun _ ht _ hu htu => hmon (hd.2.2.1 ht hu htu)
  have heq : EqOn c (γ ∘ ρ) (Icc a b) :=
    fun _ ht => (hd.2.2.2.1 ht).trans (htrace (htimes ht))
  obtain ⟨hseg, hvel⟩ := phase_position_segment hq hpos hsub
  refine ⟨T, γ, ρ, hpos, hseg,
    causal_position hq hpos.le hsub (fun t ht => (hf t ht).1),
    fun t ht => ?_, hρac, hρmon, hρ0, hρ1, heq,
    affine_length_of_clock hC hq hpos.le hsub hc hρac hρmon hρ0 hρ1 heq⟩
  rw [hvel t ht]
  exact hf t ht

end Geo0702.Causal.AffineGluing
