import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.LowerSeparation
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AvezSeifert
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
  SmoothManifolds.PathIntegrationData
open P202.ConnectionData (Connection tangentBundle)
open P202.MetricData (tangentStructure)
open P202.SecondVariationData (IsAffineGeodesicSegment segmentTangent)
open P202.Geometry.FirstVariation (segmentVelocity_spec segmentVelocity_eq_velocity)
open P202.Geometry.PiecewiseCurves (hasVelocityWithinAt_coordinates)
open SmoothManifolds.PathIntegration (velocity_spec velocity_coordinates_within)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.ArcRules
open Specs.Geo0702.Causal.LowerSeparation
open Set
open Filter hiding join
open scoped Topology

open private affine_smooth_on length_joined separation_lower_bound from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AvezSeifert
open private chronological_iff_arc from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology
open private future_of_closed_energy_neg length_nonneg from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
open private singleSubdivision from MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Base
open private join_left join_right from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {C : Connection (tangentBundle S)}

private theorem affine_futureTimelikeOn {γ : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hγ : IsAffineGeodesicSegment C γ 0 T)
    (hf : ∀ t ∈ Icc 0 T, segmentTangent S γ 0 T t ∈ X.timeOrientation.future (γ t)) :
    IsFutureTimelikeOn X.timeOrientation γ 0 T := by
  have hs := affine_smooth_on hT hγ
  have hrep (t : ℝ) (ht : t ∈ Icc 0 T) :
      CurveRepresentsDerivation S (γ t) (sideAt 0 T t) (fun v => γ (t + v))
        (segmentTangent S γ 0 T t) := by
    let v := SmoothManifolds.PathIntegrationData.velocity S γ (sideAt 0 T t) t
    have hv := velocity_spec S γ (sideAt 0 T t) t (hs.2.2 t ht hT)
    have hw := segmentVelocity_spec hγ.1 zero_lt_one ht
    obtain ⟨e, he, hpt⟩ := S.smoothStructure.property.1.1 (γ t)
    let D := (tangentStructure S).fiberCoordinates.equiv e he (γ t) hpt
    have hcoords := hasVelocityWithinAt_coordinates hw ht e he hpt
    have heq : v = segmentTangent S γ 0 T t := by
      apply D.injective
      ext j
      change D v j = D (segmentTangent S γ 0 T t) j
      rw [velocity_coordinates_within S γ hT hs ht (tangentStructure S).fiberCoordinates e he hpt j]
      exact (((hasDerivWithinAt_pi.mp hcoords) j).derivWithin (uniqueDiffOn_Icc hT t ht))
    exact heq ▸ hv
  let s := singleSubdivision hT
  refine ⟨hT, hs.2.1, s, fun i hi => ?_⟩
  have hi₀ : i = 0 := by
    change i < 1 at hi
    omega
  have h0 : s.point i = 0 := by simp [s, singleSubdivision, hi₀]
  have h1 : s.point (i + 1) = T := by simp [s, singleSubdivision, hi₀]
  rw [h0, h1]
  exact ⟨hs, fun t ht => ⟨_, hf t ht, hrep t ht⟩⟩

private theorem affine_length_eq_zero_of_null {γ : ℝ → M} {T : ℝ} (hT : 0 < T)
    (hγ : IsAffineGeodesicSegment C γ 0 T)
    (hn : ∀ t ∈ Icc 0 T, IsNull X.metric.toPseudoMetric (segmentTangent S γ 0 T t)) :
    lorentzianLength X.metric.toPseudoMetric γ 0 T = 0 := by
  calc
    lorentzianLength X.metric.toPseudoMetric γ 0 T = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := ?_
    _ = 0 := intervalIntegral.integral_zero
  apply intervalIntegral.integral_congr_Ioo_of_le hT.le
  intro t ht
  change Real.sqrt (-X.metric.toPseudoMetric.form (γ t) (P202.CurveData.velocity S γ t)
    (P202.CurveData.velocity S γ t)) = 0
  have hv : segmentTangent S γ 0 T t = P202.CurveData.velocity S γ t :=
    segmentVelocity_eq_velocity hγ.1 zero_lt_one ht
  rw [← hv, (hn t (Ioo_subset_Icc_self ht)).2, neg_zero, Real.sqrt_zero]

private theorem exists_long_interior_arc {γ : ℝ → M} {T r : ℝ} (hT : 0 < T)
    (hc : IsFutureCausalOn X.timeOrientation γ 0 T)
    (hr : r < lorentzianLength X.metric.toPseudoMetric γ 0 T) :
    ∃ l u : ℝ, 0 < l ∧ l < u ∧ u < T ∧
      r < lorentzianLength X.metric.toPseudoMetric γ l u := by
  let F := fun t => lorentzianLength X.metric.toPseudoMetric γ 0 t
  have hi := (speeds_intervalIntegrable hc.1 hc.2.1).2 X.metric
  have hF : ContinuousOn F (Icc 0 T) := by
    rw [← uIcc_of_le hT.le]
    exact intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hcont : ContinuousOn (fun z : ℝ × ℝ => F z.2 - F z.1) (Icc 0 T ×ˢ Icc 0 T) :=
    (hF.comp continuous_snd.continuousOn (fun _ hz => hz.2)).sub
      (hF.comp continuous_fst.continuousOn (fun _ hz => hz.1))
  have hzero : F 0 = 0 := intervalIntegral.integral_same
  have hstart : r < F T - F 0 := by simpa only [hzero, sub_zero] using hr
  let U := Ioo (0 : ℝ) (T / 2) ×ˢ Ioo (T / 2) T
  have hhalf : 0 < T / 2 := by linarith
  have hhalf' : T / 2 < T := by linarith
  have hclosure : ((0 : ℝ), T) ∈ closure U := by
    dsimp only [U]
    rw [closure_prod_eq, closure_Ioo hhalf.ne, closure_Ioo hhalf'.ne]
    exact ⟨left_mem_Icc.mpr hhalf.le, right_mem_Icc.mpr hhalf'.le⟩
  have hsub : U ⊆ Icc 0 T ×ˢ Icc 0 T := fun _ hz =>
    ⟨⟨hz.1.1.le, (hz.1.2.trans hhalf').le⟩, ⟨(hhalf.trans hz.2.1).le, hz.2.2.le⟩⟩
  have := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hev : ∀ᶠ z : ℝ × ℝ in 𝓝[U] (0, T), r < F z.2 - F z.1 :=
    ((hcont (0, T) ⟨left_mem_Icc.mpr hT.le, right_mem_Icc.mpr hT.le⟩).mono hsub)
      (Ioi_mem_nhds hstart)
  have hU : ∀ᶠ z : ℝ × ℝ in 𝓝[U] (0, T), z ∈ U := self_mem_nhdsWithin
  obtain ⟨⟨l, u⟩, hmem, hlen⟩ := (hU.and hev).exists
  have hlu : l < u := hmem.1.2.trans hmem.2.1
  have hi₁ := hi.mono_set (by
    rw [uIcc_of_le hmem.1.1.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc_right (hlu.trans hmem.2.2).le)
  have hi₂ := hi.mono_set (by
    rw [uIcc_of_le hlu.le, uIcc_of_le hT.le]
    exact Icc_subset_Icc hmem.1.1.le hmem.2.2.le)
  have hadd : F l + lorentzianLength X.metric.toPseudoMetric γ l u = F u :=
    intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  exact ⟨l, u, hmem.1.1, hlu, hmem.2.2, by linarith⟩

/-- A causal arc gives a lower bound on finite separation after attaching
chronological connectors on both sides. -/
private theorem length_le_separation_of_connectors
    {γ : ℝ → M} {l u : ℝ} {p q : M}
    (hfin : timeSeparation X p q < ⊤)
    (hγ : IsFutureCausalOn X.timeOrientation γ l u)
    (hp : Chronological X p (γ l)) (hq : Chronological X (γ u) q) :
    lorentzianLength X.metric.toPseudoMetric γ l u ≤ (timeSeparation X p q).toReal := by
  obtain ⟨a, b, c, hc, hca, hcb⟩ := chronological_iff_arc.mp hp
  obtain ⟨e, f, d, hd, hde, hdf⟩ := chronological_iff_arc.mp hq
  let A := a - (b - l)
  let B := f - (e - u)
  let c' := fun t => c (1 * t + (b - l))
  let d' := fun t => d (1 * t + (e - u))
  have hAa : 1 * A + (b - l) = a := by
    dsimp [A]
    ring
  have hlb : 1 * l + (b - l) = b := by ring
  have hue : 1 * u + (e - u) = e := by ring
  have hBf : 1 * B + (e - u) = f := by
    dsimp [B]
    ring
  have hcausal : IsFutureCausalOn X.timeOrientation c' A l :=
    (causal_affine (o := X.timeOrientation) (c := c) (m := 1) (k := b - l)
      (show A ≤ l by
        dsimp [A]
        linarith [hc.1]) zero_lt_one (by rw [hAa, hlb]; exact (timelike_positive_length hc).1)).1
  have hdcausal : IsFutureCausalOn X.timeOrientation d' u B :=
    (causal_affine (o := X.timeOrientation) (c := d) (m := 1) (k := e - u)
      (show u ≤ B by
        dsimp [B]
        linarith [hd.1]) zero_lt_one (by rw [hue, hBf]; exact (timelike_positive_length hd).1)).1
  have hleft : c' l = γ l := by simpa only [c', hlb] using hcb
  have hright : γ u = d' u := by simpa only [d', hue] using hde.symm
  have hpart := causal_join hcausal hγ hleft
  have hjoint : join c' γ l u = d' u :=
    (join_right hleft (right_mem_Icc.mpr hγ.1)).trans hright
  have hfull := causal_join hpart hdcausal hjoint
  have hbeg : join (join c' γ l) d' u A = p := by
    rw [join_left (left_mem_Icc.mpr (hcausal.1.trans hγ.1)),
      join_left (left_mem_Icc.mpr hcausal.1)]
    simpa only [c', hAa] using hca
  have hend : join (join c' γ l) d' u B = q := by
    rw [join_right hjoint (right_mem_Icc.mpr hdcausal.1)]
    simpa only [d', hBf] using hdf
  have hle := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
    (separation_lower_bound (X := X) hfull hbeg hend)
  rw [length_joined (X := X) hpart hdcausal hjoint, length_joined (X := X) hcausal hγ hleft] at hle
  have hnonneg₁ : 0 ≤ lorentzianLength X.metric.toPseudoMetric c' A l := length_nonneg hcausal.1
  have hnonneg₂ : 0 ≤ lorentzianLength X.metric.toPseudoMetric d' u B := length_nonneg hdcausal.1
  linarith

theorem lowerSemicontinuous_timeSeparation : LowerSemicontinuousTimeSeparation.{u} := by
  intro n M _ S X hX
  obtain ⟨hfin, hself, hmax⟩ := avez_seifert X hX
  intro pq r hr
  change r < (timeSeparation X pq.1 pq.2).toReal at hr
  by_cases hr₀ : r < 0
  · exact Filter.Eventually.of_forall fun z => hr₀.trans_le (ENNReal.toReal_nonneg (a :=
      timeSeparation X z.1 z.2))
  have hpos := (le_of_not_gt hr₀).trans_lt hr
  have hne : pq.1 ≠ pq.2 := by
    intro he
    have hdiag : timeSeparation X pq.2 pq.2 = 0 := hself pq.2
    rw [he, hdiag, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hreach : CausalReachable X pq.1 pq.2 := by
    by_contra h
    rw [timeSeparation_eq_zero_of_not_causalReachable X _ _ h, ENNReal.toReal_zero] at hpos
    exact (lt_irrefl _ hpos)
  obtain ⟨C, T, γ, _, hT, hgeo, hcausal, hp, hq, hv, hmaxlen, ht, hn⟩ :=
    hmax _ _ hne hreach
  have hlen : lorentzianLength X.metric.toPseudoMetric γ 0 T =
      (timeSeparation X pq.1 pq.2).toReal := by
    have hlen₀ : 0 ≤ lorentzianLength X.metric.toPseudoMetric γ 0 T := length_nonneg hT.le
    have hmaxlen' : ENNReal.ofReal (lorentzianLength X.metric.toPseudoMetric γ 0 T) =
        timeSeparation X pq.1 pq.2 := hmaxlen
    rw [← hmaxlen', ENNReal.toReal_ofReal hlen₀]
  have hchron : Chronological X pq.1 pq.2 := by
    by_contra h
    rw [← hlen, affine_length_eq_zero_of_null (X := X) hT hgeo (hn h)] at hpos
    exact (lt_irrefl _ hpos)
  have htimelike := affine_futureTimelikeOn (X := X) hT hgeo (fun t ht' =>
    future_of_closed_energy_neg X.timeOrientation (hv t ht').1 (ht hchron t ht').2)
  obtain ⟨l, u, hl, hlu, hu, hlong⟩ := exists_long_interior_arc (X := X) hT hcausal (hlen.symm ▸ hr)
  have hfirst : Chronological X pq.1 (γ l) :=
    chronological_iff_arc.mpr ⟨0, l, γ, timelike_restrict htimelike le_rfl hl
      (hlu.trans hu).le, hp, rfl⟩
  have hlast : Chronological X (γ u) pq.2 :=
    chronological_iff_arc.mpr ⟨u, T, γ, timelike_restrict htimelike (hl.trans hlu).le hu
      le_rfl, rfl, hq⟩
  have hopen := Chronology.chronological_open X
  have hpnear : ∀ᶠ z : M × M in 𝓝 pq, Chronological X z.1 (γ l) :=
    ((continuous_fst.prodMk (continuous_const (y := γ l))).tendsto pq) (hopen.mem_nhds hfirst)
  have hqnear : ∀ᶠ z : M × M in 𝓝 pq, Chronological X (γ u) z.2 :=
    (((continuous_const (y := γ u)).prodMk continuous_snd).tendsto pq) (hopen.mem_nhds hlast)
  filter_upwards [hpnear, hqnear] with z hz₁ hz₂
  exact hlong.trans_le (length_le_separation_of_connectors (X := X) (hfin z.1 z.2)
    (causal_restrict hcausal hl.le hlu.le hu.le) hz₁ hz₂)

end Geo0702.Causal
