import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CausalRelations
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.AffineGluing
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.PushUp
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.CausalRelations

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.CurveData P202.GeodesicData P202.MetricData P202.SecondVariationData
open Geo0701.PseudoMetricData.Specs (IsLeviCivita)
open Specs.Geo0702.Causal.AffineGluing Specs.Geo0702.Causal.ArcLength
open Specs.Geo0702.Causal.CausalRelations Specs.Geo0702.Causal.NormalData
open Set Filter MeasureTheory
open scoped Topology

open private integral_congr_Ioo lorentzianSpeed_congr from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ArcRules
open private chronological_iff_arc from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology
open private closed_energy_nonpos future_of_closed_energy_neg length_nonneg geodesic_velocity
  from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
  {X : Spacetime S} {C : Connection (tangentBundle S)}

theorem chronological_relations : ChronologicalRelationsType.{u} :=
  ⟨Chronology.chronological_open, PushUp.chronological_then_causal,
    PushUp.causal_then_chronological⟩

/-- Clip a closed neighborhood interval to the domain of the curve.
The clipped interval is still a relative neighborhood at either endpoint. -/
private theorem confined_interval {d : ℝ → M} {L t : ℝ} {U : Set M}
    (hL : 0 < L) (ht : t ∈ Icc 0 L) (hd : ContinuousOn d (Icc 0 L))
    (hU : IsOpen U) (hdt : d t ∈ U) :
    ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧ r ≤ L ∧ Icc l r ∈ 𝓝[Icc 0 L] t ∧
      MapsTo d (Icc l r) U := by
  have hnear : d ⁻¹' U ∈ 𝓝[Icc 0 L] t :=
    hd t ht (hU.mem_nhds hdt)
  obtain ⟨V, hV, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnear
  obtain ⟨x, y, _, hxy, hxyV⟩ := exists_Icc_mem_subset_of_mem_nhds hV
  have htxy : t ∈ Ioo x y := by
    simpa only [interior_Icc] using (mem_interior_iff_mem_nhds.mpr hxy)
  refine ⟨max 0 x, min L y, le_max_left .., ?_, min_le_left .., ?_, ?_⟩
  · exact max_lt (lt_min hL (ht.1.trans_lt htxy.2))
      (lt_min (htxy.1.trans_le ht.2) (htxy.1.trans htxy.2))
  · rw [← Icc_inter_Icc]
    exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hxy)
  · intro s hs
    rw [← Icc_inter_Icc] at hs
    exact hsub ⟨hxyV hs.2, hs.1⟩

/-- A confined causal arc without chronology at its endpoints has zero
radial energy and attains the radial length bound. -/
private theorem zero_length_of_confined {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (hC : IsLeviCivita X.metric.toPseudoMetric C)
    {d : ℝ → M} {l r : ℝ} (hd : IsFutureCausalOn X.timeOrientation d l r)
    (hm : MapsTo d (Icc l r) U) (hn : ¬ Chronological X (d l) (d r)) :
    Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy N X.metric.toPseudoMetric (d l) (d r) = 0 ∧
      lorentzianLength X.metric.toPseudoMetric d l r = 0 := by
  obtain ⟨hcone, hbound⟩ := LocalReach.causal_comparison N X.timeOrientation hC d l r hd hm
  have hv := hcone r (right_mem_Icc.mpr hd.1)
  have hnneg : ¬ Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy N X.metric.toPseudoMetric (d l) (d r) < 0 := by
    intro hneg
    let p : U := ⟨d l, hm (left_mem_Icc.mpr hd.1)⟩
    let q : U := ⟨d r, hm (right_mem_Icc.mpr hd.1)⟩
    obtain ⟨a, b, e, he, _, ha, hb⟩ :=
      (Chronology.local_chronology N X.timeOrientation hC p q).mpr
        (future_of_closed_energy_neg X.timeOrientation hv hneg)
    exact hn (chronological_iff_arc.mpr ⟨a, b, e, he, ha, hb⟩)
  have hz : Specs.Geo0702.Causal.NormalData.ConvexNormalNeighborhood.logEnergy N X.metric.toPseudoMetric (d l) (d r) = 0 :=
    (closed_energy_nonpos X.timeOrientation hv).antisymm (le_of_not_gt hnneg)
  rw [hz, neg_zero, Real.sqrt_zero] at hbound
  exact ⟨hz, hbound.antisymm (length_nonneg (g := X.metric) hd.1)⟩

/-- On an affine future causal geodesic, a positive-duration interval of
zero Lorentzian length forces the tangent to be null throughout. -/
private theorem null_of_zero_length
    (hC : IsLeviCivita X.metric.toPseudoMetric C) {γ : ℝ → M} {T r : ℝ}
    (hr : 0 < r) (hrT : r ≤ T) (hγ : IsAffineGeodesicSegment C γ 0 T)
    (hf : ∀ t ∈ Icc 0 T, segmentTangent S γ 0 T t ∈ X.timeOrientation.futureCausal (γ t))
    (hz : lorentzianLength X.metric.toPseudoMetric γ 0 r = 0) :
    ∀ t ∈ Icc 0 T, IsNull X.metric.toPseudoMetric (segmentTangent S γ 0 T t) := by
  have hT := hr.trans_le hrT
  obtain ⟨I, z, hI, hgeo, heq⟩ :=
    (Geo0701.GeodesicSegments.affine_iff_extension C γ hT).mp hγ
  let g := X.metric.toPseudoMetric
  let E (t : ℝ) := g.form (γ t) (segmentTangent S γ 0 T t) (segmentTangent S γ 0 T t)
  have hzero : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.mpr hT.le
  have henergy (t : ℝ) (ht : t ∈ Icc 0 T) : E t = E 0 := by
    have he := PairingAlongMaps.constant_pairing g C hC I z hgeo t (hI ht) 0 (hI hzero)
    let energy (w : Phase S) := g.form w.1 w.2 w.2
    exact (congrArg energy (heq ht)).symm.trans (he.trans (congrArg energy (heq hzero)))
  have hspeed : EqOn (lorentzianSpeed g γ) (fun _ => Real.sqrt (-E 0)) (Ioo 0 r) := by
    intro t ht
    have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le hrT⟩
    have ht' := Ioo_subset_Icc_self htT
    have hη : (fun s => (z s).1) =ᶠ[𝓝 t] γ :=
      (show ∀ᶠ s in 𝓝 t, s ∈ Icc 0 T from Icc_mem_nhds htT.1 htT.2).mono
        fun _ hs => congrArg Sigma.fst (heq hs)
    have hv := geodesic_velocity hgeo (hI ht')
    have hvel := P202.Geometry.PiecewiseCurves.velocity_eq hv
    have hcongr := lorentzianSpeed_congr (g := X.metric)
      (show HasVelocityAt S (fun s => (z s).1) t (velocity S (fun s => (z s).1) t)
        from hvel.symm ▸ hv) hη
    change Specs.Geo0702.Causal.Conventions.lorentzianSpeed X.metric.toPseudoMetric γ t =
      Real.sqrt (-E 0)
    rw [← hcongr]
    change Real.sqrt (-g.form (z t).1 (velocity S (fun s => (z s).1) t)
      (velocity S (fun s => (z s).1) t)) = _
    rw [hvel]
    have he := congrArg (fun w : Phase S => g.form w.1 w.2 w.2) (heq ht')
    exact congrArg (fun e : ℝ => Real.sqrt (-e)) (he.trans (henergy t ht'))
  have hlen : lorentzianLength g γ 0 r = r * Real.sqrt (-E 0) := by
    change (∫ t in (0 : ℝ)..r, lorentzianSpeed g γ t) = _
    have he : lorentzianSpeed g γ =ᵐ[volume.restrict (Ioo 0 r)] (fun _ => Real.sqrt (-E 0)) :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ ht => hspeed ht
    rw [integral_congr_Ioo hr.le he]
    simp
  have hsqrt : Real.sqrt (-E 0) = 0 := by
    rw [hz] at hlen
    exact (mul_eq_zero.mp hlen.symm).resolve_left hr.ne'
  have hE : E 0 = 0 := by
    have hn : E 0 ≤ 0 := closed_energy_nonpos X.timeOrientation (hf 0 hzero).1
    have hp := Real.sqrt_eq_zero'.mp hsqrt
    exact hn.antisymm (neg_nonpos.mp hp)
  intro t ht
  exact ⟨(hf t ht).2, (henergy t ht).trans hE⟩

theorem null_geodesic_of_not_chronological : NullGeodesicOfNotChronologicalType.{u} := by
  intro n M _ S X p q hpq hn c a b hc ha hb
  obtain ⟨h⟩ := Geo0702.exists_riemannianMetric S
  obtain ⟨C, F, hC, _, hN⟩ := NormalNeighborhoods.exists_for_metric X h
  have hnc : ¬ EqOn c (fun _ => c a) (Icc a b) := by
    intro hconst
    exact hpq (ha.symm.trans ((hconst (right_mem_Icc.mpr hc.1)).symm.trans hb))
  obtain ⟨d, hd, hdc, _, hpos, _⟩ := ArcLength.arc_length_reparametrization X h c a b hc
  let s := accumulatedLength h c a
  have hL : 0 < s b := hpos hnc
  have hsa : s a = 0 := intervalIntegral.integral_same
  have hda : d 0 = p := by
    have h := hd.2.2.2.1 (left_mem_Icc.mpr hc.1)
    change c a = d (s a) at h
    rwa [hsa, ha, eq_comm] at h
  have hdb : d (s b) = q := (hd.2.2.2.1 (right_mem_Icc.mpr hc.1)).symm.trans hb
  have hmax : LocallyMaximizesRadialLength X h C d (s b) := by
    intro t ht
    obtain ⟨U, N, htU, _, hchart, _, _⟩ := hN (d t) univ isOpen_univ (mem_univ _)
    obtain ⟨l, r, hl, hlr, hr, hnear, hm⟩ :=
      confined_interval hL ht hdc.2.1.1 N.isOpen htU
    have hd' := Geo0702.Causal.causal_restrict hdc hl hlr.le hr
    have hn' := PushUp.no_chronological_subarc X hdc hda hdb hn l
      ⟨hl, hlr.le.trans hr⟩ r ⟨hl.trans hlr.le, hr⟩ hlr.le
    obtain ⟨he, hz⟩ := zero_length_of_confined N hC hd' hm hn'
    exact ⟨l, r, hl, hlr, hr, hnear, U, F, N, hchart, hm,
      hz.trans (by rw [he, neg_zero, Real.sqrt_zero])⟩
  obtain ⟨T, γ, ρ, hT, hγ, hγc, hf, hρac, hρmon, hρa, hρb, htrace, _⟩ :=
    AffineGluing.affine_gluing X h C hC c a b hc hnc ⟨d, hd, hmax⟩
  have hγa : γ 0 = p := by
    have he := htrace (left_mem_Icc.mpr hc.1)
    change c a = γ (ρ a) at he
    rwa [ha, hρa, eq_comm] at he
  have hγb : γ T = q := by
    have he := htrace (right_mem_Icc.mpr hc.1)
    change c b = γ (ρ b) at he
    rwa [hb, hρb, eq_comm] at he
  obtain ⟨U, N, hγU, _, _, _, _⟩ := hN (γ 0) univ isOpen_univ (mem_univ _)
  obtain ⟨l, r, hl, hlr, hrT, hnear, hU⟩ :=
    confined_interval hT (left_mem_Icc.mpr hT.le) hγc.2.1.1 N.isOpen hγU
  have hl0 : l = 0 :=
    (mem_of_mem_nhdsWithin (left_mem_Icc.mpr hT.le) hnear).1.antisymm hl
  subst l
  have hn' := PushUp.no_chronological_subarc X hγc hγa hγb hn 0
    (left_mem_Icc.mpr hT.le) r ⟨hlr.le, hrT⟩ hlr.le
  have hγr := Geo0702.Causal.causal_restrict hγc le_rfl hlr.le hrT
  have hz := (zero_length_of_confined N hC hγr hU hn').2
  have hnull := null_of_zero_length hC hlr hrT hγ hf hz
  exact ⟨C, T, γ, ρ, hC, hT, hγ, hγc, hγa, hγb, fun t ht => ⟨hnull t ht, hf t ht⟩,
    hρac, hρmon, hρa, hρb, htrace⟩

end Geo0702.Causal.CausalRelations
