import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.CausalCap
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.ClosedOrder
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.TimeFunctions
import Mathlib.Topology.Maps.Proper.Basic
import Batteries.Tactic.OpenPrivate

set_option autoImplicit false

namespace Geo0702.Causal.CausalCap

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.GeodesicData
open Specs.Geo0702.Causal.CausalCap
open Set Filter
open scoped Topology

universe u

open private geodesic_velocity from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.LocalReach
open private geodesic_timelike chronological_iff_arc from MathGenome.Internal.RiemannianGeometry02.Geo0702.Causal.Chronology

/-- A closed relation that misses a compact fiber still misses it near the base point. -/
private theorem eventually_avoids_compact_fiber {M : Type u} [TopologicalSpace M]
    {R : Set (M × M)} (hR : IsClosed R) {K : Set M} (hK : IsCompact K) {p : M}
    (hp : ∀ z ∈ K, (p, z) ∉ R) :
    ∀ᶠ q in 𝓝 p, ∀ z ∈ K, (q, z) ∉ R := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : M × K → M × M := fun qz => (qz.1, qz.2.val)
  have hf : Continuous f := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hclosed : IsClosed (Prod.fst '' (f ⁻¹' R)) :=
    isClosedMap_fst_of_compactSpace _ (hR.preimage hf)
  have hp' : p ∈ (Prod.fst '' (f ⁻¹' R))ᶜ := by
    rintro ⟨⟨q, z⟩, hqz, rfl⟩
    exact hp z z.property hqz
  filter_upwards [hclosed.isOpen_compl.mem_nhds hp'] with q hq z hz hqz
  exact hq ⟨(q, ⟨z, hz⟩), hqz, rfl⟩

/-- A preconnected arc meeting an open set and avoiding its frontier stays inside it. -/
private theorem arc_stays_in_open {M : Type u} [TopologicalSpace M]
    {V : Set M} (hV : IsOpen V) {a b : ℝ} {γ : ℝ → M}
    (hγ : ContinuousOn γ (Icc a b)) {s : ℝ} (hs : s ∈ Icc a b) (hsV : γ s ∈ V)
    (havoid : ∀ r ∈ Icc a b, γ r ∉ frontier V) :
    MapsTo γ (Icc a b) V := by
  intro r hr
  apply (isPreconnected_Icc.image γ hγ).subset_of_closure_inter_subset hV
    ⟨γ s, ⟨s, hs, rfl⟩, hsV⟩ _ ⟨r, hr, rfl⟩
  rintro z ⟨hz, r, hr, rfl⟩
  by_contra hzV
  exact havoid r hr ⟨hz, fun hi => hzV (interior_subset hi)⟩

open Specs.Geo0702.Causal.GlobalHyperbolicity in
theorem eventuallyCompactCaps : EventuallyCompactCaps.{u} := by
  intro n M inst S X hX t ht p V hV hp hcompact
  have hrel := ClosedOrder.causalRelationClosed X hX
  have hle : IsClosed {y | t y ≤ t p} := isClosed_le ht.1 continuous_const
  have hge : IsClosed {y | t p ≤ t y} := isClosed_le continuous_const ht.1
  have hfrontier := hcompact.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hpne (z : M) (hz : z ∈ frontier V) : p ≠ z := by
    rintro rfl
    exact hz.2 (hV.interior_eq.symm ▸ hp)
  have hfuture := eventually_avoids_compact_fiber hrel (hfrontier.inter_right hle)
    (p := p) (fun z hz hpz => (ht.2 p z hpz (hpne z hz.1)).not_ge hz.2)
  have hpast := eventually_avoids_compact_fiber (hrel.preimage continuous_swap)
    (hfrontier.inter_right hge) (p := p)
    (fun z hz hzp => (ht.2 z p hzp (hpne z hz.1).symm).not_ge hz.2)
  filter_upwards [hV.mem_nhds hp, hfuture, hpast] with q hq hqfuture hqpast
  refine ⟨hq, ?_, ?_⟩
  · have hsub : causalFuture X q ∩ {y | t y ≤ t p} ⊆ V := by
      rintro y ⟨⟨a, b, γ, hγ, ha, hb⟩, hy⟩
      have havoid (r : ℝ) (hr : r ∈ Icc a b) : γ r ∉ frontier V := by
        intro hfront
        have hqr : CausalReachable X q (γ r) :=
          ⟨a, r, γ, causal_restrict hγ le_rfl hr.1 hr.2, ha, rfl⟩
        have hry : CausalReachable X (γ r) y :=
          ⟨r, b, γ, causal_restrict hγ hr.1 hr.2 le_rfl, rfl, hb⟩
        have htime : t (γ r) ≤ t y := by
          by_cases he : γ r = y
          · rw [he]
          · exact (ht.2 _ _ hry he).le
        exact (hqfuture (γ r) ⟨hfront, htime.trans hy⟩ hqr).elim
      have hstay := arc_stays_in_open hV hγ.2.1.1 (left_mem_Icc.mpr hγ.1)
        (ha.symm ▸ hq) havoid
      rw [← hb]
      exact hstay (right_mem_Icc.mpr hγ.1)
    exact ⟨hsub, hcompact.of_isClosed_subset ((ClosedOrder.causalFutureClosed X hX q).inter hle)
      (hsub.trans subset_closure)⟩
  · have hsub : causalPast X q ∩ {y | t p ≤ t y} ⊆ V := by
      rintro y ⟨⟨a, b, γ, hγ, ha, hb⟩, hy⟩
      have havoid (r : ℝ) (hr : r ∈ Icc a b) : γ r ∉ frontier V := by
        intro hfront
        have hyr : CausalReachable X y (γ r) :=
          ⟨a, r, γ, causal_restrict hγ le_rfl hr.1 hr.2, ha, rfl⟩
        have hrq : CausalReachable X (γ r) q :=
          ⟨r, b, γ, causal_restrict hγ hr.1 hr.2 le_rfl, rfl, hb⟩
        have htime : t y ≤ t (γ r) := by
          by_cases he : y = γ r
          · rw [he]
          · exact (ht.2 _ _ hyr he).le
        exact (hqpast (γ r) ⟨hfront, hy.trans htime⟩ hrq).elim
      have hstay := arc_stays_in_open hV hγ.2.1.1 (right_mem_Icc.mpr hγ.1)
        (hb.symm ▸ hq) havoid
      rw [← ha]
      exact hstay (left_mem_Icc.mpr hγ.1)
    exact ⟨hsub, hcompact.of_isClosed_subset ((ClosedOrder.causalPastClosed X hX q).inter hge)
      (hsub.trans subset_closure)⟩

theorem compactCapsAlongGeodesic : CompactCapsAlongGeodesic.{u} := by
  intro n M inst S X hX t ht C F V hC N p hp hcompact
  obtain ⟨v, hv, he⟩ := X.timeOrientation.component p
  have hvf : v ∈ X.timeOrientation.future p := by
    rw [he]
    exact @mem_connectedComponentIn _ (Specs.Geo0702.Causal.Conventions.fiberTopology S p) v _ hv
  let w : Phase S := ⟨p, v⟩
  let γ : ℝ → M := fun s => (F.curve w s).1
  have hmax := N.maximalFamily w
  have hγ0 : γ 0 = p := congrArg (fun z : Phase S => z.1) hmax.2.1
  have hcont : ContinuousAt γ 0 := (geodesic_velocity hmax.2.2.1 hmax.1).1
  have hc : Tendsto γ (𝓝 0) (𝓝 p) := hγ0 ▸ hcont.tendsto
  have hnear := hc.eventually (eventuallyCompactCaps X hX t ht.1 p V N.isOpen hp hcompact)
  have hsmall := (F.interval w).isOpen.mem_nhds hmax.1
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hsmall hnear)
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hεball : Icc (-ε) ε ⊆ Metric.ball 0 δ := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    change -ε ≤ s ∧ s ≤ ε at hs
    constructor <;> dsimp [ε] at hs <;> linarith [hs.1, hs.2]
  have hgood (s : ℝ) (hs : s ∈ Icc (-ε) ε) := hball (hεball hs)
  have hI : Icc (-ε) ε ⊆ (F.interval w).carrier := fun s hs => (hgood s hs).1
  have htl : IsFutureTimelikeOn X.timeOrientation γ (-ε) ε :=
    geodesic_timelike N hC hvf (neg_lt_self hε) hI
  refine ⟨v, ε, hε, hvf, hγ0, hcont, hI, fun s hs => hmax.2.2.1 s (hI hs),
    htl, fun s hs => (hgood s hs).2.1, ?_, ?_⟩
  · intro s hs
    refine ⟨chronological_iff_arc.mpr ⟨s, 0, γ, timelike_restrict htl hs.1 hs.2 hε.le,
      rfl, hγ0⟩, (hgood s ⟨hs.1, hs.2.le.trans hε.le⟩).2.2.1⟩
  · intro s hs
    refine ⟨chronological_iff_arc.mpr ⟨0, s, γ, timelike_restrict htl (neg_nonpos.mpr hε.le)
      hs.1 hs.2, hγ0, rfl⟩, (hgood s ⟨(neg_nonpos.mpr hε.le).trans hs.1.le, hs.2⟩).2.2.2⟩

end Geo0702.Causal.CausalCap
