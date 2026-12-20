import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConfinedSegments
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

set_option autoImplicit false

namespace Geo0702

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.GeodesicData
  P202.ExponentialData P202.ConvexNormalData
open P202.Geometry.ConvexNormalNeighborhoods
open Set
open scoped Topology

universe u

/-- The speed bound only needs a smooth connection. Rescale the initial
portion of a putative fast segment to reach a fixed radius inside the
endpoint inverse, whose inverse velocities for nearby endpoints are
strictly smaller than that radius. -/
private theorem initialSpeedBoundForConnection
    {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S))
    (hF : IsMaximalFamily S C F)
    (h : RiemannianMetric S) (x : M) (ε : ℝ) (hε : 0 < ε) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
        Icc (0 : ℝ) 1 ⊆ I.carrier → IsGeodesicOn S C I.carrier q →
        MapsTo (fun t => (q t).1) (Icc (0 : ℝ) 1) U →
        tangentNorm h (q 0).1 (q 0).2 < ε := by
  obtain ⟨r, V, L, hr, hV, hxV, hzero, _, hL, _, _, hball, _, _⟩ :=
    uniform_inverse S h C F hF x
  let δ := min r ε
  have hδ : 0 < δ := lt_min hr hε
  have hLzero : L (⟨x, 0⟩ : Phase S) = (x, x) :=
    (hL hzero).trans (endpointMap_zero C F hF x)
  have htarget : (x, x) ∈ L.target := hLzero ▸ L.map_source hzero
  let f : M × M → ℝ := fun y => tangentNorm h (L.symm y).1 (L.symm y).2
  have hf : ContinuousAt f (x, x) :=
    (phaseNorm_continuous h).continuousAt.comp (L.symm.continuousAt htarget)
  have hsmall : f (x, x) < δ := by
    change tangentNorm h (L.symm (x, x)).1 (L.symm (x, x)).2 < δ
    rw [← hLzero, L.left_inv hzero, P202.Geometry.SmoothMetrics.tangentNorm_zero]
    exact hδ
  obtain ⟨U, hU, hxU, hUV, _, hlog⟩ :=
    diagonal_product_shrink (L.open_target.mem_nhds htarget) hf hsmall (hV.mem_nhds hxV)
  refine ⟨U, hU, hxU, ?_⟩
  intro I q hI hq hconfined
  by_contra! hfast
  let w := q 0
  let speed := tangentNorm h w.1 w.2
  have hspeed : 0 < speed := hε.trans_le hfast
  let a := δ / speed
  have ha : 0 < a := div_pos hδ hspeed
  have ha1 : a ≤ 1 := (div_le_one hspeed).2 ((min_le_right r ε).trans hfast)
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hamem : a ∈ Icc (0 : ℝ) 1 := ⟨ha.le, ha1⟩
  obtain ⟨hsub, heq⟩ := (hF w).2.2.2 I q (hI h0mem) rfl hq
  have hradial := (P202.Geometry.ExponentialNormalCoordinates.radial_identity_at
    C F hF w.1 w.2 a (hsub (hI hamem))).2
  rw [heq (hI hamem)] at hradial
  let scaled : Phase S := ⟨w.1, a • w.2⟩
  have hscaled : tangentNorm h scaled.1 scaled.2 = δ := by
    change tangentNorm h w.1 (a • w.2) = δ
    rw [P202.Geometry.SmoothMetrics.tangentNorm_smul, abs_of_pos ha]
    exact div_mul_cancel₀ δ hspeed.ne'
  have hstart : w.1 ∈ U := hconfined h0mem
  have hend : (q a).1 ∈ U := hconfined hamem
  have hs : scaled ∈ L.source :=
    hball w.1 (hUV hstart) (a • w.2) (hscaled.le.trans (min_le_left r ε))
  have hends : L scaled = (w.1, (q a).1) :=
    (hL hs).trans (Prod.ext rfl hradial)
  have hinv : L.symm (w.1, (q a).1) = scaled := by
    rw [← hends, L.left_inv hs]
  have hlt := hlog w.1 hstart (q a).1 hend
  change tangentNorm h (L.symm (w.1, (q a).1)).1 (L.symm (w.1, (q a).1)).2 < δ at hlt
  rw [hinv, hscaled] at hlt
  exact (lt_irrefl δ) hlt

theorem confinedSegments_initialSpeed :
    Specs.Geo0702.Causal.ConfinedSegments.InitialSpeedBound.{u} := by
  intro n M _ S g C hC F hF h x ε hε
  exact initialSpeedBoundForConnection C F hF h x ε hε

end Geo0702
