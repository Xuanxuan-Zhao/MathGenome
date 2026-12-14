import MathGenome.Internal.RiemannianGeometry01.Geo0701.UnitTangent
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ConvexNormalNeighborhoods

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentBundleData
open P202.MetricData P202.GeodesicData P202.Geometry
open Set Filter
open scoped Topology

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Over a compact set of base points, a uniform bound on the tangent norm
gives a compact subset of the phase space. -/
theorem isCompact_boundedPhases (g : RiemannianMetric S) {K : Set M}
    (hK : IsCompact K) (B : ℝ) (_hB : 0 ≤ B) :
    IsCompact {w : Phase S | w.1 ∈ K ∧ tangentNorm g w.1 w.2 ≤ B} := by
  classical
  apply isCompact_iff_ultrafilter_le_nhds'.2
  intro F hF
  have hmem : ∀ᶠ w in (F : Filter (Phase S)), w.1 ∈ K ∧ tangentNorm g w.1 w.2 ≤ B := hF
  have hnorm : ∀ᶠ w in (F : Filter (Phase S)), tangentNorm g w.1 w.2 ≤ B :=
    hmem.mono fun _ hw => hw.2
  have hpos : K ∈ F.map (projection S) := by
    change ∀ᶠ w in (F : Filter (Phase S)), w.1 ∈ K
    exact hmem.mono fun _ hw => hw.1
  obtain ⟨p, hpK, hp⟩ := hK.ultrafilter_le_nhds' (F.map (projection S)) hpos
  have hp' : Tendsto (projection S) (F : Filter (Phase S)) (𝓝 p) := hp
  obtain ⟨e, he, hpe⟩ := S.smoothStructure.property.1.1 p
  let T := tangentStructure S
  obtain ⟨C, hC, V, hV, hpV, hVe, hbound⟩ :=
    LocalCurveTrapping.local_coordinate_bound g ⟨e, he⟩ p hpe
  have hstay : ∀ᶠ w in (F : Filter (Phase S)), w.1 ∈ V := hp'.eventually (hV.mem_nhds hpV)

  -- The chart velocity only needs to agree with the bundle coordinates over V.
  let vel : Phase S → Euclidean n := fun w =>
    if hw : w.1 ∈ e.source then T.fiberCoordinates.equiv e he w.1 hw w.2 else 0
  have hvel : Metric.closedBall (0 : Euclidean n) (C * B) ∈ F.map vel := by
    change ∀ᶠ w in (F : Filter (Phase S)), vel w ∈ Metric.closedBall 0 (C * B)
    filter_upwards [hstay, hnorm] with w hw hwB
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [vel]
    rw [dite_eq_left (hVe hw)]
    exact (hbound w.1 (hVe hw) w.2 hw).trans (mul_le_mul_of_nonneg_left hwB hC.le)
  have hball := isCompact_closedBall (0 : Euclidean n) (C * B)
  obtain ⟨v, _, hv⟩ := hball.ultrafilter_le_nhds' (F.map vel) hvel
  have hv' : Tendsto vel (F : Filter (Phase S)) (𝓝 v) := hv
  have hbase : Tendsto (fun w : Phase S => e w.1) (F : Filter (Phase S)) (𝓝 (e p)) :=
    (e.continuousAt hpe).tendsto.comp hp'

  let E := T.chart e he
  let H : ModelSpace n .euclidean × Euclidean n → ModelSpace (n + n) .euclidean :=
    fun z => T.productCoordinates.homeomorph (z.1, ⟨z.2, trivial⟩)
  have hH : Continuous H := T.productCoordinates.homeomorph.continuous.comp
    (continuous_fst.prodMk (continuous_snd.subtype_mk _))
  have hchart (w : Phase S) (hw : w.1 ∈ e.source) : H (e w.1, vel w) = E w := by
    apply Subtype.ext
    rw [T.chart_apply e he w hw]
    change T.productCoordinates.linearEquiv ((e w.1).val, vel w) = _
    dsimp only [vel]
    rw [dite_eq_left hw]
  have hsource (w : Phase S) (hw : w.1 ∈ e.source) : w ∈ E.source := by
    rw [T.chart_source]
    exact hw
  let A := T.fiberCoordinates.equiv e he p hpe
  let z : Phase S := ⟨p, A.symm v⟩
  have hzvel : vel z = v := by
    change (if h : p ∈ e.source then T.fiberCoordinates.equiv e he p h (A.symm v) else 0) = v
    rw [dite_eq_left hpe]
    exact A.apply_symm_apply v
  have hEz : E z = H (e p, v) := by
    rw [← hchart z hpe, hzvel]
  have htarget : H (e p, v) ∈ E.target := hEz ▸ E.map_source (hsource z hpe)
  have hz : Tendsto (fun w : Phase S => E.symm (H (e w.1, vel w)))
      (F : Filter (Phase S)) (𝓝 z) := by
    rw [← E.left_inv (hsource z hpe), hEz]
    exact ((E.continuousAt_symm htarget).tendsto.comp (hH.tendsto _)).comp
      (hbase.prodMk_nhds hv')
  have heq : (fun w : Phase S => E.symm (H (e w.1, vel w))) =ᶠ[(F : Filter (Phase S))] id := by
    filter_upwards [hstay] with w hw
    change E.symm (H (e w.1, vel w)) = w
    rw [hchart w (hVe hw), E.left_inv (hsource w (hVe hw))]
  have hlim := hz.congr' heq
  refine ⟨z, ⟨hpK, ?_⟩, by simpa only [tendsto_id'] using hlim⟩
  exact le_of_tendsto
    ((ConvexNormalNeighborhoods.phaseNorm_continuous g).continuousAt.tendsto.comp hlim) hnorm

/-- The unit tangent bundle restricted to a compact set of base points is compact. -/
theorem isCompact_unitPhases (g : RiemannianMetric S) {K : Set M} (hK : IsCompact K) :
    IsCompact {w : UnitTangent g | unitProjection g w ∈ K} := by
  let f : UnitTangent g → Phase S := Subtype.val
  have hf : Topology.IsInducing f := ⟨rfl⟩
  have hrange : range f = {w : Phase S | tangentNorm g w.1 w.2 = 1} := by
    ext w
    exact ⟨fun ⟨v, hv⟩ => hv ▸ v.property, fun hw => ⟨⟨w, hw⟩, rfl⟩⟩
  have hclosed : IsClosed (range f) := by
    rw [hrange]
    exact isClosed_eq (ConvexNormalNeighborhoods.phaseNorm_continuous g) continuous_const
  convert hf.isCompact_preimage hclosed (isCompact_boundedPhases g hK 1 zero_le_one) using 1
  ext w
  change (w.val.1 ∈ K) ↔ (w.val.1 ∈ K ∧ tangentNorm g w.val.1 w.val.2 ≤ 1)
  rw [w.property, and_iff_left le_rfl]

/-- A Riemannian metric on a compact manifold has compact unit tangent bundle. -/
theorem unitTangent_compactSpace [CompactSpace M] (g : RiemannianMetric S) :
    CompactSpace (UnitTangent g) := by
  apply isCompact_univ_iff.mp
  simpa only [mem_univ, Set.ofPred_true] using
    (isCompact_unitPhases g (K := univ) isCompact_univ)

end Geo0701
